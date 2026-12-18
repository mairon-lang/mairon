use crate::Diagnostic;

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub struct Token<'a> {
    pub offset: usize,
    pub kind: &'static str,
    pub text: &'a str,
    pub(crate) width: usize,
}

impl<'a> Token<'a> {
    pub fn boolean(self) -> bool {
        self.kind == "keyword" && matches!(self.text, "true" | "false")
    }
    pub fn comparison(self) -> bool {
        self.kind == "symbol" && matches!(self.text, "<" | "<=" | ">" | ">=" | "==" | "!=")
    }
    pub fn error(self, msg: impl Into<String>) -> Diagnostic {
        Diagnostic(self.offset, self.width, msg.into().into())
    }
    pub fn property(
        self,
        code: &'static str,
        category: &'static str,
        msg: impl Into<String>,
    ) -> Diagnostic {
        Diagnostic(
            self.offset,
            self.width,
            crate::Message {
                text: msg.into(),
                code,
                category,
                details: None,
            },
        )
    }
    pub fn integer(self) -> Result<i128, Diagnostic> {
        self.text
            .parse()
            .map_err(|_| self.error("expected a whole-number decimal literal"))
    }
}

fn identifier_len(s: &str) -> usize {
    s.bytes()
        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
        .count()
}

fn starts_ident(s: &str) -> bool {
    s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

fn quoted_len(s: &str) -> Result<usize, &'static str> {
    let mut escaped = false;
    for (i, c) in s.char_indices().skip(1) {
        if c == '\n' || c == '\r' {
            break;
        }
        if escaped {
            escaped = false;
        } else if c == '"' {
            return Ok(i + 1);
        } else if c == '\\' {
            escaped = true;
        }
    }
    Err("unterminated quoted literal")
}

fn scan(s: &str) -> Result<(&'static str, usize), &'static str> {
    let c = s.chars().next().unwrap();
    if c.is_whitespace() {
        return Ok(("space", c.len_utf8()));
    }
    if s.starts_with("//") {
        return Ok(("comment", s.find(['\r', '\n']).unwrap_or(s.len())));
    }
    if let Some(body) = s.strip_prefix("/*") {
        return body
            .find("*/")
            .map(|i| ("comment", i + 4))
            .ok_or("unterminated block comment");
    }
    if starts_ident(s) {
        let n = identifier_len(s);
        let kind = match &s[..n] {
            "function" | "export" | "import" | "type" | "linear" | "resource" | "bundle"
            | "either" | "ability" | "grant" | "bind" | "start" | "set" | "show" | "lend"
            | "myself" | "itself" | "where" | "if" | "else" | "match" | "return" | "for" | "in"
            | "while" | "break" | "continue" | "true" | "false" | "shadow" => "keyword",
            _ => "identifier",
        };
        return Ok((kind, n));
    }
    if c.is_ascii_digit() {
        let mut n = s.bytes().take_while(u8::is_ascii_digit).count();
        if s[n..].starts_with('.') && s.as_bytes().get(n + 1).is_some_and(u8::is_ascii_digit) {
            n += 1 + s[n + 1..].bytes().take_while(u8::is_ascii_digit).count();
        }
        return Ok(("number", n));
    }
    if c == '"' {
        return Ok(("literal", quoted_len(s)?));
    }
    if let Some(body) = s.strip_prefix('\'') {
        let length = identifier_len(body);
        if !starts_ident(body) || !body[length..].starts_with('\'') {
            return Err("single quotes must enclose one ASCII identifier");
        }
        if matches!(&body[..length], "myself" | "itself") {
            return Err("myself and itself cannot be escaped as identifiers");
        }
        return Ok(("identifier", length + 2));
    }
    for op in ["->", "!=", "==", ">=", "<=", "&&", "||", "=>"] {
        if s.starts_with(op) {
            return Ok(("symbol", op.len()));
        }
    }
    if "{}()[]:,.!?=+-*/%|<>;".contains(c) {
        return Ok(("symbol", 1));
    }
    Err("unexpected character")
}

/// Preserve scalar declaration byte identities without publishing comments.
pub(crate) fn public_spelling(source: &str) -> Result<String, Diagnostic> {
    let mut result = String::new();
    let mut rest = source;
    while !rest.is_empty() {
        let (kind, n) = scan(rest).map_err(|why| Diagnostic(result.len(), 1, why.into()))?;
        if matches!(kind, "space" | "comment") {
            result.push_str(&" ".repeat(n))
        } else {
            result.push_str(&rest[..n])
        }
        rest = &rest[n..];
    }
    Ok(result)
}
pub fn lex(source: &str) -> Result<Vec<Token<'_>>, Diagnostic> {
    let mut tokens = Vec::new();
    let mut offset = 0;
    while offset < source.len() {
        let (kind, len) = scan(&source[offset..]).map_err(|e| Diagnostic(offset, 1, e.into()))?;
        if kind != "space" && kind != "comment" {
            let spelling = &source[offset..offset + len];
            tokens.push(Token {
                offset,
                kind,
                text: spelling.trim_matches('\''),
                width: spelling.chars().count(),
            });
        }
        offset += len;
    }
    Ok(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn comments_and_identifiers() {
        let tokens = lex("/* λ */ bind shadow_state to 0.5 // end").unwrap();
        assert_eq!(
            tokens.iter().map(|t| (t.kind, t.text)).collect::<Vec<_>>(),
            [
                ("keyword", "bind"),
                ("identifier", "shadow_state"),
                ("identifier", "to"),
                ("number", "0.5")
            ]
        );
    }
    #[test]
    fn keywords_and_escaped_identifiers_have_distinct_token_kinds() {
        let keywords = "function export import type linear resource bundle either ability grant bind start set show lend myself itself where if else match return for in while break continue true false shadow";
        assert!(lex(keywords).unwrap().iter().all(|t| t.kind == "keyword"));
        let identifiers =
            "fn pub let mut struct enum trait impl self Self to at 'function' 'shadow' 'start'";
        let tokens = lex(identifiers).unwrap();
        assert!(tokens.iter().all(|t| t.kind == "identifier"));
        assert_eq!(
            tokens[12..].iter().map(|t| t.text).collect::<Vec<_>>(),
            ["function", "shadow", "start"]
        );
        for source in ["'myself'", "'itself'"] {
            assert!(lex(source)
                .unwrap_err()
                .2
                .text
                .contains("cannot be escaped"));
        }
        for source in ["'two words'", "'9name'", "''", "'open", "'na-me'", "'é'"] {
            assert!(lex(source)
                .unwrap_err()
                .2
                .text
                .contains("one ASCII identifier"));
        }
    }

    #[test]
    fn incomplete_tokens_fail() {
        for s in ["r#", "r#shadow", "r#value", "/*", "\"abc", "@"] {
            assert!(lex(s).is_err());
        }
    }
}
