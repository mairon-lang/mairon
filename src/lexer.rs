use crate::Diagnostic;

#[derive(Debug, Copy, Clone)]
pub struct Token<'a> {
    pub offset: usize,
    pub kind: &'static str,
    pub text: &'a str,
}

impl<'a> Token<'a> {
    pub fn error(self, msg: impl Into<String>) -> Diagnostic {
        Diagnostic(self.offset, self.text.chars().count(), msg.into())
    }
    pub fn integer(self) -> Result<u64, Diagnostic> {
        self.text
            .parse()
            .map_err(|_| self.error("expected a decimal integer in the u64 literal range"))
    }
    pub fn name(self) -> &'a str {
        self.text.strip_prefix("r#").unwrap_or(self.text)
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

fn quoted_len(s: &str, delimiter: char) -> Result<usize, &'static str> {
    let mut escaped = false;
    for (i, c) in s.char_indices().skip(1) {
        if c == '\n' || c == '\r' {
            break;
        }
        if escaped {
            escaped = false;
        } else if c == delimiter {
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
    if let Some(name) = s.strip_prefix("r#") {
        if !starts_ident(name) {
            return Err("expected identifier after r#");
        }
        return Ok(("identifier", 2 + identifier_len(name)));
    }
    if starts_ident(s) {
        let n = identifier_len(s);
        let kind = match &s[..n] {
            "fn" | "let" | "mut" | "type" | "linear" | "resource" | "where" | "if" | "else"
            | "match" | "return" | "for" | "in" | "while" | "true" | "false" | "shadow"
            | "import" | "pub" | "struct" | "enum" | "trait" | "impl" => "keyword",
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
    if c == '"' || c == '\'' {
        return Ok(("literal", quoted_len(s, c)?));
    }
    for op in ["->", "!=", "==", ">=", "<=", "&&", "||", "=>"] {
        if s.starts_with(op) {
            return Ok(("symbol", op.len()));
        }
    }
    if "{}()[]:,.!?=+-*/%&|<>;".contains(c) {
        return Ok(("symbol", 1));
    }
    Err("unexpected character")
}

pub fn lex(source: &str) -> Result<Vec<Token<'_>>, Diagnostic> {
    let mut tokens = Vec::new();
    let mut offset = 0;
    while offset < source.len() {
        let (kind, len) = scan(&source[offset..]).map_err(|e| Diagnostic(offset, 1, e.into()))?;
        if kind != "space" && kind != "comment" {
            tokens.push(Token {
                offset,
                kind,
                text: &source[offset..offset + len],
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
    fn comments_and_raw_identifiers() {
        let tokens = lex("/* λ */ let r#shadow = 0.5 // end").unwrap();
        assert_eq!(
            tokens.iter().map(|t| (t.kind, t.text)).collect::<Vec<_>>(),
            [
                ("keyword", "let"),
                ("identifier", "r#shadow"),
                ("symbol", "="),
                ("number", "0.5")
            ]
        );
    }
    #[test]
    fn incomplete_tokens_fail() {
        for s in ["r#", "/*", "\"abc", "@"] {
            assert!(lex(s).is_err());
        }
    }
}
