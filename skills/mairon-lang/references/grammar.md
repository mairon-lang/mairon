# Grammar accepted by the prototype

```ebnf
file        = { refinement | function } ;
refinement  = "type" name "=" "u16" "where" comparison { "&&" comparison } ;
comparison  = "self" ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) number ;
function    = "fn" name "(" [ parameter { "," parameter } ] ")"
              "->" type_name [ "!" "{" [ name { "," name } ] "}" ]
              "{" "return" ( number | name [ "(" [ atom { "," atom } ] ")" ] ) "}" ;
atom        = number | name ;
parameter   = name ":" type_name ;
```

A type name resolves to `u16` or a refinement declared in the file. Each refinement has base `u16`. A bare value name refers to a parameter. A name followed by parentheses calls a function declared anywhere in the same file. Arguments must satisfy the callee's parameter types, and its result type must satisfy the caller's return type. Nested calls are outside the current grammar.

Supported capabilities are `Console`, `Disk`, `Network`, `Clock`, `Random`, and `Env`. Each may occur once in a signature. An omitted or empty list declares a pure function. Forge rejects `Shadow` while module approval is unimplemented.

Use unsigned decimal integer literals. The parser accepts values through the maximum `u64` literal. A returned value must also fit `u16` (0 through 65535) and meet every condition in its result type.

Names start with an ASCII letter or underscore and may continue with ASCII digits. Use `r#` to spell a keyword as a name. The prefix escapes the spelling, so `p` and `r#p` refer to the same name. Whitespace, `//` line comments and non-nesting `/* ... */` comments separate tokens. Omit statement terminators.
