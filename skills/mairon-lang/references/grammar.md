# Grammar accepted by the prototype

```ebnf
file        = { "import" name | refinement | resource | function } ;
resource    = "linear" "resource" name ;
refinement  = "type" name "=" "u16" "where" comparison { "&&" comparison } ;
comparison  = "itself" relop number ;
function    = [ "export" ] "function" name "(" [ parameter { "," parameter } ] ")"
              "->" type_name [ "!" "{" [ name { "," name } ] "}" ]
              block ;
block       = "{" { statement } ( "return" expr | conditional | "shadow" "{" "return" expr "}" ) "}" ;
statement   = "bind" name "to" expr | "start" name "at" expr | "Disk" "." "close" "(" name ")" ;
conditional = "if" ( expr | "bind" name "to" "Disk" "." "open" "(" path ")" )
              block "else" block ;
relop       = "==" | "!=" | "<" | "<=" | ">" | ">=" ;
expr        = sum { relop sum } ;
sum         = product { ( "+" | "-" ) product } ;
product     = primary { ( "*" | "/" | "%" ) primary } ;
primary     = "true" | "false" | number | name | [ name "." ] name "(" [ expr { "," expr } ] ")"
              | "(" expr ")" | ( "show" | "lend" ) name ;
parameter   = name ":" [ "show" | "lend" ] type_name ;
type_name   = name | "Unseen" "<" ( "u16" | "bool" ) ">" | "UnseenSource" "<" "u16" ">" ;
```

`Disk.open` requires a shared `FileRead` parameter bound to the target file. A path literal cannot authorize access. The success arm binds an owned built-in `FileHandle`. `Disk.close` consumes an owned `FileHandle`. Both require the `Disk` capability.

The host-issued `UnseenSource<u16>` is linear. Call `UnseenSource.read(input)` once per source or transfer the owned source. The result is protected. The hosted native subset starts with acquisition, permits a chain of protected moves or comparisons with public literals, and ends with a public integer literal.

A type name resolves to `bool`, `u16`, a named refinement, or a resource declared with `linear resource Name`. Each refinement has base `u16`. A bare value name refers to a parameter or a local in scope. A name followed by parentheses calls a function declared anywhere in the same file. Arguments must satisfy the callee's parameter types, and its result type must satisfy the caller's return type.

Supported capabilities are `Console`, `Disk`, `Network`, `Clock`, `Random`, `Env`, and `Shadow`. Each may occur once in a signature. An omitted or empty list declares a pure function. `Shadow` requires module approval bound to a distributor-authorized project snapshot. In `shadow { return expr }`, Forge trusts the return refinement and still checks the expression and its underlying type.

An import names a `.mai` file in the entry file's directory. It makes that module's public functions callable by qualified name. Imports are local to the declaring file. A function's signature resolves its type names in its defining file. User-defined resources from different files stay distinct even if they share a name.

A `show` parameter accepts shared access to the same declared resource type. Explicit `show name` and `lend name` must be call arguments. A `lend` argument needs a mutable `start` binding or a `lend` parameter. Exclusive access conflicts with every overlapping borrow of the same handle. Exclusive references move when used by value. Arguments are evaluated left to right, and borrows remain active through the call. A function can copy and forward a shared parameter. Return types must be owned values.

Use unsigned decimal integer literals. The parser accepts values through the maximum `u64` literal. A returned value must also fit `u16` (0 through 65535) and meet every condition in its result type.

Names start with an ASCII letter or underscore and may continue with ASCII letters, underscores, and digits. Single quotes escape keywords as names, except `myself` and `itself`. Quoted and unquoted spellings of the same ordinary name refer to the same binding. `to` and `at` are contextual separators and remain ordinary identifiers elsewhere. Whitespace, `//` line comments and non-nesting `/* ... */` comments separate tokens. Omit statement terminators.
