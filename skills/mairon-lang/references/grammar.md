# Grammar accepted by the prototype

In array projects a public copyable bundle can carry fixed arrays and bounded fields through `while`. Use `set state to next` for a compatible bundle, snapshot, call result or established payload. A field update must preserve every enclosing predicate by itself. A whole replacement must satisfy them on the completed value. Do not rely on a pre-loop fact about a changed field or assume that a loop ran. A direct array field can use the unit-step prefix or suffix rule below; replacing the bundle from an unrelated value loses that history.

For local bundles, finite initial bounds, literal replacements and checked results with argument-independent bounds can establish ranges for direct numerical fields and one-dimensional numerical arrays. A conditional replacement contributes even when another path keeps the old value. The inferred array range need not distinguish individual positions.

Apply the array subset to the entire project when any reachable module uses fixed-length arrays. Keep pure functions over refinements, public copyable composites, and fixed-length arrays. Ordinary non-generic functions using arrays of scalars or refinements may be imported and exported across modules; module-local composites and generic functions remain local. Unused generic declarations still undergo requirement checks. Match array dimensions and ordered nominal type arguments exactly, even for refinements with equal bounds. Omit effects, resources, loans, shadow, and protected values at every depth.

```ebnf
array_type = "Array" "<" (scalar | array_type | nominal_type | type_parameter) "," digits ">" ;
array_value = expr ;
array_literal = "[" [ expr { "," expr } ] "]" ;
array_bind = "bind" name [ ":" array_type ] "to" array_value
           | "start" name [ ":" array_type ] "at" array_value ;
step = "[" expr "]" | "." name ;
array_set = "set" name { step } "to" expr ;
array_read = name { step } [ "." "length" ] ;
digits     = digit { digit } ;
```

An array literal is an expression. Supply exactly the declared count at each level and a type context for every empty list, even in unused templates. For example, `bind rows:Array<Array<T,0>,2> to [[],[]]` supplies both inner element types. Without a declared context each element is inferred independently: equal numerical bounds do not make distinct named types interchangeable. Match dimensions, nominal declarations and ordered arguments at calls and returns. Give every numerical leaf of an aggregate parameter a finite named refinement. Copies capture the current version; replace only mutable locals. Establish 0 ≤ index < length independently at every bracket, and guard Either payloads by alternative. Keep payload field names distinct. Preserve every enclosing bundle predicate or replace the whole value at once. Array modules support simple natural-field arithmetic comparisons, not arbitrary relational proofs. Never lend arrays. Check with `forge check`, compile natively on Windows x64 and Linux x86-64 with `forge build`, and verify standalone artifacts without Z3 using `forge verify`. Native frames are limited to 4088 bytes per function and 4096 bytes of code.

Use `while i < a.length` with a positive constant step, or count down from the length with `while i > 0` and decrement before reading. Advance on every `continue` path. `break` does not imply completion. For a partial traversal, check the limit against every required capacity before the loop. A stable limit can come from a field or call result. Keep a snapshot if you need to change the original. For a precise prefix or suffix, use an exact start, a unit step, one unconditional write per visit at a fixed offset from the counter and no explicit transfers. Capture snapshots with `bind` before the loop or before a write within the iteration. Branches, nested loops and whole replacements can lose precise bounds. For indefinite traversal of a nonempty array, `while true` can use a comparison and reset to zero at the length; avoid explicit transfers. Every carried number must stay finitely bounded. Both Forge and Council must establish safety.

Use guards on the values supplied to the constructor. For example, `length <= data.length - offset` can establish a sum bound after proving `offset <= data.length`. Reversed comparisons, commuted sums and equivalent strict whole-number bounds work within the checked normalization limits. Establish every conjunct on every continuing path. A snapshot can retain its original relationship; a replacement needs its own proof. Equal ranges do not identify values.

Array functions share a work budget for predicates, indexed reads, writes, branches and loops. Terminal and continuing conditionals and loops charge for retained scope and comparison facts. Explicit initializer positions count toward that scope. A large array parameter consumes one parameter slot regardless of its count.

Count each distinct generic application once across the project. An ordinary bundle containing a field of type `Box<bool>` consumes one slot for `Box<bool>` if this is its first use. Both declarations contribute to the project’s token and verification budgets.

Nested finite applications such as `Box<Box<bool>>` are permitted. A recursive call that grows an argument from `T` to `Box<T>` is invalid, even through an ordinary helper. Different literal values of a single inferred type share the same application. Distinct named refinements consume distinct slots even when their widths match.

In generic numerical calls, a typed operand can determine the family of a nested literal expression in either order. For an `integer` binding `n`, both `identity((1 + 2) + n)` and `identity(n + (1 + 2))` infer `integer`. Already typed `natural` and `integer` operands cannot mix. Verified result bounds can differ across calls to the same function.

For parameters `values:Array<T,1>` and `fallback:T`, pass `[a]` rather than `[1]` if `a` has the required named type. The array is inferred independently. A result-only call passed as `fallback` can use the identity established by `[a]` even when the fallback argument appears first.

For local pure generics, write `function identity<T>(value: T) -> T { return value }` and call `identity(42)`. Type parameters use ordinary identifiers, separated by commas. Outside array projects, generic modules cannot mix in imports, exports, protected operations or effects. In array projects, an ordinary export can call a local generic. Keep qualified imported calls outside modules that need generic inference. Unused templates are checked without generating code. Requirements flow through ordinary calls, including reordered parameters and nested applications. A caller of a generic function that compares two values with `>` must supply values that support ordering. Inspect the declaration and operand sites with `forge parse` and the call chain with `forge --json check` on a failing program. No constraint annotations are needed.

Use `forge check` for scalar generic resource transfers. `show T` permits shared access. `lend T` requires exclusive access. An explicit reborrow ends after the call. A second use on the same path can impose a `Copy` obligation, including through a nested call. Declare no composites in a generic module containing linear resources.

An indefinite loop can prevent fallthrough. A literal `if true` can also establish that a return is reached. Both arms still undergo declaration checks. In constant expressions, `-7 / 3` is `-3` and `-7 % 3` is `2`. Check intermediate values and divisors even in unused templates.

For example, after `bind zero: T to 0` and `bind copy to zero`, both `value / copy` and `value % copy` fail declaration checking. The same applies when a straight-line generic helper receives the known zero as its divisor.

Write `bundle Pair<A,B> { left: A right: B }` and construct it with `Pair<natural,bool> { left: 42 right: true }`. A function parameter of type `Pair<T,T>` requires two identical type arguments. This includes the names of numerical refinements. Ordinary and generic functions can accept and return nested instances. For `either Choice<T> { Empty Value { item: T } }`, use `Choice<Pair<natural,bool>>.Value` with its payload and the same qualified alternative in a guard.

```ebnf
file        = { "import" name | refinement | resource | function | composite } ;
parameters  = "<" name { "," name } ">" ;
application = name [ "<" application { "," application } ">" ] ;
composite   = "bundle" name [ parameters ] fields [ "where" relation { "&&" relation } ]
            | "either" name [ parameters ] "{" alternative { alternative } "}" ;
fields      = "{" { name ":" application } "}" ;
alternative = name [ fields ] ;
relation    = field_sum relop field_sum ;
field_sum   = (* arithmetic using itself.field paths and whole numbers *) ;
constructor = application "." name | application "{" "}" | application [ "." name ] "{" name ":" expr { name ":" expr } "}" ;
resource    = "linear" "resource" name ;
refinement  = "type" name "=" ( "natural" | "integer" ) "where" comparison { "&&" comparison } ;
comparison  = "itself" relop signed_num ;
signed_num  = [ "-" ] number ;
function    = [ "export" ] "function" name [ parameters ] "(" [ parameter { "," parameter } ] ")"
              "->" type_name [ "!" "{" [ name { "," name } ] "}" ]
              block ;
block       = "{" { statement } [ "break" | "continue" | "return" [ expr ] | "shadow" "{" "return" expr "}" ] "}" ;
statement   = "bind" name [ ":" application ] "to" expr
            | "start" name [ ":" application ] "at" expr
            | "set" name { "." name } "to" expr | "Disk" "." "close" "(" name ")"
            | conditional | "while" expr block ;
conditional = "if" expr { "&&" expr } block [ "else" (block | conditional) ]
            | "if" "bind" name "to" "Disk" "." "open" "(" name ")" block "else" block ;
relop       = "==" | "!=" | "<" | "<=" | ">" | ">=" ;
expr        = sum { relop sum } ;
sum         = product { ( "+" | "-" ) product } ;
product     = unary { ( "*" | "/" | "%" ) unary } ;
unary       = "-" unary | (primary | constructor) { "." name } ;
primary     = "true" | "false" | number | name | [ name "." ] name "(" [ expr { "," expr } ] ")"
              | "(" expr ")" | ( "show" | "lend" ) name ;
parameter   = name ":" [ "show" | "lend" ] type_name ;
type_name   = application | "Unseen" "<" type_name ">" | "UnseenSource" "<" name ">" ;
```

Binding annotations can name local composites. Use public numbers, Booleans, unit or finite nested composites. Declare one or more alternatives. Write `Light.Red` for a payloadless value. In `x == T.A`, the right side designates the alternative, including when it requires fields. Use the exact concrete type arguments in a generic alternative guard. Comparing two values of the same concrete type tests full equality. A comparison with an ordinary field cannot establish an alternative. After a branch, a payload is available when every continuing path establishes that alternative. After a loop, check mutable alternatives again. A returning arm can exclude a variant from a later continuation. In composite functions `else if` and short-circuit `&&` are available in conditionals.

Name all fields of a bundle or payload. Use empty braces only for a declared empty bundle, such as `Done {}` for `bundle Done {}`. Use the qualified name alone for a payloadless alternative. Fields may appear in any order. Keep the two sides of a bundle predicate in the same numerical family and use `==`, `<`, `<=`, `>` or `>=`. Use finite input domains. The checker can use an input bundle's linear equality together with a comparison on its immutable fields. Change related fields together with a whole-value assignment.

Return bundles and Either values directly, including from early exits and after loops. Each numerical result field uses independent bounds. Mixed natural and integer fields are supported. One invocation supplies the entire result. Unit and empty bundle fields need no data slots. They still require the call to complete. Large values and nested calls can exhaust frame, stack or proof budgets. Loop guards needing temporaries and complex relational proofs can also fail verification. Keep `main` numerical or unit.

Use ordinary direct imports and exported scalar functions in public native projects. Both callers and imported functions can use local composites. Forge rejects `export` on functions with composite parameters or results. Keep resource and effect operations separate from composite operations for checking. Active native composites require an effect-free public project. Protected or ownership-bearing fields remain unsupported.

`Disk.open` requires a shared `FileRead` parameter bound to the target file. A path literal cannot authorize access. The success arm binds an owned built-in `FileHandle`. `Disk.close` consumes an owned `FileHandle`. Both require the `Disk` capability.

The host-issued `UnseenSource<T>` is linear and requires `T` to be a named `natural` refinement admitting the complete two-byte acquisition domain `0..=65535` with no excluded values inside `0..=65535` (narrower domains and domains with exclusions fail closed). Call `UnseenSource.read(input)` once per source or transfer the owned source. The result is protected (`Unseen<T>`) and preserves the established `0..=65535` acquisition domain across subsequent secret contracts. The hosted native subset starts with acquisition, permits a chain of protected moves or comparisons with public literals, and ends with a public `natural` literal.

A type name resolves to `unit`, `bool`, `natural` (non-negative mathematical integers $\ge 0$), `integer` (signed mathematical integers), a named refinement over `natural` or `integer`, or a resource declared with `linear resource Name`. Public fixed-width integer types (`u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`) do not exist in the surface language. Finite mathematical bounds are mandatory for each numerical parameter. Forge can infer them for public `natural` and `integer` parameters from all verified calls, including callers in other modules. Named refinements remain authoritative. Protected numerical parameters require finite declared refinements. Unrefined `natural` or `integer` return types are permitted when the compiler can infer finite bounds from the function body.

Continuing arms of a public Boolean conditional reach the following statement. An omitted `else` leaves the preceding state on the false path. Branch-local bindings end at the closing brace of their arm. Every reachable completion requires an explicit `return`. A bare `return` requires `-> unit`. Unit has a single value and no literal syntax. Use an ordinary call to obtain a unit value for a binding, argument, or return expression. A returning `main() -> unit` exits successfully without printing a result.

Use `while condition { ... }` with a public Boolean. `break` and `continue` target the nearest loop. `return` leaves the function. For counted repetition, use a strict `<` or `>` comparison between a changing counter and a literal or fixed bound, in either order. Every repeating path needs the same nonzero net counter step toward the bound. Check intermediate values and possible overshoot against the binding type.

Forge composes updates through snapshots, local bindings, simple pure calls and joined branches. It can bound other values that change by a constant or a linear expression in the counter on each path. Use literal thresholds on the counter for conditional updates and transfers. A literal guard on a carried field can narrow the range inside the body even when a different field changes alternatives. Some nested loops with fixed bounds can update outer state. Iteration-local calls need a loop-free call tree. Unproved edges fail verification.

The same syntax supports loops with no counter. Forge can check several changing Booleans, stable numerical intervals and some conserved sums. For example, start `x` at 0 and `y` at 100. Inside `while true`, use `if x == 100 { set x to 0 set y to 100 } else { set x to x + 1 set y to y - 1 }`. Both values stay between 0 and 100. The sum at each header is 100.

Verification checks every intermediate operation. Native publication requires verified return contracts and machine correspondence. A safe loop can be published even when Forge cannot predict whether it returns or what it returns. A function can return for some arguments and continue indefinitely for others.

This entry takes two steps. The verified numerical return bounds are 1 through 42. The receipt leaves execution behavior unclaimed. Running the program prints 1.

```mairon
function main() -> natural {
    start a at true
    start b at true
    start n at 1
    while a {
        set a to b
        set b to false
        if n == 1 { set n to 42 } else { set n to 1 }
    }
    return n
}
```

Division (`/`) and remainder (`%`) use Euclidean semantics ($a = b \cdot q + r$, $0 \le r < |b|$) with zero divisors and signed `i64::MIN / -1` rejected statically. Mixing already typed `natural` and `integer` values in arithmetic or comparisons is rejected; non-negative literals adapt to the expected family, while negative literals and unary `-` belong exclusively to `integer`. Numerical comparisons require both operands to share a common 64-bit signed or unsigned domain. Forge automatically selects compact 8/16/32/64-bit signed or unsigned internal storage representations and widens intermediate arithmetic to 64 bits. `main()` may return any bounded `natural` or `integer` value up to 64-bit unsigned or signed range.

A signed divisor may span both signs if a checked refinement or guard excludes zero for the current value. Use `if d != 0` or return from `if d == 0` before the operation. Both `/` and `%` must also rule out the signed 64-bit minimum paired with `-1`.

A bare value name refers to a parameter or a local in scope. A name followed by parentheses calls a function declared anywhere in the same file. Arguments must satisfy the callee's parameter types, and its result type must satisfy the caller's return type.

In scalar code an annotation on `bind` or `start` names a public whole-number or Boolean type, including a named whole-number refinement. Without an annotation, the initializer supplies the type. The initializer is mandatory. `bind` establishes an immutable local. `set` takes an available mutable public whole number or Boolean and evaluates its expression before replacing the value. The binding's contract stays fixed. Each assignment has its own bounds and must satisfy every refinement predicate. A continuation uses the joined values established by the continuing arms. Guard facts describe the value tested, and scalar copies retain their sampled values. The grammar has no assignment expressions, compound assignments, dereferenced targets or source-level width annotations.

Supported capabilities are `Console`, `Disk`, `Network`, `Clock`, `Random`, `Env`, and `Shadow`. Each may occur once in a signature. An omitted or empty list declares a pure function. `Shadow` requires module approval bound to a distributor-authorized project snapshot. In `shadow { return expr }`, Forge trusts the return refinement and still checks the expression and its underlying type.

An import names a `.mai` file in the entry file's directory. It makes that module's public functions callable by qualified name. Imports are local to the declaring file. A function's signature resolves its type names in its defining file. User-defined resources from different files stay distinct even if they share a name.

A `show` parameter accepts shared access to the same declared resource type. Explicit `show name` and `lend name` must be call arguments. A `lend` argument needs a mutable `start` binding or a `lend` parameter. Exclusive access conflicts with every overlapping borrow of the same handle. Exclusive references move when used by value. Arguments are evaluated left to right, and borrows remain active through the call. A function can copy and forward a shared parameter. Return types must be owned values.

Use decimal integer literals (with optional leading `-` for `integer`). Values must stay within supported 64-bit unsigned (`0..=18446744073709551615`) or signed (`-9223372036854775808..=9223372036854775807`) native representation bounds and satisfy every condition in their declared type.

Names start with an ASCII letter or underscore and may continue with ASCII letters, underscores, and digits. Single quotes escape keywords as names, except `myself` and `itself`. Quoted and unquoted spellings of the same ordinary name refer to the same binding. `to` and `at` are contextual separators and remain ordinary identifiers elsewhere. Whitespace, `//` line comments and non-nesting `/* ... */` comments separate tokens. Omit statement terminators.

A newline separates tokens without ending a declaration. A `bundle` predicate can start with `where` on the same line as the closing `}` or on the next line.
