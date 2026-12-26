# agda-refactor-shapes

Shapes from functional programming and category theory, stated only to search
for them in other Agda libraries. The library depends on agda-stdlib alone.

| Module | Shape | Derived laws |
|---|---|---|
| `Shape.Extension` | extension along generators (free object, `foldMap`, evaluation) | congruence, agreement on generators, fusion, identity, associativity, map fusion |
| `Shape.Action` | monoid action, equivariant map | commuting and inverse actions, composition |
| `Shape.Galois` | Galois connection | unit, counit, monotonicity, closure operator, joins |
| `Shape.Quotient` | factorization through a quotient | fusion |

## Add a shape

1. Write a record. Its parameters are the operations; its fields are the laws.
2. Below it, prove the derived laws as lemmas that take the record as an argument.
   Variables bound before the last record argument must match fixed functions;
   variables bound after it match any term.
3. The name of a relation decides what it matches: `≈` an equality; `≤` or `⊑`
   any relation except an equality; `~` any relation.
4. Use separate operation parameters (`lift`, `lift′`) where an operation occurs at two types.
5. Check the file and run `../aegle/tools/aegle-local add src/Shape/NAME.agda`.

## Search

    ../aegle/tools/find-shapes --shape IsExtension

`BY HAND` lists lemmas proved by induction that a derived law might replace.
Agda must check each replacement.
