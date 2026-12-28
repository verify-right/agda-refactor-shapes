# agda-refactor-shapes

Shapes from functional programming and category theory, stated only to search
for them in other Agda libraries. The library depends on agda-stdlib alone.

| Module | Shape | Derived laws |
|---|---|---|
| `Shape.Extension` | extension along generators (free object, `foldMap`, evaluation) | congruence, agreement on generators, fusion, identity, associativity, map fusion |
| `Shape.Extension`, `IsGenerating` and `IsExpansion` | uniqueness alone: maps with a given property (linear, multilinear) are determined by the generators | with existence, the full universal property (`extension`, `extension′`) |
| `Shape.Separate` | functions of n variables that are extensions in each variable (multilinear maps) | uniqueness, congruence, fixing some variables, closure under operations, existence |
| `Shape.Action` | monoid action, equivariant map | commuting and inverse actions, composition |
| `Shape.Galois` | Galois connection | unit, counit, monotonicity, closure operator, joins, closing in stages (`closure-∨`) |
| `Shape.Quotient` | factorization through a quotient | fusion |
| `Shape.Fold` | monoid, homomorphism, fold, list homomorphism | fusion, `foldMap`, concatenation, `map`, permutation |
| `Shape.Sum` | sum over a finite index: addition, scaling, exchange, splitting | the sum of zeros |
| `Shape.Fibre` | sums over the fibres of a map (left Kan extension on finite sets; with products and powers, the right one), indicators of equality | uniqueness, identity, composition |
| `Shape.Pointwise` | maps of functions that preserve pointwise relations, addition, scaling | none |
| `Shape.Functor` | functor, contravariant functor, bifunctor, profunctor, functor of three arguments | squares, inverses, the maps of one argument and their commutation |
| `Shape.Joint` | two maps on separate parameters, each a functor, that commute | the joint functor and its uniqueness, any order, three parameters, composition on both sides |
| `Shape.WildMagic` | the common form of functors, monads, applicative functors and actions: `run` respects identity and composition, both given as relations | inverse maps, commuting squares |
| `Shape.Natural` | natural transformation, Yoneda | composition, the Yoneda lemma in both variances |
| `Shape.Monad` | applicative functor, monad, relative monad | `map` with `⊛` and `>>=`; renaming of variables |
| `Shape.Elimination` | dependent elimination and induction with their computation rules | uniqueness, fusion, composition of two eliminations |
| `Shape.Lens` | lens | setting twice, composition of updates |
| `Shape.Tambara` | Tambara module, for objects of any type | naturality of an optic |
| `Shape.Tensor` | tensor product on a category, up to renaming of objects | splitting f ⊗ g into two steps, inverses, the Tambara module g ↦ id ⊗ g |
| `Shape.Monoidal` | maps that respect a product up to a relation: homomorphisms for =, (op)lax monoidal functors between ordered monoids for ≤ | products of lists, powers, composition, pointwise product |
| `Shape.Elements` | category of elements of a presheaf (Grothendieck construction) | the category laws, the map of arrows given by a natural transformation |
| `Shape.ElementsProduct` | elements of two presheaves | pairs of arrows; the map of two arrows given by an operation with two arguments that commutes with the actions |

## Add a shape

1. Write a record. Its parameters are the operations; its fields are the laws.
2. Below it, prove the derived laws as lemmas that take the record as an argument.
   Variables bound before the last record argument must match fixed functions;
   variables bound after it match any term.
3. The name of a relation decides what it matches: `≈` an equality; `≤` or `⊑`
   any relation except an equality; `~` any relation.
4. Use separate operation parameters (`lift`, `lift′`) where an operation occurs at two types.
5. Put the characteristic law last. It is enough to report the shape; otherwise two laws are needed.
   Congruences do not count.
6. Check the file and run `../aegle/tools/aegle-local add src/Shape/NAME.agda`.

Type arguments are ignored. An argument of function type in a law matches only functions.

## Search

    ../aegle/tools/find-shapes                     # all shapes
    ../aegle/tools/find-shapes --by-hand MODULE    # one module

`BY HAND` lists lemmas proved by induction that a derived law might replace.
Agda must check each replacement.
