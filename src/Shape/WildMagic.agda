{-# OPTIONS --safe --without-K #-}

-- The common form of functors, contravariant functors, monads, comonads,
-- applicative functors and actions: morphisms k are run on elements, and
-- running respects identity and composition.
--
--   morphisms from A to B    run k u
--   A → B                    map k u
--   B → A                    contramap k u
--   A → F B                  u >>= k
--   F A → B                  extend k u
--   F (A → B)                k ⊛ u
--   matrices                 k · u
--
-- Identity and composition are given by their graphs: Unit e says that e is an
-- identity, and Comp k f g that k is f followed by g. So composition may be any
-- expression in f and g, and both variances are covered. This is how the record
-- finds instances for which no named composition exists.
--
-- These two laws do not make run a monad or an applicative functor. Which one it
-- is depends on the type of the morphisms, and the other laws need proof.
-- Source: the types Abstraction and AbstractionLaw in WildMagic.scala of
-- https://github.com/lemastero/scala_typeclassopedia (branch wild_magic).
-- Shape.Category.IsPresheaf has the same laws for a composition that is a function.
module Shape.WildMagic where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  m x r s t : Level

record IsWildMagic {M : Set m} {X : Set x} (_≈_ : X → X → Set r) (Unit : M → Set s) (Comp : M → M → M → Set t)
    (run : M → X → X) : Set (m ⊔ x ⊔ r ⊔ s ⊔ t) where
  field
    isEquivalence : IsEquivalence _≈_
    run-id   : ∀ e u → Unit e → run e u ≈ u
    run-comp : ∀ k f g u → Comp k f g → run k u ≈ run g (run f u)

module _ {M : Set m} {X : Set x} {_≈_ : X → X → Set r} {Unit : M → Set s} {Comp : M → M → M → Set t}
    {run : M → X → X} (W : IsWildMagic _≈_ Unit Comp run) where
  open IsWildMagic W
  open IsEquivalence isEquivalence

  -- Morphisms that compose to an identity run to inverse maps.
  run-inverse : ∀ e f g u → Unit e → Comp e f g → run g (run f u) ≈ u
  run-inverse e f g u unit comp = trans (sym (run-comp e f g u comp)) (run-id e u unit)

  -- A commuting square of morphisms runs to a commuting square of maps.
  run-square : ∀ k f g f′ g′ u → Comp k f g → Comp k f′ g′ → run g (run f u) ≈ run g′ (run f′ u)
  run-square k f g f′ g′ u p q = trans (sym (run-comp k f g u p)) (run-comp k f′ g′ u q)
