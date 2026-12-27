{-# OPTIONS --safe --without-K #-}

-- Maps φ that respect a product up to a relation ~: φ ε ~ ι and
-- φ (u ∙ v) ~ φ u ∘ φ v. This is `Shape.Fold.IsHomomorphism`, whose relation is
-- arbitrary. For an equality, φ is a homomorphism; for ≤ it is submultiplicative
-- and for the converse of ≤ supermultiplicative. Between ordered monoids these
-- are the strong, oplax and lax monoidal functors.
-- The laws below need ~ reflexive and transitive and ∘ monotone, not symmetry.
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- 1998, section XI.2.
module Shape.Monoidal where

open import Level using (Level)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Nat.Base using (zero; suc)
open import Data.Nat.GeneralisedArithmetic using (fold)
open import Shape.Fold using (IsHomomorphism)

private variable
  l m n r s : Level

module _ {M : Set m} {N : Set n} {_~_ : N → N → Set r} {_∙_ : M → M → M} {ε : M} {_∘_ : N → N → N} {ι : N} {φ : M → N}
    (H : IsHomomorphism _~_ _∙_ ε _∘_ ι φ) (~-refl : ∀ {u} → u ~ u) (~-trans : ∀ {u v w} → u ~ v → v ~ w → u ~ w)
    (∘-mono : ∀ {u v w z} → u ~ v → w ~ z → (u ∘ w) ~ (v ∘ z)) where
  open IsHomomorphism H

  -- A product of any number of factors, which may differ.
  hom-foldr : ∀ us → φ (foldr _∙_ ε us) ~ foldr (λ u v → φ u ∘ v) ι us
  hom-foldr []       = φ-ε
  hom-foldr (u ∷ us) = ~-trans (φ-∙ u _) (∘-mono ~-refl (hom-foldr us))

  hom-power : ∀ u k → φ (fold ε (u ∙_) k) ~ fold ι (φ u ∘_) k
  hom-power u zero    = φ-ε
  hom-power u (suc k) = ~-trans (φ-∙ u _) (∘-mono ~-refl (hom-power u k))

-- Composition. The second map must respect the relation of the first.
hom-compose : {L : Set l} {M : Set m} {N : Set n} {_~_ : M → M → Set r} {_≈_ : N → N → Set s}
  {_∙_ : L → L → L} {ε : L} {_∘_ : M → M → M} {ι : M} {_⋆_ : N → N → N} {η : N} {φ : L → M} {ψ : M → N} →
  (∀ {u v w} → u ≈ v → v ≈ w → u ≈ w) → (∀ {u v} → u ~ v → ψ u ≈ ψ v) →
  IsHomomorphism _~_ _∙_ ε _∘_ ι φ → IsHomomorphism _≈_ _∘_ ι _⋆_ η ψ →
  IsHomomorphism _≈_ _∙_ ε _⋆_ η (λ u → ψ (φ u))
hom-compose ≈-trans ψ-mono F G = record
  { φ-ε = ≈-trans (ψ-mono F.φ-ε) G.φ-ε
  ; φ-∙ = λ u v → ≈-trans (ψ-mono (F.φ-∙ u v)) (G.φ-∙ _ _)
  }
  where
  module F = IsHomomorphism F
  module G = IsHomomorphism G

-- The pointwise product of two such maps, if products in N can be interchanged.
hom-product : {M : Set m} {N : Set n} {_~_ : N → N → Set r} {_∙_ : M → M → M} {ε : M} {_∘_ : N → N → N} {ι : N} {φ ψ : M → N} →
  (∀ {u v w} → u ~ v → v ~ w → u ~ w) → (∀ {u v w z} → u ~ v → w ~ z → (u ∘ w) ~ (v ∘ z)) →
  (ι ∘ ι) ~ ι → (∀ u v w z → ((u ∘ v) ∘ (w ∘ z)) ~ ((u ∘ w) ∘ (v ∘ z))) →
  IsHomomorphism _~_ _∙_ ε _∘_ ι φ → IsHomomorphism _~_ _∙_ ε _∘_ ι ψ →
  IsHomomorphism _~_ _∙_ ε _∘_ ι (λ u → φ u ∘ ψ u)
hom-product ~-trans ∘-mono unit interchange F G = record
  { φ-ε = ~-trans (∘-mono F.φ-ε G.φ-ε) unit
  ; φ-∙ = λ u v → ~-trans (∘-mono (F.φ-∙ u v) (G.φ-∙ u v)) (interchange _ _ _ _)
  }
  where
  module F = IsHomomorphism F
  module G = IsHomomorphism G
