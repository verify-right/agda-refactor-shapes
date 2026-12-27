{-# OPTIONS --safe --without-K #-}

-- Functions of several variables that are determined, in each variable
-- separately, by their values on generators.
--
-- Let lift extend a function on generators X along η : X → V. A map φ : V → M
-- is determined by its generators if φ v ≈ lift (φ ∘ η) v. If lift computes on
-- generators and respects ≈, these maps have the universal property of
-- Shape.Extension (determined-extension).
--
--   linear maps on Rⁿ     η i = eᵢ          lift g v = Σᵢ vᵢ · g i
--   lines in R            η b = 0 or 1      lift g r = (1 − r) · g 0 + r · g 1
--
-- F : Vⁿ → M is Separately determined if this holds in each variable. Then
--   * F is determined by its values on tuples of generators (separate-agree);
--   * an operation on M that commutes with lift preserves the property
--     (separate-op): sums, multiples, and lift itself in another variable;
--   * if lift commutes with itself, every function on tuples of generators
--     extends to exactly one such F (separate-extension).
-- For linear maps this is the universal property of the n-fold tensor power.
-- Reference: S. Lang, Algebra, revised 3rd ed., 2002, chapter XVI, section 1.
module Shape.Separate where

open import Data.Fin.Base using (zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; _++_; lookup; map)
open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)
open import Shape.Extension using (IsExtension)

private variable
  j m r v x : Level
  n k : ℕ

module Separate {X : Set x} {V : Set v} {M : Set m} {_≈_ : M → M → Set r} (isEquivalence : IsEquivalence _≈_)
    (η : X → V) (lift : (X → M) → V → M)
    (lift-cong : ∀ {f g} → (∀ a → f a ≈ g a) → ∀ u → lift f u ≈ lift g u) where

  open IsEquivalence isEquivalence

  Separately : (Vec V n → M) → Set (v ⊔ r)
  Separately {zero} F = ⊤
  Separately {suc n} F = (∀ u us → F (u ∷ us) ≈ lift (λ a → F (η a ∷ us)) u) × (∀ u → Separately (λ us → F (u ∷ us)))

  separate-agree : {F G : Vec V n → M} → Separately F → Separately G → (∀ as → F (map η as) ≈ G (map η as)) → ∀ us → F us ≈ G us
  separate-agree _ _ e [] = e []
  separate-agree (hF , tF) (hG , tG) e (u ∷ us) =
    trans (hF u us) (trans (lift-cong (λ a → separate-agree (tF (η a)) (tG (η a)) (λ as → e (a ∷ as)) us) u) (sym (hG u us)))

  separate-cong : {F G : Vec V n → M} → (∀ us → F us ≈ G us) → Separately F → Separately G
  separate-cong {zero} e _ = tt
  separate-cong {suc n} e (h , t) =
    (λ u us → trans (sym (e _)) (trans (h u us) (lift-cong (λ a → e _) u))) , λ u → separate-cong (λ us → e (u ∷ us)) (t u)

  -- If lift respects a relation on V, so does F.
  separate-respects : {_~_ : V → V → Set j} → (∀ g {u v} → u ~ v → lift g u ≈ lift g v) →
    {F : Vec V n → M} → Separately F → ∀ us vs → (∀ i → lookup us i ~ lookup vs i) → F us ≈ F vs
  separate-respects _ _ [] [] _ = refl
  separate-respects lift-~ (h , t) (u ∷ us) (v ∷ vs) e = trans (separate-respects lift-~ (t u) us vs (λ i → e (suc i)))
    (trans (h u vs) (trans (lift-~ _ (e zero)) (sym (h v vs))))

  -- Fixing the last variables, or the first ones.
  separate-prefix : {F : Vec V (n + k) → M} → Separately F → ∀ ws → Separately {n} (λ us → F (us ++ ws))
  separate-prefix {zero} _ ws = tt
  separate-prefix {suc n} (h , t) ws = (λ u us → h u (us ++ ws)) , λ u → separate-prefix {n} (t u) ws

  separate-suffix : {F : Vec V (n + k) → M} → Separately F → (us : Vec V n) → Separately {k} (λ ws → F (us ++ ws))
  separate-suffix s [] = s
  separate-suffix (_ , t) (u ∷ us) = separate-suffix (t u) us

  separate-op : {J : Set j} (ω : (J → M) → M) → (∀ {f g} → (∀ i → f i ≈ g i) → ω f ≈ ω g) →
    (∀ (w : J → X → M) u → ω (λ i → lift (w i) u) ≈ lift (λ a → ω (λ i → w i a)) u) →
    {F : J → Vec V n → M} → (∀ i → Separately (F i)) → Separately (λ us → ω (λ i → F i us))
  separate-op {n = zero} ω ω-cong exchange s = tt
  separate-op {n = suc n} ω ω-cong exchange s =
    (λ u us → trans (ω-cong (λ i → let (h , _) = s i in h u us)) (exchange _ u)) ,
    λ u → separate-op ω ω-cong exchange (λ i → let (_ , t) = s i in t u)

  -- The extension, one variable at a time.
  lifts : (Vec X n → M) → Vec V n → M
  lifts w [] = w []
  lifts w (u ∷ us) = lift (λ a → lifts (λ as → w (a ∷ as)) us) u

  module Generators (lift-η : ∀ g a → lift g (η a) ≈ g a) where

    determined-extension : IsExtension _≈_ η lift (λ φ → ∀ u → φ u ≈ lift (λ a → φ (η a)) u)
    determined-extension = record
      { isEquivalence = isEquivalence
      ; lift-hom      = λ g u → lift-cong (λ a → sym (lift-η g a)) u
      ; lift-η        = lift-η
      ; unique        = λ d e u → trans (d u) (lift-cong e u) }

    lifts-η : (w : Vec X n → M) → ∀ as → lifts w (map η as) ≈ w as
    lifts-η w [] = refl
    lifts-η w (a ∷ as) = trans (lift-η _ a) (lifts-η (λ bs → w (a ∷ bs)) as)

    module Exchange (exchange : ∀ (w : X → X → M) u u′ → lift (λ a → lift (w a) u′) u ≈ lift (λ b → lift (λ a → w a b) u) u′) where

      -- The step of an induction: F (u ∷ us) = lift (λ a → G a us) u.
      lift-separate : {G : X → Vec V n → M} → (∀ a → Separately (G a)) →
        Separately {suc n} (λ { (u ∷ us) → lift (λ a → G a us) u })
      lift-separate s = (λ u us → lift-cong (λ a → sym (lift-η _ a)) u) ,
        λ u → separate-op (λ g → lift g u) (λ e → lift-cong e u) (λ w → exchange w u) s

      lifts-separate : (w : Vec X n → M) → Separately (lifts w)
      lifts-separate {zero} w = tt
      lifts-separate {suc n} w = let (h , t) = lift-separate (λ a → lifts-separate (λ as → w (a ∷ as))) in h , t

      separate-extension : IsExtension _≈_ (map η) lifts (Separately {n})
      separate-extension = record
        { isEquivalence = isEquivalence
        ; lift-hom      = lifts-separate
        ; lift-η        = lifts-η
        ; unique        = λ {_} {g} s e → separate-agree s (lifts-separate g) (λ as → trans (e as) (sym (lifts-η g as))) }
