{-# OPTIONS --safe --without-K #-}

-- Applicative functors and monads, with the functor laws derived from each.
-- References: C. McBride, R. Paterson, Applicative programming with effects,
-- 2008, https://doi.org/10.1017/S0956796807006326; E. Moggi, Notions of
-- computation and monads, 1991, https://doi.org/10.1016/0890-5401(91)90052-4
module Shape.Monad where

open import Level using (Level; _⊔_; suc)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  a f r : Level

record IsApplicative {F : Set a → Set f} (_≈_ : ∀ {A} → F A → F A → Set r) (pure : ∀ {A} → A → F A)
    (_⊛_ : ∀ {A B : Set a} → F (A → B) → F A → F B) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A} → IsEquivalence (_≈_ {A})
    ⊛-cong : ∀ {A B} {u v : F (A → B)} {x y : F A} → u ≈ v → x ≈ y → (u ⊛ x) ≈ (v ⊛ y)
    ⊛-identity     : ∀ {A} (x : F A) → (pure (λ u → u) ⊛ x) ≈ x
    ⊛-homomorphism : ∀ {A B} (h : A → B) u → (pure h ⊛ pure u) ≈ pure (h u)
    ⊛-interchange  : ∀ {A B} (v : F (A → B)) u → (v ⊛ pure u) ≈ (pure (λ h → h u) ⊛ v)
    ⊛-composition  : ∀ {A B C} (v : F (B → C)) (w : F (A → B)) (x : F A) →
                     (((pure (λ g h u → g (h u)) ⊛ v) ⊛ w) ⊛ x) ≈ (v ⊛ (w ⊛ x))

module _ {F : Set a → Set f} {_≈_ : ∀ {A} → F A → F A → Set r} {pure : ∀ {A} → A → F A}
    {_⊛_ : ∀ {A B : Set a} → F (A → B) → F A → F B} (P : IsApplicative {F = F} _≈_ pure _⊛_) where
  open IsApplicative P
  private module E {A} = IsEquivalence (isEquivalence {A})

  -- map h x = pure h ⊛ x
  ⊛-map-∘ : ∀ {A B C} (g : B → C) (h : A → B) (x : F A) → (pure (λ u → g (h u)) ⊛ x) ≈ (pure g ⊛ (pure h ⊛ x))
  ⊛-map-∘ g h x = E.trans (⊛-cong (E.sym (E.trans (⊛-cong (⊛-homomorphism _ g) E.refl) (⊛-homomorphism _ h))) E.refl)
                          (⊛-composition (pure g) (pure h) x)

record IsMonad {F : Set a → Set f} (_≈_ : ∀ {A} → F A → F A → Set r) (pure : ∀ {A} → A → F A)
    (_>>=_ : ∀ {A B : Set a} → F A → (A → F B) → F B) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A} → IsEquivalence (_≈_ {A})
    >>=-cong      : ∀ {A B} {x y : F A} {g h : A → F B} → x ≈ y → (∀ u → g u ≈ h u) → (x >>= g) ≈ (y >>= h)
    >>=-identityˡ : ∀ {A B} (u : A) (g : A → F B) → (pure u >>= g) ≈ g u
    >>=-identityʳ : ∀ {A} (x : F A) → (x >>= pure) ≈ x
    >>=-assoc     : ∀ {A B C} (x : F A) (g : A → F B) (h : B → F C) → ((x >>= g) >>= h) ≈ (x >>= λ u → g u >>= h)

module _ {F : Set a → Set f} {_≈_ : ∀ {A} → F A → F A → Set r} {pure : ∀ {A} → A → F A}
    {_>>=_ : ∀ {A B : Set a} → F A → (A → F B) → F B} (M : IsMonad {F = F} _≈_ pure _>>=_) where
  open IsMonad M
  private module E {A} = IsEquivalence (isEquivalence {A})

  -- map h x = x >>= λ u → pure (h u)
  >>=-map-∘ : ∀ {A B C} (g : B → C) (h : A → B) (x : F A) →
    (x >>= λ u → pure (g (h u))) ≈ ((x >>= λ u → pure (h u)) >>= λ v → pure (g v))
  >>=-map-∘ g h x = E.sym (E.trans (>>=-assoc x _ _) (>>=-cong E.refl (λ u → >>=-identityˡ (h u) _)))

  >>=-after-map : ∀ {A B C} (g : B → F C) (h : A → B) (x : F A) → ((x >>= λ u → pure (h u)) >>= g) ≈ (x >>= λ u → g (h u))
  >>=-after-map g h x = E.trans (>>=-assoc x _ _) (>>=-cong E.refl (λ u → >>=-identityˡ (h u) g))
