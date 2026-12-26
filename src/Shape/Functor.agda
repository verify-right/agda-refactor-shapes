{-# OPTIONS --safe --without-K #-}

-- Functors of each variance. In every case the laws say that a map from
-- transformations to functions preserves identity and composition.
--
--   Functor         F B  from  A → B
--   Contravariant   F A  from  A → B
--   Bifunctor       both arguments covariant
--   Profunctor      first contravariant, second covariant
--   Zifunctor       first contravariant, second and third covariant
--
-- Equations between functions are pointwise.
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- 1998, sections II.2 and II.3.
module Shape.Functor where

open import Level using (Level; _⊔_; suc)
open import Relation.Binary.Structures using (IsEquivalence)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

private variable
  a b f r : Level

record IsFunctor {F : Set a → Set f} (_≈_ : ∀ {A} → F A → F A → Set r)
    (map : ∀ {A B} → (A → B) → F A → F B) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A} → IsEquivalence (_≈_ {A})
    map-id   : ∀ {A} (x : F A) → map (λ u → u) x ≈ x
    map-ext  : ∀ {A B} {g h : A → B} → (∀ u → g u ≡ h u) → ∀ x → map g x ≈ map h x
    map-∘    : ∀ {A B C} (g : B → C) (h : A → B) (x : F A) → map (λ u → g (h u)) x ≈ map g (map h x)

module _ {F : Set a → Set f} {_≈_ : ∀ {A} → F A → F A → Set r} {map : ∀ {A B} → (A → B) → F A → F B}
    (M : IsFunctor {F = F} _≈_ map) where
  open IsFunctor M
  private module E {A} = IsEquivalence (isEquivalence {A})

  map-id-local : ∀ {A} {h : A → A} → (∀ u → h u ≡ u) → ∀ x → map h x ≈ x
  map-id-local p x = E.trans (map-ext p x) (map-id x)

  -- Commuting squares are preserved.
  map-square : ∀ {A B C D} {h : A → B} {g : B → D} {h′ : A → C} {g′ : C → D} → (∀ u → g (h u) ≡ g′ (h′ u)) →
    ∀ x → map g (map h x) ≈ map g′ (map h′ x)
  map-square p x = E.trans (E.sym (map-∘ _ _ x)) (E.trans (map-ext p x) (map-∘ _ _ x))

  -- Inverses are preserved.
  map-inverse : ∀ {A B} {h : A → B} {g : B → A} → (∀ u → g (h u) ≡ u) → ∀ x → map g (map h x) ≈ x
  map-inverse p x = E.trans (E.sym (map-∘ _ _ x)) (map-id-local p x)

record IsContravariant {F : Set a → Set f} (_≈_ : ∀ {A} → F A → F A → Set r)
    (contramap : ∀ {A B} → (A → B) → F B → F A) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A} → IsEquivalence (_≈_ {A})
    contramap-id  : ∀ {A} (x : F A) → contramap (λ u → u) x ≈ x
    contramap-ext : ∀ {A B} {g h : A → B} → (∀ u → g u ≡ h u) → ∀ x → contramap g x ≈ contramap h x
    contramap-∘   : ∀ {A B C} (g : B → C) (h : A → B) (x : F C) → contramap (λ u → g (h u)) x ≈ contramap h (contramap g x)

module _ {F : Set a → Set f} {_≈_ : ∀ {A} → F A → F A → Set r} {contramap : ∀ {A B} → (A → B) → F B → F A}
    (M : IsContravariant {F = F} _≈_ contramap) where
  open IsContravariant M
  private module E {A} = IsEquivalence (isEquivalence {A})

  contramap-square : ∀ {A B C D} {h : A → B} {g : B → D} {h′ : A → C} {g′ : C → D} → (∀ u → g (h u) ≡ g′ (h′ u)) →
    ∀ x → contramap h (contramap g x) ≈ contramap h′ (contramap g′ x)
  contramap-square p x = E.trans (E.sym (contramap-∘ _ _ x)) (E.trans (contramap-ext p x) (contramap-∘ _ _ x))

  contramap-inverse : ∀ {A B} {h : A → B} {g : B → A} → (∀ u → g (h u) ≡ u) → ∀ x → contramap h (contramap g x) ≈ x
  contramap-inverse p x = E.trans (E.sym (contramap-∘ _ _ x)) (E.trans (contramap-ext p x) (contramap-id x))

record IsBifunctor {F : Set a → Set b → Set f} (_≈_ : ∀ {A B} → F A B → F A B → Set r)
    (bimap : ∀ {A B C D} → (A → C) → (B → D) → F A B → F C D) : Set (suc a ⊔ suc b ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A B} → IsEquivalence (_≈_ {A} {B})
    bimap-id : ∀ {A B} (x : F A B) → bimap (λ u → u) (λ v → v) x ≈ x
    bimap-∘  : ∀ {A B C D A′ B′} (g : C → A′) (k : D → B′) (h : A → C) (l : B → D) (x : F A B) →
               bimap (λ u → g (h u)) (λ v → k (l v)) x ≈ bimap g k (bimap h l x)

module _ {F : Set a → Set b → Set f} {_≈_ : ∀ {A B} → F A B → F A B → Set r}
    {bimap : ∀ {A B C D} → (A → C) → (B → D) → F A B → F C D} (M : IsBifunctor {F = F} _≈_ bimap) where
  open IsBifunctor M
  private module E {A B} = IsEquivalence (isEquivalence {A} {B})

  bimap-first-second : ∀ {A B C D} (h : A → C) (l : B → D) (x : F A B) →
    bimap h (λ v → v) (bimap (λ u → u) l x) ≈ bimap h l x
  bimap-first-second h l x = E.sym (bimap-∘ _ _ _ _ x)

  bimap-commute : ∀ {A B C D} (h : A → C) (l : B → D) (x : F A B) →
    bimap h (λ v → v) (bimap (λ u → u) l x) ≈ bimap (λ u → u) l (bimap h (λ v → v) x)
  bimap-commute h l x = E.trans (E.sym (bimap-∘ _ _ _ _ x)) (bimap-∘ _ _ _ _ x)

record IsProfunctor {P : Set a → Set b → Set f} (_≈_ : ∀ {A B} → P A B → P A B → Set r)
    (dimap : ∀ {A B C D} → (C → A) → (B → D) → P A B → P C D) : Set (suc a ⊔ suc b ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A B} → IsEquivalence (_≈_ {A} {B})
    dimap-id : ∀ {A B} (p : P A B) → dimap (λ u → u) (λ v → v) p ≈ p
    dimap-∘  : ∀ {A B C D A′ B′} (h : C → A) (g : A′ → C) (k : D → B′) (l : B → D) (p : P A B) →
               dimap (λ u → h (g u)) (λ v → k (l v)) p ≈ dimap g k (dimap h l p)

module _ {P : Set a → Set b → Set f} {_≈_ : ∀ {A B} → P A B → P A B → Set r}
    {dimap : ∀ {A B C D} → (C → A) → (B → D) → P A B → P C D} (M : IsProfunctor {P = P} _≈_ dimap) where
  open IsProfunctor M
  private module E {A B} = IsEquivalence (isEquivalence {A} {B})

  dimap-lmap-rmap : ∀ {A B C D} (h : C → A) (l : B → D) (p : P A B) →
    dimap h (λ v → v) (dimap (λ u → u) l p) ≈ dimap h l p
  dimap-lmap-rmap h l p = E.sym (dimap-∘ _ _ _ _ p)

  dimap-commute : ∀ {A B C D} (h : C → A) (l : B → D) (p : P A B) →
    dimap h (λ v → v) (dimap (λ u → u) l p) ≈ dimap (λ u → u) l (dimap h (λ v → v) p)
  dimap-commute h l p = E.trans (E.sym (dimap-∘ _ _ _ _ p)) (dimap-∘ _ _ _ _ p)

record IsZifunctor {Z : Set a → Set a → Set a → Set f} (_≈_ : ∀ {A B C} → Z A B C → Z A B C → Set r)
    (zimap : ∀ {A B C A′ B′ C′} → (A′ → A) → (B → B′) → (C → C′) → Z A B C → Z A′ B′ C′) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {A B C} → IsEquivalence (_≈_ {A} {B} {C})
    zimap-id : ∀ {A B C} (z : Z A B C) → zimap (λ u → u) (λ v → v) (λ w → w) z ≈ z
    zimap-∘  : ∀ {A B C A′ B′ C′ A″ B″ C″} (h : A′ → A) (h′ : A″ → A′) (k′ : B′ → B″) (k : B → B′) (l′ : C′ → C″) (l : C → C′)
               (z : Z A B C) → zimap (λ u → h (h′ u)) (λ v → k′ (k v)) (λ w → l′ (l w)) z ≈ zimap h′ k′ l′ (zimap h k l z)

-- Fixing one argument of a zifunctor gives two profunctors and a bifunctor.
module _ {Z : Set a → Set a → Set a → Set f} {_≈_ : ∀ {A B C} → Z A B C → Z A B C → Set r}
    {zimap : ∀ {A B C A′ B′ C′} → (A′ → A) → (B → B′) → (C → C′) → Z A B C → Z A′ B′ C′}
    (M : IsZifunctor {Z = Z} _≈_ zimap) where
  open IsZifunctor M

  zimap-profunctor₁ : ∀ {C} → IsProfunctor {P = λ A B → Z A B C} _≈_ (λ h k → zimap h k (λ w → w))
  zimap-profunctor₁ = record { isEquivalence = isEquivalence ; dimap-id = zimap-id ; dimap-∘ = λ h g k l → zimap-∘ h g k l _ _ }

  zimap-profunctor₂ : ∀ {B} → IsProfunctor {P = λ A C → Z A B C} _≈_ (λ h l → zimap h (λ v → v) l)
  zimap-profunctor₂ = record { isEquivalence = isEquivalence ; dimap-id = zimap-id ; dimap-∘ = λ h g k l → zimap-∘ h g _ _ k l }

  zimap-bifunctor : ∀ {A} → IsBifunctor {F = λ B C → Z A B C} _≈_ (λ k l → zimap (λ u → u) k l)
  zimap-bifunctor = record { isEquivalence = isEquivalence ; bimap-id = zimap-id ; bimap-∘ = λ g k h l → zimap-∘ _ _ g h k l }

  zimap-commute₁₂ : ∀ {A B C A′ B′} (h : A′ → A) (k : B → B′) (z : Z A B C) →
    zimap h (λ v → v) (λ w → w) (zimap (λ u → u) k (λ w → w) z) ≈ zimap (λ u → u) k (λ w → w) (zimap h (λ v → v) (λ w → w) z)
  zimap-commute₁₂ = dimap-commute zimap-profunctor₁

  zimap-commute₁₃ : ∀ {A B C A′ C′} (h : A′ → A) (l : C → C′) (z : Z A B C) →
    zimap h (λ v → v) (λ w → w) (zimap (λ u → u) (λ v → v) l z) ≈ zimap (λ u → u) (λ v → v) l (zimap h (λ v → v) (λ w → w) z)
  zimap-commute₁₃ = dimap-commute zimap-profunctor₂

  zimap-commute₂₃ : ∀ {A B C B′ C′} (k : B → B′) (l : C → C′) (z : Z A B C) →
    zimap (λ u → u) k (λ w → w) (zimap (λ u → u) (λ v → v) l z) ≈ zimap (λ u → u) (λ v → v) l (zimap (λ u → u) k (λ w → w) z)
  zimap-commute₂₃ = bimap-commute zimap-bifunctor
