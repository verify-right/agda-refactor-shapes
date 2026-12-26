{-# OPTIONS --safe --without-K #-}

-- Dependent elimination. The introduction rules say how to build an element
-- of T; the elimination rule says that a property of all built elements holds
-- for all elements; the computation rule says that elimination undoes
-- introduction. Uniqueness (η) then follows: a function on T is determined by
-- its values on the built elements.
-- T need not be a data type with these constructors: `Fin (m * n)` is
-- eliminated through pairs of indices.
-- References: M. Escardó, Introduction to Univalent Foundations of Mathematics
-- with Agda, https://arxiv.org/abs/1911.00580; S. Awodey, N. Gambino,
-- K. Sojakova, Inductive types in homotopy type theory,
-- https://arxiv.org/abs/1201.3898 (induction is recursion with uniqueness).
module Shape.Elimination where

open import Level using (Level; _⊔_; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)

private variable
  a b c s t : Level

-- Introduction without recursive arguments: `intro` covers T.
record IsCover {C : Set c} {T : Set t} (intro : C → T) ℓ : Set (c ⊔ t ⊔ suc ℓ) where
  field
    elim       : (P : T → Set ℓ) → (∀ u → P (intro u)) → ∀ x → P x
    elim-intro : (P : T → Set ℓ) (h : ∀ u → P (intro u)) → ∀ u → elim P h (intro u) ≡ h u

-- Introduction with one recursive argument, as for ℕ and lists.
record IsInductive {B : Set b} {A : Set a} {T : Set t} (base : B → T) (step : A → T → T) ℓ :
    Set (a ⊔ b ⊔ t ⊔ suc ℓ) where
  field
    ind      : (P : T → Set ℓ) → (∀ u → P (base u)) → (∀ v x → P x → P (step v x)) → ∀ x → P x
    ind-base : (P : T → Set ℓ) (h : ∀ u → P (base u)) (k : ∀ v x → P x → P (step v x)) → ∀ u → ind P h k (base u) ≡ h u
    ind-step : (P : T → Set ℓ) (h : ∀ u → P (base u)) (k : ∀ v x → P x → P (step v x)) →
      ∀ v x → ind P h k (step v x) ≡ k v x (ind P h k x)

module _ {C : Set c} {T : Set t} {intro : C → T} {ℓ} (E : IsCover intro ℓ) where
  open IsCover E

  -- Uniqueness: functions that agree on the built elements agree.
  cover-ext : {P : T → Set ℓ} (f g : ∀ x → P x) → (∀ u → f (intro u) ≡ g (intro u)) → ∀ x → f x ≡ g x
  cover-ext f g = elim (λ x → f x ≡ g x)

  cover-unique : {P : T → Set ℓ} (h : ∀ u → P (intro u)) (f : ∀ x → P x) → (∀ u → f (intro u) ≡ h u) → ∀ x → f x ≡ elim P h x
  cover-unique {P} h f e = cover-ext f (elim P h) (λ u → trans (e u) (sym (elim-intro P h u)))

  -- Local completeness: eliminating and introducing again changes nothing.
  cover-η : {P : T → Set ℓ} (f : ∀ x → P x) → ∀ x → elim P (f ∘ intro) x ≡ f x
  cover-η f x = sym (cover-unique (f ∘ intro) f (λ _ → refl) x)

  -- Fusion: a function after an elimination is an elimination.
  cover-fusion : {P Q : T → Set ℓ} (φ : ∀ {x} → P x → Q x) (h : ∀ u → P (intro u)) →
    ∀ x → φ (elim P h x) ≡ elim Q (φ ∘ h) x
  cover-fusion {P} φ h = cover-unique (φ ∘ h) (φ ∘ elim P h) (λ u → cong φ (elim-intro P h u))

module _ {B : Set b} {A : Set a} {T : Set t} {base : B → T} {step : A → T → T} {ℓ} (E : IsInductive base step ℓ) where
  open IsInductive E

  ind-unique : {P : T → Set ℓ} (h : ∀ u → P (base u)) (k : ∀ v x → P x → P (step v x)) (f : ∀ x → P x) →
    (∀ u → f (base u) ≡ h u) → (∀ v x → f (step v x) ≡ k v x (f x)) → ∀ x → f x ≡ ind P h k x
  ind-unique {P} h k f p q = ind (λ x → f x ≡ ind P h k x) (λ u → trans (p u) (sym (ind-base P h k u)))
    (λ v x e → trans (q v x) (trans (cong (k v x) e) (sym (ind-step P h k v x))))

  ind-fusion : {P Q : T → Set ℓ} (φ : ∀ {x} → P x → Q x) (h : ∀ u → P (base u)) (k : ∀ v x → P x → P (step v x))
    (k′ : ∀ v x → Q x → Q (step v x)) → (∀ v x p → φ (k v x p) ≡ k′ v x (φ p)) →
    ∀ x → φ (ind P h k x) ≡ ind Q (φ ∘ h) k′ x
  ind-fusion {P} φ h k k′ e = ind-unique (φ ∘ h) k′ (φ ∘ ind P h k) (λ u → cong φ (ind-base P h k u))
    (λ v x → trans (cong φ (ind-step P h k v x)) (e v x _))

-- Covers compose: eliminate in two stages.
cover-∘ : {A : Set a} {C : Set c} {T : Set t} {f : A → C} {g : C → T} {ℓ : Level} →
  IsCover g ℓ → IsCover f ℓ → IsCover (g ∘ f) ℓ
cover-∘ {f = f} {g} G F = record
  { elim       = λ P h → G.elim P (F.elim (P ∘ g) h)
  ; elim-intro = λ P h u → trans (G.elim-intro P _ (f u)) (F.elim-intro (P ∘ g) h u) }
  where module G = IsCover G; module F = IsCover F

-- The types of Martin-Löf type theory. Every computation rule is definitional.
empty-cover : ∀ {ℓ} → IsCover {C = ⊥} {T = ⊥} (λ u → u) ℓ
empty-cover = record { elim = λ P h x → h x ; elim-intro = λ P h u → refl }

unit-cover : ∀ {ℓ} → IsCover {C = ⊤} (λ _ → tt) ℓ
unit-cover = record { elim = λ P h _ → h tt ; elim-intro = λ P h u → refl }

bool-cover : ∀ {ℓ} → IsCover {C = ⊤ ⊎ ⊤} [ (λ _ → true) , (λ _ → false) ] ℓ
bool-cover = record { elim = λ { P h true → h (inj₁ tt) ; P h false → h (inj₂ tt) }
                    ; elim-intro = λ { P h (inj₁ _) → refl ; P h (inj₂ _) → refl } }

pair-cover : ∀ {ℓ} {A : Set a} {B : A → Set b} → IsCover {C = Σ A B} {T = Σ A B} (λ (x , y) → x , y) ℓ
pair-cover = record { elim = λ P h x → h x ; elim-intro = λ P h u → refl }

ℕ-inductive : ∀ {ℓ} → IsInductive {B = ⊤} {A = ⊤} (λ _ → zero) (λ _ → ℕ.suc) ℓ
ℕ-inductive {ℓ} = record { ind = ind ; ind-base = λ P h k u → refl ; ind-step = λ P h k v x → refl }
  where
  ind : (P : ℕ → Set ℓ) → (⊤ → P zero) → (⊤ → ∀ n → P n → P (ℕ.suc n)) → ∀ n → P n
  ind P h k zero      = h tt
  ind P h k (ℕ.suc n) = k tt n (ind P h k n)

list-inductive : ∀ {ℓ} {A : Set a} → IsInductive {B = ⊤} {A = A} (λ _ → []) _∷_ ℓ
list-inductive {ℓ = ℓ} {A} = record { ind = ind ; ind-base = λ P h k u → refl ; ind-step = λ P h k v x → refl }
  where
  ind : (P : List A → Set ℓ) → (⊤ → P []) → (∀ v x → P x → P (v ∷ x)) → ∀ x → P x
  ind P h k []       = h tt
  ind P h k (v ∷ x)  = k v x (ind P h k x)

-- A section gives elimination, as remQuot does for combine. The computation
-- rule does not follow from it.
section-elim : {C : Set c} {T : Set t} {intro : C → T} (back : T → C) → (∀ x → intro (back x) ≡ x) →
  ∀ {ℓ} (P : T → Set ℓ) → (∀ u → P (intro u)) → ∀ x → P x
section-elim back e P h x with back x | e x
... | u | refl = h u
