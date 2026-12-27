{-# OPTIONS --safe --without-K #-}

-- Maps on separate parameters. F a b has a map for arrows of a and a map for
-- arrows of b, each with the functor laws. If the two maps commute, they give
-- one functor on pairs of arrows, and every such functor arises in this way.
--
-- A contravariant parameter takes its arrows reversed, so this covers
-- bifunctors and profunctors, and with joint-assoc functors of three arguments.
-- The converse, from a joint map to commuting single maps, for types and
-- functions, is in Shape.Functor (bimap-commute, dimap-commute, zimap-commute).
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- 1998, section II.3, Proposition 1.
module Shape.Joint where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)
open import Shape.Category using (IsCategory)

private variable
  o o′ o″ h k l f r : Level

record IsJoint {A : Set o} {B : Set o′} {H : A → A → Set h} {K : B → B → Set k} {F : A → B → Set f}
    (_≈_ : ∀ {a b} → F a b → F a b → Set r)
    (id₁ : ∀ {a} → H a a) (_⨾₁_ : ∀ {a a′ a″} → H a a′ → H a′ a″ → H a a″)
    (id₂ : ∀ {b} → K b b) (_⨾₂_ : ∀ {b b′ b″} → K b b′ → K b′ b″ → K b b″)
    (map₁ : ∀ {a a′ b} → H a a′ → F a b → F a′ b) (map₂ : ∀ {a b b′} → K b b′ → F a b → F a b′) :
    Set (o ⊔ o′ ⊔ h ⊔ k ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {a b} → IsEquivalence (_≈_ {a} {b})
    map₁-cong : ∀ {a a′ b} (p : H a a′) {x y : F a b} → x ≈ y → map₁ p x ≈ map₁ p y
    map₂-cong : ∀ {a b b′} (q : K b b′) {x y : F a b} → x ≈ y → map₂ q x ≈ map₂ q y
    map₁-id   : ∀ {a b} (x : F a b) → map₁ id₁ x ≈ x
    map₂-id   : ∀ {a b} (x : F a b) → map₂ id₂ x ≈ x
    map₁-⨾    : ∀ {a a′ a″ b} (p : H a a′) (p′ : H a′ a″) (x : F a b) → map₁ (p ⨾₁ p′) x ≈ map₁ p′ (map₁ p x)
    map₂-⨾    : ∀ {a b b′ b″} (q : K b b′) (q′ : K b′ b″) (x : F a b) → map₂ (q ⨾₂ q′) x ≈ map₂ q′ (map₂ q x)
    commute   : ∀ {a a′ b b′} (p : H a a′) (q : K b b′) (x : F a b) → map₁ p (map₂ q x) ≈ map₂ q (map₁ p x)

module _ {A : Set o} {B : Set o′} {H : A → A → Set h} {K : B → B → Set k} {F : A → B → Set f}
    {_≈_ : ∀ {a b} → F a b → F a b → Set r}
    {id₁ : ∀ {a} → H a a} {_⨾₁_ : ∀ {a a′ a″} → H a a′ → H a′ a″ → H a a″}
    {id₂ : ∀ {b} → K b b} {_⨾₂_ : ∀ {b b′ b″} → K b b′ → K b′ b″ → K b b″}
    {map₁ : ∀ {a a′ b} → H a a′ → F a b → F a′ b} {map₂ : ∀ {a b b′} → K b b′ → F a b → F a b′}
    (J : IsJoint {H = H} {K} {F} _≈_ id₁ _⨾₁_ id₂ _⨾₂_ map₁ map₂) where
  open IsJoint J
  private module E {a b} = IsEquivalence (isEquivalence {a} {b})

  joint : ∀ {a a′ b b′} → H a a′ → K b b′ → F a b → F a′ b′
  joint p q x = map₁ p (map₂ q x)

  joint-id : ∀ {a b} (x : F a b) → joint id₁ id₂ x ≈ x
  joint-id x = E.trans (map₁-id _) (map₂-id x)

  joint-⨾ : ∀ {a a′ a″ b b′ b″} (p : H a a′) (p′ : H a′ a″) (q : K b b′) (q′ : K b′ b″) (x : F a b) →
    joint (p ⨾₁ p′) (q ⨾₂ q′) x ≈ joint p′ q′ (joint p q x)
  joint-⨾ p p′ q q′ x = E.trans (map₁-⨾ p p′ _)
    (map₁-cong p′ (E.trans (map₁-cong p (map₂-⨾ q q′ x)) (commute p q′ (map₂ q x))))

  -- A joint functor that extends the two maps is joint.
  joint-unique : (G : ∀ {a a′ b b′} → H a a′ → K b b′ → F a b → F a′ b′) →
    (∀ {a a′ b b′} (p : H a a′) (q : K b b′) (x : F a b) → G p q x ≈ G p id₂ (G id₁ q x)) →
    (∀ {a a′ b} (p : H a a′) (x : F a b) → G p id₂ x ≈ map₁ p x) →
    (∀ {a b b′} (q : K b b′) (x : F a b) → G id₁ q x ≈ map₂ q x) →
    ∀ {a a′ b b′} (p : H a a′) (q : K b b′) (x : F a b) → G p q x ≈ joint p q x
  joint-unique G split on₁ on₂ p q x = E.trans (split p q x) (E.trans (on₁ p _) (map₁-cong p (on₂ q x)))

-- A third map that commutes with map₁ and with map₂ commutes with joint. So the
-- laws for three parameters are those of each map and one for each pair.
module _ {A : Set o} {B : Set o′} {C : Set o″} {H : A → A → Set h} {K : B → B → Set k} {L : C → C → Set l}
    {F : A → B → C → Set f} {_≈_ : ∀ {a b c} → F a b c → F a b c → Set r}
    {id₁ : ∀ {a} → H a a} {_⨾₁_ : ∀ {a a′ a″} → H a a′ → H a′ a″ → H a a″}
    {id₂ : ∀ {b} → K b b} {_⨾₂_ : ∀ {b b′ b″} → K b b′ → K b′ b″ → K b b″}
    {id₃ : ∀ {c} → L c c} {_⨾₃_ : ∀ {c c′ c″} → L c c′ → L c′ c″ → L c c″}
    {map₁ : ∀ {a a′ b c} → H a a′ → F a b c → F a′ b c} {map₂ : ∀ {a b b′ c} → K b b′ → F a b c → F a b′ c}
    {map₃ : ∀ {a b c c′} → L c c′ → F a b c → F a b c′}
    (J₁₂ : ∀ {c} → IsJoint {H = H} {K} {λ a b → F a b c} _≈_ id₁ _⨾₁_ id₂ _⨾₂_ map₁ map₂)
    (J₁₃ : ∀ {b} → IsJoint {H = H} {L} {λ a c → F a b c} _≈_ id₁ _⨾₁_ id₃ _⨾₃_ map₁ map₃)
    (J₂₃ : ∀ {a} → IsJoint {H = K} {L} {λ b c → F a b c} _≈_ id₂ _⨾₂_ id₃ _⨾₃_ map₂ map₃) where
  private
    module J₁₂ {c} = IsJoint (J₁₂ {c})
    module J₁₃ {b} = IsJoint (J₁₃ {b})
    module J₂₃ {a} = IsJoint (J₂₃ {a})
    module E {a b c} = IsEquivalence (J₁₂.isEquivalence {c} {a} {b})

  joint-assoc : IsJoint {H = λ x y → H (proj₁ x) (proj₁ y) × K (proj₂ x) (proj₂ y)} {L} {λ x c → F (proj₁ x) (proj₂ x) c}
    _≈_ (id₁ , id₂) (λ p q → (proj₁ p ⨾₁ proj₁ q) , (proj₂ p ⨾₂ proj₂ q)) id₃ _⨾₃_
    (λ p → joint J₁₂ (proj₁ p) (proj₂ p)) map₃
  joint-assoc = record
    { isEquivalence = J₁₂.isEquivalence
    ; map₁-cong     = λ p e → J₁₂.map₁-cong (proj₁ p) (J₁₂.map₂-cong (proj₂ p) e)
    ; map₂-cong     = J₁₃.map₂-cong
    ; map₁-id       = joint-id J₁₂
    ; map₂-id       = J₁₃.map₂-id
    ; map₁-⨾        = λ p q → joint-⨾ J₁₂ (proj₁ p) (proj₁ q) (proj₂ p) (proj₂ q)
    ; map₂-⨾        = J₁₃.map₂-⨾
    ; commute       = λ p q x → E.trans (J₁₂.map₁-cong (proj₁ p) (J₂₃.commute (proj₂ p) q x)) (J₁₃.commute (proj₁ p) q _)
    }

-- Arrows of a category: composition on the left and on the right. Commutation
-- is associativity. For matrices these are A · M and M · B.
hom-joint : {Obj : Set o} {Hom : Obj → Obj → Set h} {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r}
  {id : ∀ {a} → Hom a a} {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c} →
  IsCategory {Hom = Hom} _≈_ id _⨾_ →
  IsJoint {H = λ a a′ → Hom a′ a} {Hom} {Hom} _≈_ id (λ p q → q ⨾ p) id _⨾_ (λ p x → p ⨾ x) (λ q x → x ⨾ q)
hom-joint C = record
  { isEquivalence = isEquivalence
  ; map₁-cong     = λ p → ⨾-cong E.refl
  ; map₂-cong     = λ q e → ⨾-cong e E.refl
  ; map₁-id       = ⨾-identityˡ
  ; map₂-id       = ⨾-identityʳ
  ; map₁-⨾        = λ p q x → ⨾-assoc q p x
  ; map₂-⨾        = λ p q x → E.sym (⨾-assoc x p q)
  ; commute       = λ p q x → E.sym (⨾-assoc p x q)
  }
  where
  open IsCategory C
  module E {a b} = IsEquivalence (isEquivalence {a} {b})
