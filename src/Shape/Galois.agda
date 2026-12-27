{-# OPTIONS --safe --without-K #-}

-- A Galois connection: lower u ⊑ v if and only if u ≤ upper v. Examples:
-- span and underlying set, ceiling and inclusion, image and preimage.
-- Reference: B. Davey, H. Priestley, Introduction to Lattices and Order,
-- 2nd edition, 2002, chapter 7.
module Shape.Galois where

open import Data.Product.Base using (_×_; _,_)
open import Level using (Level; _⊔_)

private variable
  p q r s : Level

-- s is a least upper bound of x and y.
record IsJoin {P : Set p} (_≤_ : P → P → Set r) (x y s : P) : Set (p ⊔ r) where
  field
    left  : x ≤ s
    right : y ≤ s
    least : ∀ {z} → x ≤ z → y ≤ z → s ≤ z

record IsGalois {P : Set p} {Q : Set q} (_≤_ : P → P → Set r) (_⊑_ : Q → Q → Set s)
    (lower : P → Q) (upper : Q → P) : Set (p ⊔ q ⊔ r ⊔ s) where
  field
    ≤-refl  : ∀ {u} → u ≤ u
    ≤-trans : ∀ {u v w} → u ≤ v → v ≤ w → u ≤ w
    ⊑-refl  : ∀ {u} → u ⊑ u
    ⊑-trans : ∀ {u v w} → u ⊑ v → v ⊑ w → u ⊑ w
    transpose  : ∀ {u v} → lower u ⊑ v → u ≤ upper v
    transpose⁻ : ∀ {u v} → u ≤ upper v → lower u ⊑ v

module _ {P : Set p} {Q : Set q} {_≤_ : P → P → Set r} {_⊑_ : Q → Q → Set s}
    {lower : P → Q} {upper : Q → P} (G : IsGalois _≤_ _⊑_ lower upper) where
  open IsGalois G

  unit : ∀ u → u ≤ upper (lower u)
  unit _ = transpose ⊑-refl

  counit : ∀ v → lower (upper v) ⊑ v
  counit _ = transpose⁻ ≤-refl

  lower-mono : ∀ {u v} → u ≤ v → lower u ⊑ lower v
  lower-mono p = transpose⁻ (≤-trans p (unit _))

  upper-mono : ∀ {u v} → u ⊑ v → upper u ≤ upper v
  upper-mono p = transpose (⊑-trans (counit _) p)

  -- The closure operator upper ∘ lower.
  closure-mono : ∀ {u v} → u ≤ v → upper (lower u) ≤ upper (lower v)
  closure-mono p = upper-mono (lower-mono p)

  closure-idem : ∀ u → upper (lower (upper (lower u))) ≤ upper (lower u)
  closure-idem u = upper-mono (counit (lower u))

  closure-least : ∀ {u v} → u ≤ upper (lower v) → upper (lower u) ≤ upper (lower v)
  closure-least p = upper-mono (transpose⁻ p)

  -- lower preserves joins.
  lower-∨ : ∀ {u v w} → IsJoin _≤_ u v w → IsJoin _⊑_ (lower u) (lower v) (lower w)
  lower-∨ J = record
    { left = lower-mono (IsJoin.left J) ; right = lower-mono (IsJoin.right J)
    ; least = λ p q → transpose⁻ (IsJoin.least J (transpose p) (transpose q)) }

  -- If s is a join of u and v, and t a join of the closure of u and v, then s
  -- and t have the same closure: u may be closed before v is added.
  closure-∨ : ∀ {u v s t} → IsJoin _≤_ u v s → IsJoin _≤_ (upper (lower u)) v t →
    upper (lower s) ≤ upper (lower t) × upper (lower t) ≤ upper (lower s)
  closure-∨ {u} {v} {s} J K =
    closure-mono (J.least (≤-trans (unit u) K.left) K.right) ,
    closure-least (K.least (closure-mono J.left) (≤-trans J.right (unit s)))
    where
    module J = IsJoin J
    module K = IsJoin K
