# Commutative subsemirings

```agda
module commutative-algebra.commutative-subsemirings where
```

<details><summary>Imports</summary>

```agda
open import commutative-algebra.commutative-semirings
open import commutative-algebra.subsets-commutative-semirings

open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fundamental-theorem-of-identity-types
open import foundation.identity-types
open import foundation.propositions
open import foundation.subtype-identity-principle
open import foundation.subtypes
open import foundation.torsorial-type-families
open import foundation.universe-levels

open import group-theory.submonoids

open import ring-theory.subsemirings
```

</details>

## Idea

An {{#concept "subsemiring" Disambiguation="commutative semiring" Agda=Commutative-Subsemiring}}
of a [commutative semiring](commutative-algebra.semirings.md) `R`, or {{#concept "commutative subsemiring" Agda=Commutative-Subsemiring}} for short, is an additive [submonoid](group-theory.submonoids.md) which contains `1` and is closed under multiplication.

## Definitions

### Commutative Subsemirings

```agda
is-subsemiring-subset-Commutative-Semiring :
  {l1 l2 : Level} (A : Commutative-Semiring l1) →
  subset-Commutative-Semiring l2 A → UU (l1 ⊔ l2)
is-subsemiring-subset-Commutative-Semiring A =
  is-subsemiring-subset-Semiring (semiring-Commutative-Semiring A)

is-prop-is-subsemiring-subset-Commutative-Semiring :
  {l1 l2 : Level}
  (A : Commutative-Semiring l1) (P : subset-Commutative-Semiring l2 A) →
  is-prop (is-subsemiring-subset-Commutative-Semiring A P)
is-prop-is-subsemiring-subset-Commutative-Semiring A =
  is-prop-is-subsemiring-subset-Semiring (semiring-Commutative-Semiring A)

Commutative-Subsemiring :
  (l : Level) {l1 : Level} (A : Commutative-Semiring l1) → UU (lsuc l ⊔ l1)
Commutative-Subsemiring l A =
  Subsemiring l (semiring-Commutative-Semiring A)

module _
  {l1 l2 : Level}
  (A : Commutative-Semiring l1) (I : Commutative-Subsemiring l2 A)
  where

  subset-Commutative-Subsemiring :
    subset-Commutative-Semiring l2 A
  subset-Commutative-Subsemiring =
    subset-Subsemiring (semiring-Commutative-Semiring A) I

  is-subsemiring-Commutative-Subsemiring :
    is-subsemiring-subset-Commutative-Semiring A subset-Commutative-Subsemiring
  is-subsemiring-Commutative-Subsemiring =
    is-subsemiring-Subsemiring (semiring-Commutative-Semiring A) I

  is-in-Commutative-Subsemiring :
    type-Commutative-Semiring A → UU l2
  is-in-Commutative-Subsemiring =
    is-in-Subsemiring (semiring-Commutative-Semiring A) I

  is-prop-is-in-Commutative-Subsemiring :
    (x : type-Commutative-Semiring A) →
    is-prop (is-in-Commutative-Subsemiring x)
  is-prop-is-in-Commutative-Subsemiring =
    is-prop-is-in-Subsemiring (semiring-Commutative-Semiring A) I

  type-Commutative-Subsemiring :
    UU (l1 ⊔ l2)
  type-Commutative-Subsemiring =
    type-Subsemiring (semiring-Commutative-Semiring A) I

  inclusion-Commutative-Subsemiring :
    type-Commutative-Subsemiring → type-Commutative-Semiring A
  inclusion-Commutative-Subsemiring =
    inclusion-Subsemiring (semiring-Commutative-Semiring A) I

  ap-inclusion-Commutative-Subsemiring :
    (x y : type-Commutative-Subsemiring) → x ＝ y →
    inclusion-Commutative-Subsemiring x ＝ inclusion-Commutative-Subsemiring y
  ap-inclusion-Commutative-Subsemiring =
    ap-inclusion-Subsemiring (semiring-Commutative-Semiring A) I

  is-in-subset-inclusion-Commutative-Subsemiring :
    (x : type-Commutative-Subsemiring) →
    is-in-Commutative-Subsemiring (inclusion-Commutative-Subsemiring x)
  is-in-subset-inclusion-Commutative-Subsemiring =
    is-in-subset-inclusion-Subsemiring (semiring-Commutative-Semiring A) I

  is-closed-under-eq-Commutative-Subsemiring :
    {x y : type-Commutative-Semiring A} → is-in-Commutative-Subsemiring x →
    (x ＝ y) → is-in-Commutative-Subsemiring y
  is-closed-under-eq-Commutative-Subsemiring =
    is-closed-under-eq-Subsemiring (semiring-Commutative-Semiring A) I

  is-closed-under-eq-Commutative-Subsemiring' :
    {x y : type-Commutative-Semiring A} → is-in-Commutative-Subsemiring y →
    (x ＝ y) → is-in-Commutative-Subsemiring x
  is-closed-under-eq-Commutative-Subsemiring' =
    is-closed-under-eq-Subsemiring' (semiring-Commutative-Semiring A) I

  is-additive-submonoid-Commutative-Subsemiring :
    is-additive-submonoid-subset-Commutative-Semiring A subset-Commutative-Subsemiring
  is-additive-submonoid-Commutative-Subsemiring =
    pr1 is-subsemiring-Commutative-Subsemiring

  contains-zero-Commutative-Subsemiring :
    is-in-Commutative-Subsemiring (zero-Commutative-Semiring A)
  contains-zero-Commutative-Subsemiring =
    pr1 is-additive-submonoid-Commutative-Subsemiring

  zero-Commutative-Subsemiring : type-Commutative-Subsemiring
  pr1 zero-Commutative-Subsemiring = zero-Commutative-Semiring A
  pr2 zero-Commutative-Subsemiring = contains-zero-Commutative-Subsemiring

  is-closed-under-addition-Commutative-Subsemiring :
    is-closed-under-addition-subset-Commutative-Semiring A subset-Commutative-Subsemiring
  is-closed-under-addition-Commutative-Subsemiring =
    pr2 is-additive-submonoid-Commutative-Subsemiring

  add-Commutative-Subsemiring : (x y : type-Commutative-Subsemiring) → type-Commutative-Subsemiring
  pr1 (add-Commutative-Subsemiring x y) =
    add-Commutative-Semiring A (inclusion-Commutative-Subsemiring x) (inclusion-Commutative-Subsemiring y)
  pr2 (add-Commutative-Subsemiring x y) =
    is-closed-under-addition-Commutative-Subsemiring (pr2 x) (pr2 y)

  contains-one-Commutative-Subsemiring :
    is-in-Commutative-Subsemiring (one-Commutative-Semiring A)
  contains-one-Commutative-Subsemiring =
    pr1 (pr2 is-subsemiring-Commutative-Subsemiring)

  one-Commutative-Subsemiring : type-Commutative-Subsemiring
  pr1 one-Commutative-Subsemiring = one-Commutative-Semiring A
  pr2 one-Commutative-Subsemiring = contains-one-Commutative-Subsemiring

  is-closed-under-multiplication-Commutative-Subsemiring :
    is-closed-under-multiplication-subset-Commutative-Semiring A subset-Commutative-Subsemiring
  is-closed-under-multiplication-Commutative-Subsemiring =
    pr2 (pr2 is-subsemiring-Commutative-Subsemiring)

  mul-Commutative-Subsemiring : (x y : type-Commutative-Subsemiring) → type-Commutative-Subsemiring
  pr1 (mul-Commutative-Subsemiring x y) =
    mul-Commutative-Semiring A (inclusion-Commutative-Subsemiring x) (inclusion-Commutative-Subsemiring y)
  pr2 (mul-Commutative-Subsemiring x y) =
    is-closed-under-multiplication-Commutative-Subsemiring (pr2 x) (pr2 y)

  additive-submonoid-Commutative-Subsemiring : Submonoid l2 (additive-monoid-Commutative-Semiring A)
  pr1 additive-submonoid-Commutative-Subsemiring =
    subset-Commutative-Subsemiring
  pr1 (pr2 additive-submonoid-Commutative-Subsemiring) =
    contains-zero-Commutative-Subsemiring
  pr2 (pr2 additive-submonoid-Commutative-Subsemiring) =
    is-closed-under-addition-Commutative-Subsemiring
```

## Properties

### Characterizing equality of subsemirings

```agda
module _
  {l1 l2 l3 : Level} (A : Commutative-Semiring l1) (I : Commutative-Subsemiring l2 A)
  where

  has-same-elements-Commutative-Subsemiring :
    (J : Commutative-Subsemiring l3 A) → UU (l1 ⊔ l2 ⊔ l3)
  has-same-elements-Commutative-Subsemiring J =
    has-same-elements-subtype
      ( subset-Commutative-Subsemiring A I)
      ( subset-Commutative-Subsemiring A J)

module _
  {l1 l2 : Level} (A : Commutative-Semiring l1) (I : Commutative-Subsemiring l2 A)
  where

  refl-has-same-elements-Commutative-Subsemiring :
    has-same-elements-Commutative-Subsemiring A I I
  refl-has-same-elements-Commutative-Subsemiring =
    refl-has-same-elements-subtype (subset-Commutative-Subsemiring A I)

  is-torsorial-has-same-elements-Commutative-Subsemiring :
    is-torsorial (has-same-elements-Commutative-Subsemiring A I)
  is-torsorial-has-same-elements-Commutative-Subsemiring =
    is-torsorial-Eq-subtype
      ( is-torsorial-has-same-elements-subtype (subset-Commutative-Subsemiring A I))
      ( is-prop-is-subsemiring-subset-Commutative-Semiring A)
      ( subset-Commutative-Subsemiring A I)
      ( refl-has-same-elements-Commutative-Subsemiring)
      ( is-subsemiring-Commutative-Subsemiring A I)

  has-same-elements-eq-Commutative-Subsemiring :
    (J : Commutative-Subsemiring l2 A) →
    (I ＝ J) → has-same-elements-Commutative-Subsemiring A I J
  has-same-elements-eq-Commutative-Subsemiring .I refl =
    refl-has-same-elements-Commutative-Subsemiring

  is-equiv-has-same-elements-eq-Commutative-Subsemiring :
    (J : Commutative-Subsemiring l2 A) → is-equiv (has-same-elements-eq-Commutative-Subsemiring J)
  is-equiv-has-same-elements-eq-Commutative-Subsemiring =
    fundamental-theorem-id
      is-torsorial-has-same-elements-Commutative-Subsemiring
      has-same-elements-eq-Commutative-Subsemiring

  extensionality-Commutative-Subsemiring :
    (J : Commutative-Subsemiring l2 A) →
    (I ＝ J) ≃ has-same-elements-Commutative-Subsemiring A I J
  pr1 (extensionality-Commutative-Subsemiring J) =
    has-same-elements-eq-Commutative-Subsemiring J
  pr2 (extensionality-Commutative-Subsemiring J) =
    is-equiv-has-same-elements-eq-Commutative-Subsemiring J

  eq-has-same-elements-Commutative-Subsemiring :
    (J : Commutative-Subsemiring l2 A) → has-same-elements-Commutative-Subsemiring A I J → I ＝ J
  eq-has-same-elements-Commutative-Subsemiring J =
    map-inv-equiv (extensionality-Commutative-Subsemiring J)
```
