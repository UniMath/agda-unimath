# Nonunital commutative subsemirings

```agda
module commutative-algebra.nonunital-commutative-subsemirings where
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

open import ring-theory.nonunital-subsemirings
```

</details>

## Idea

An {{#concept "nonunital commutative subsemiring" Agda=Commutative-Subsemiring}}
in a [commutative semiring](commutative-algebra.commutative-semirings.md) `R` is an additive submodule of `R`
that is closed under multiplication by elements of `R`.

## Definitions

### Nonunital commutative subsemirings

```agda
is-nonunital-subsemiring-subset-Commutative-Semiring :
  {l1 l2 : Level} (R : Commutative-Semiring l1) →
  subset-Commutative-Semiring l2 R → UU (l1 ⊔ l2)
is-nonunital-subsemiring-subset-Commutative-Semiring R P =
  is-additive-submonoid-subset-Commutative-Semiring R P ×
  is-closed-under-multiplication-subset-Commutative-Semiring R P

is-prop-is-nonunital-subsemiring-subset-Commutative-Semiring :
  {l1 l2 : Level} (R : Commutative-Semiring l1)
  (P : subset-Commutative-Semiring l2 R) →
  is-prop (is-nonunital-subsemiring-subset-Commutative-Semiring R P)
is-prop-is-nonunital-subsemiring-subset-Commutative-Semiring R P =
  is-prop-product
    ( is-prop-is-additive-submonoid-subset-Commutative-Semiring R P)
    ( is-prop-is-closed-under-multiplication-subset-Commutative-Semiring R P)

Nonunital-Commutative-Subsemiring :
  (l : Level) {l1 : Level} (R : Commutative-Semiring l1) → UU (lsuc l ⊔ l1)
Nonunital-Commutative-Subsemiring l R =
  Σ ( subset-Commutative-Semiring l R)
    ( is-nonunital-subsemiring-subset-Commutative-Semiring R)

module _
  {l1 l2 : Level} (R : Commutative-Semiring l1)
  (I : Nonunital-Commutative-Subsemiring l2 R)
  where

  subset-Nonunital-Commutative-Subsemiring : subset-Commutative-Semiring l2 R
  subset-Nonunital-Commutative-Subsemiring = pr1 I

  is-nonunital-subsemiring-Nonunital-Commutative-Subsemiring :
    is-nonunital-subsemiring-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring
  is-nonunital-subsemiring-Nonunital-Commutative-Subsemiring = pr2 I

  is-in-Nonunital-Commutative-Subsemiring :
    type-Commutative-Semiring R → UU l2
  is-in-Nonunital-Commutative-Subsemiring =
    is-in-subset-Commutative-Semiring R subset-Nonunital-Commutative-Subsemiring

  is-prop-is-in-Nonunital-Commutative-Subsemiring :
    (x : type-Commutative-Semiring R) →
    is-prop (is-in-Nonunital-Commutative-Subsemiring x)
  is-prop-is-in-Nonunital-Commutative-Subsemiring =
    is-prop-is-in-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring

  type-Nonunital-Commutative-Subsemiring : UU (l1 ⊔ l2)
  type-Nonunital-Commutative-Subsemiring =
    type-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring

  inclusion-Nonunital-Commutative-Subsemiring :
    type-Nonunital-Commutative-Subsemiring → type-Commutative-Semiring R
  inclusion-Nonunital-Commutative-Subsemiring =
    inclusion-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring

  ap-inclusion-Nonunital-Commutative-Subsemiring :
    (x y : type-Nonunital-Commutative-Subsemiring) → x ＝ y →
    inclusion-Nonunital-Commutative-Subsemiring x ＝
    inclusion-Nonunital-Commutative-Subsemiring y
  ap-inclusion-Nonunital-Commutative-Subsemiring =
    ap-inclusion-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring

  is-in-subset-inclusion-Nonunital-Commutative-Subsemiring :
    (x : type-Nonunital-Commutative-Subsemiring) →
    is-in-Nonunital-Commutative-Subsemiring
      ( inclusion-Nonunital-Commutative-Subsemiring x)
  is-in-subset-inclusion-Nonunital-Commutative-Subsemiring =
    is-in-subset-inclusion-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring

  is-closed-under-eq-Nonunital-Commutative-Subsemiring :
    {x y : type-Commutative-Semiring R} →
    is-in-Nonunital-Commutative-Subsemiring x →
    x ＝ y → is-in-Nonunital-Commutative-Subsemiring y
  is-closed-under-eq-Nonunital-Commutative-Subsemiring =
    is-closed-under-eq-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring

  is-closed-under-eq-Nonunital-Commutative-Subsemiring' :
    {x y : type-Commutative-Semiring R} →
    is-in-Nonunital-Commutative-Subsemiring y →
    x ＝ y → is-in-Nonunital-Commutative-Subsemiring x
  is-closed-under-eq-Nonunital-Commutative-Subsemiring' =
    is-closed-under-eq-subset-Commutative-Semiring' R
      subset-Nonunital-Commutative-Subsemiring

  is-nonunital-subsemiring-subset-Nonunital-Commutative-Subsemiring :
    is-nonunital-subsemiring-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring
  is-nonunital-subsemiring-subset-Nonunital-Commutative-Subsemiring = pr2 I

  is-additive-submonoid-Nonunital-Commutative-Subsemiring :
    is-additive-submonoid-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring
  is-additive-submonoid-Nonunital-Commutative-Subsemiring =
    pr1 is-nonunital-subsemiring-subset-Nonunital-Commutative-Subsemiring

  contains-zero-Nonunital-Commutative-Subsemiring :
    is-in-Nonunital-Commutative-Subsemiring (zero-Commutative-Semiring R)
  contains-zero-Nonunital-Commutative-Subsemiring =
    pr1 is-additive-submonoid-Nonunital-Commutative-Subsemiring

  zero-Nonunital-Commutative-Subsemiring :
    type-Nonunital-Commutative-Subsemiring
  pr1 zero-Nonunital-Commutative-Subsemiring =
    zero-Commutative-Semiring R
  pr2 zero-Nonunital-Commutative-Subsemiring =
    contains-zero-Nonunital-Commutative-Subsemiring

  is-closed-under-addition-Nonunital-Commutative-Subsemiring :
    is-closed-under-addition-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring
  is-closed-under-addition-Nonunital-Commutative-Subsemiring =
    pr2 is-additive-submonoid-Nonunital-Commutative-Subsemiring

  additive-submonoid-Nonunital-Commutative-Subsemiring :
    Submonoid l2 (additive-monoid-Commutative-Semiring R)
  pr1 additive-submonoid-Nonunital-Commutative-Subsemiring =
    subset-Nonunital-Commutative-Subsemiring
  pr1 (pr2 additive-submonoid-Nonunital-Commutative-Subsemiring) =
    contains-zero-Nonunital-Commutative-Subsemiring
  pr2 (pr2 additive-submonoid-Nonunital-Commutative-Subsemiring) =
    is-closed-under-addition-Nonunital-Commutative-Subsemiring

  add-Nonunital-Commutative-Subsemiring :
    (x y : type-Nonunital-Commutative-Subsemiring) →
    type-Nonunital-Commutative-Subsemiring
  pr1 (add-Nonunital-Commutative-Subsemiring x y) =
    add-Commutative-Semiring R
      ( inclusion-Nonunital-Commutative-Subsemiring x)
      ( inclusion-Nonunital-Commutative-Subsemiring y)
  pr2 (add-Nonunital-Commutative-Subsemiring x y) =
    is-closed-under-addition-Nonunital-Commutative-Subsemiring (pr2 x) (pr2 y)

  is-closed-under-multiplication-Nonunital-Commutative-Subsemiring :
    is-closed-under-multiplication-subset-Commutative-Semiring R
      subset-Nonunital-Commutative-Subsemiring
  is-closed-under-multiplication-Nonunital-Commutative-Subsemiring =
    pr2 is-nonunital-subsemiring-subset-Nonunital-Commutative-Subsemiring

  mul-Nonunital-Commutative-Subsemiring :
    (x y : type-Nonunital-Commutative-Subsemiring) →
    type-Nonunital-Commutative-Subsemiring
  pr1 (mul-Nonunital-Commutative-Subsemiring x y) =
    mul-Commutative-Semiring R
      ( inclusion-Nonunital-Commutative-Subsemiring x)
      ( inclusion-Nonunital-Commutative-Subsemiring y)
  pr2 (mul-Nonunital-Commutative-Subsemiring x y) =
    is-closed-under-multiplication-Nonunital-Commutative-Subsemiring
      ( pr2 x)
      ( pr2 y)
```

## Properties

### Characterizing equality of commutative subsemirings

```agda
module _
  {l1 l2 l3 : Level} (R : Commutative-Semiring l1)
  (I : Nonunital-Commutative-Subsemiring l2 R)
  where

  has-same-elements-Nonunital-Commutative-Subsemiring :
    (J : Nonunital-Commutative-Subsemiring l3 R) → UU (l1 ⊔ l2 ⊔ l3)
  has-same-elements-Nonunital-Commutative-Subsemiring J =
    has-same-elements-subtype
      ( subset-Nonunital-Commutative-Subsemiring R I)
      ( subset-Nonunital-Commutative-Subsemiring R J)

module _
  {l1 l2 : Level} (R : Commutative-Semiring l1)
  (I : Nonunital-Commutative-Subsemiring l2 R)
  where

  refl-has-same-elements-Nonunital-Commutative-Subsemiring :
    has-same-elements-Nonunital-Commutative-Subsemiring R I I
  refl-has-same-elements-Nonunital-Commutative-Subsemiring =
    refl-has-same-elements-subtype
      ( subset-Nonunital-Commutative-Subsemiring R I)

  is-torsorial-has-same-elements-Nonunital-Commutative-Subsemiring :
    is-torsorial (has-same-elements-Nonunital-Commutative-Subsemiring R I)
  is-torsorial-has-same-elements-Nonunital-Commutative-Subsemiring =
    is-torsorial-Eq-subtype
      ( is-torsorial-has-same-elements-subtype
        ( subset-Nonunital-Commutative-Subsemiring R I))
      ( is-prop-is-nonunital-subsemiring-subset-Commutative-Semiring R)
      ( subset-Nonunital-Commutative-Subsemiring R I)
      ( refl-has-same-elements-Nonunital-Commutative-Subsemiring)
      ( is-nonunital-subsemiring-Nonunital-Commutative-Subsemiring R I)

  has-same-elements-eq-Nonunital-Commutative-Subsemiring :
    (J : Nonunital-Commutative-Subsemiring l2 R) →
    I ＝ J → has-same-elements-Nonunital-Commutative-Subsemiring R I J
  has-same-elements-eq-Nonunital-Commutative-Subsemiring .I refl =
    refl-has-same-elements-Nonunital-Commutative-Subsemiring

  is-equiv-has-same-elements-eq-Nonunital-Commutative-Subsemiring :
    (J : Nonunital-Commutative-Subsemiring l2 R) →
    is-equiv (has-same-elements-eq-Nonunital-Commutative-Subsemiring J)
  is-equiv-has-same-elements-eq-Nonunital-Commutative-Subsemiring =
    fundamental-theorem-id
      is-torsorial-has-same-elements-Nonunital-Commutative-Subsemiring
      has-same-elements-eq-Nonunital-Commutative-Subsemiring

  extensionality-Nonunital-Commutative-Subsemiring :
    (J : Nonunital-Commutative-Subsemiring l2 R) →
    (I ＝ J) ≃ has-same-elements-Nonunital-Commutative-Subsemiring R I J
  pr1 (extensionality-Nonunital-Commutative-Subsemiring J) =
    has-same-elements-eq-Nonunital-Commutative-Subsemiring J
  pr2 (extensionality-Nonunital-Commutative-Subsemiring J) =
    is-equiv-has-same-elements-eq-Nonunital-Commutative-Subsemiring J

  eq-has-same-elements-Nonunital-Commutative-Subsemiring :
    (J : Nonunital-Commutative-Subsemiring l2 R) →
    has-same-elements-Nonunital-Commutative-Subsemiring R I J → I ＝ J
  eq-has-same-elements-Nonunital-Commutative-Subsemiring J =
    map-inv-equiv (extensionality-Nonunital-Commutative-Subsemiring J)
```
