# Ideals of semirings

```agda
module ring-theory.ideals-semirings where
```

<details><summary>Imports</summary>

```agda
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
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
open import ring-theory.semirings
open import ring-theory.subsemirings
open import ring-theory.subsets-semirings
```

</details>

## Idea

An {{#concept "ideal" Disambiguation="in a semiring" Agda=ideal-Semiring}}
(resp. a
{{#concept "left" Disambiguation="ideal in a semiring" Agda=left-ideal-Semiring}}/{{#concept "right ideal" Disambiguation="in a semiring" Agda=right-ideal-Semiring}})
in a [semiring](ring-theory.semirings.md) `R` is an additive submodule of `R`
that is closed under multiplication by elements of `R` (from the left/right).

**Note.** This is the standard definition of ideals in semirings. However, such
two-sided ideals do not correspond uniquely to
[congruences](ring-theory.congruence-relations-semirings.md) on `R`. If we ask
in addition that the underlying additive submodule is normal, then we get unique
correspondence to congruences. We will call such ideals _normal_.

## Overview of all files concerning ideals in semirings

{{#include tables/ideals-semirings.md}}

## Definitions

### Ideals of semirings

```agda
module _
  {l1 l2 : Level} (R : Semiring l1) (P : subset-Semiring l2 R)
  where
  
  is-ideal-subset-Semiring :
    UU (l1 ⊔ l2)
  is-ideal-subset-Semiring =
    is-additive-submonoid-subset-Semiring R P ×
    is-closed-under-two-sided-multiplication-subset-Semiring R P

  is-prop-is-ideal-subset-Semiring :
    is-prop is-ideal-subset-Semiring
  is-prop-is-ideal-subset-Semiring =
    is-prop-product
      ( is-prop-is-additive-submonoid-subset-Semiring R P)
      ( is-prop-is-closed-under-two-sided-multiplication-subset-Semiring R P)

  is-ideal-prop-subset-Semiring :
    Prop (l1 ⊔ l2)
  pr1 is-ideal-prop-subset-Semiring =
    is-ideal-subset-Semiring
  pr2 is-ideal-prop-subset-Semiring =
    is-prop-is-ideal-subset-Semiring

ideal-Semiring :
  (l : Level) {l1 : Level} (R : Semiring l1) → UU (lsuc l ⊔ l1)
ideal-Semiring l R =
  Σ (subset-Semiring l R) (is-ideal-subset-Semiring R)

module _
  {l1 l2 : Level} (R : Semiring l1) (I : ideal-Semiring l2 R)
  where

  subset-ideal-Semiring : subset-Semiring l2 R
  subset-ideal-Semiring = pr1 I

  is-ideal-ideal-Semiring :
    is-ideal-subset-Semiring R subset-ideal-Semiring
  is-ideal-ideal-Semiring = pr2 I

  is-in-ideal-Semiring : type-Semiring R → UU l2
  is-in-ideal-Semiring =
    is-in-subset-Semiring R subset-ideal-Semiring

  is-prop-is-in-ideal-Semiring :
    (x : type-Semiring R) → is-prop (is-in-ideal-Semiring x)
  is-prop-is-in-ideal-Semiring =
    is-prop-is-in-subset-Semiring R subset-ideal-Semiring

  type-ideal-Semiring : UU (l1 ⊔ l2)
  type-ideal-Semiring =
    type-subset-Semiring R subset-ideal-Semiring

  inclusion-ideal-Semiring :
    type-ideal-Semiring → type-Semiring R
  inclusion-ideal-Semiring =
    inclusion-subset-Semiring R subset-ideal-Semiring

  ap-inclusion-ideal-Semiring :
    (x y : type-ideal-Semiring) → x ＝ y →
    inclusion-ideal-Semiring x ＝ inclusion-ideal-Semiring y
  ap-inclusion-ideal-Semiring =
    ap-inclusion-subset-Semiring R subset-ideal-Semiring

  is-in-subset-inclusion-ideal-Semiring :
    (x : type-ideal-Semiring) →
    is-in-ideal-Semiring (inclusion-ideal-Semiring x)
  is-in-subset-inclusion-ideal-Semiring =
    is-in-subset-inclusion-subset-Semiring R subset-ideal-Semiring

  is-closed-under-eq-ideal-Semiring :
    {x y : type-Semiring R} → is-in-ideal-Semiring x →
    (x ＝ y) → is-in-ideal-Semiring y
  is-closed-under-eq-ideal-Semiring =
    is-closed-under-eq-subset-Semiring R subset-ideal-Semiring

  is-closed-under-eq-ideal-Semiring' :
    {x y : type-Semiring R} → is-in-ideal-Semiring y →
    (x ＝ y) → is-in-ideal-Semiring x
  is-closed-under-eq-ideal-Semiring' =
    is-closed-under-eq-subset-Semiring' R subset-ideal-Semiring

  is-additive-submonoid-ideal-Semiring :
    is-additive-submonoid-subset-Semiring R subset-ideal-Semiring
  is-additive-submonoid-ideal-Semiring =
    pr1 is-ideal-ideal-Semiring

  additive-submonoid-ideal-Semiring :
    Submonoid l2 (additive-monoid-Semiring R)
  pr1 additive-submonoid-ideal-Semiring =
    subset-ideal-Semiring
  pr2 additive-submonoid-ideal-Semiring =
    is-additive-submonoid-ideal-Semiring

  contains-zero-ideal-Semiring :
    is-in-ideal-Semiring (zero-Semiring R)
  contains-zero-ideal-Semiring =
    pr1 is-additive-submonoid-ideal-Semiring

  is-closed-under-addition-ideal-Semiring :
    is-closed-under-addition-subset-Semiring R subset-ideal-Semiring
  is-closed-under-addition-ideal-Semiring =
    pr2 is-additive-submonoid-ideal-Semiring

  is-closed-under-two-sided-multiplication-ideal-Semiring :
    is-closed-under-two-sided-multiplication-subset-Semiring R
      ( subset-ideal-Semiring)
  is-closed-under-two-sided-multiplication-ideal-Semiring =
    pr2 is-ideal-ideal-Semiring
    
  is-closed-under-left-multiplication-ideal-Semiring :
    is-closed-under-left-multiplication-subset-Semiring R subset-ideal-Semiring
  is-closed-under-left-multiplication-ideal-Semiring =
    is-closed-under-left-multiplication-is-closed-under-two-sided-multiplication-subset-Semiring
      ( R)
      ( subset-ideal-Semiring)
      ( is-closed-under-two-sided-multiplication-ideal-Semiring)

  is-closed-under-right-multiplication-ideal-Semiring :
    is-closed-under-right-multiplication-subset-Semiring R
      subset-ideal-Semiring
  is-closed-under-right-multiplication-ideal-Semiring =
    is-closed-under-right-multiplication-is-closed-under-two-sided-multiplication-subset-Semiring
      ( R)
      ( subset-ideal-Semiring)
      ( is-closed-under-two-sided-multiplication-ideal-Semiring)

  is-closed-under-multiplication-ideal-Semiring :
    is-closed-under-multiplication-subset-Semiring R subset-ideal-Semiring
  is-closed-under-multiplication-ideal-Semiring =
    is-closed-under-multiplication-is-closed-under-left-multiplication-subset-Semiring
      ( R)
      ( subset-ideal-Semiring)
      ( is-closed-under-left-multiplication-ideal-Semiring)

  is-nonunital-subsemiring-ideal-Semiring :
    is-nonunital-subsemiring-subset-Semiring R subset-ideal-Semiring
  pr1 is-nonunital-subsemiring-ideal-Semiring =
    is-additive-submonoid-ideal-Semiring
  pr2 is-nonunital-subsemiring-ideal-Semiring =
    is-closed-under-multiplication-ideal-Semiring

  nonunital-subsemiring-ideal-Semiring :
    Nonunital-Subsemiring l2 R
  pr1 nonunital-subsemiring-ideal-Semiring =
    subset-ideal-Semiring
  pr2 nonunital-subsemiring-ideal-Semiring =
    is-nonunital-subsemiring-ideal-Semiring
```

## Properties

### Characterizing equality of ideals in semirings

```agda
module _
  {l1 l2 l3 : Level} (R : Semiring l1) (I : ideal-Semiring l2 R)
  where

  has-same-elements-ideal-Semiring :
    (J : ideal-Semiring l3 R) → UU (l1 ⊔ l2 ⊔ l3)
  has-same-elements-ideal-Semiring J =
    has-same-elements-subtype
      ( subset-ideal-Semiring R I)
      ( subset-ideal-Semiring R J)

module _
  {l1 l2 : Level} (R : Semiring l1) (I : ideal-Semiring l2 R)
  where

  refl-has-same-elements-ideal-Semiring :
    has-same-elements-ideal-Semiring R I I
  refl-has-same-elements-ideal-Semiring =
    refl-has-same-elements-subtype (subset-ideal-Semiring R I)

  is-torsorial-has-same-elements-ideal-Semiring :
    is-torsorial (has-same-elements-ideal-Semiring R I)
  is-torsorial-has-same-elements-ideal-Semiring =
    is-torsorial-Eq-subtype
      ( is-torsorial-has-same-elements-subtype (subset-ideal-Semiring R I))
      ( is-prop-is-ideal-subset-Semiring R)
      ( subset-ideal-Semiring R I)
      ( refl-has-same-elements-ideal-Semiring)
      ( is-ideal-ideal-Semiring R I)

  has-same-elements-eq-ideal-Semiring :
    (J : ideal-Semiring l2 R) →
    (I ＝ J) → has-same-elements-ideal-Semiring R I J
  has-same-elements-eq-ideal-Semiring .I refl =
    refl-has-same-elements-ideal-Semiring

  is-equiv-has-same-elements-eq-ideal-Semiring :
    (J : ideal-Semiring l2 R) → is-equiv (has-same-elements-eq-ideal-Semiring J)
  is-equiv-has-same-elements-eq-ideal-Semiring =
    fundamental-theorem-id
      is-torsorial-has-same-elements-ideal-Semiring
      has-same-elements-eq-ideal-Semiring

  extensionality-ideal-Semiring :
    (J : ideal-Semiring l2 R) →
    (I ＝ J) ≃ has-same-elements-ideal-Semiring R I J
  pr1 (extensionality-ideal-Semiring J) =
    has-same-elements-eq-ideal-Semiring J
  pr2 (extensionality-ideal-Semiring J) =
    is-equiv-has-same-elements-eq-ideal-Semiring J

  eq-has-same-elements-ideal-Semiring :
    (J : ideal-Semiring l2 R) → has-same-elements-ideal-Semiring R I J → I ＝ J
  eq-has-same-elements-ideal-Semiring J =
    map-inv-equiv (extensionality-ideal-Semiring J)
```
