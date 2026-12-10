# Subtractive ideals of commutative semirings

```agda
module commutative-algebra.subtractive-ideals-commutative-semirings where
```

<details><summary>Imports</summary>

```agda
open import commutative-algebra.ideals-commutative-semirings
open import commutative-algebra.nonunital-commutative-subsemirings
open import commutative-algebra.commutative-semirings
open import commutative-algebra.subsets-commutative-semirings
open import commutative-algebra.subtractive-subsets-commutative-semirings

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

open import ring-theory.subtractive-ideals-semirings
```

</details>

## Idea

An [ideal](commutative-algebra.ideals-commutative-semirings.md) `I` of a [commutative semiring](commutative-algebra.commutative-semirings.md) `R` is said to be
{{#concept "subtractive" Disambiguation="ideal of a commutative semiring" Agda=subtractive-ideal-Commutative-Semiring}}
if for any `x y ∈ R` we have

```text
  x ∈ I ⇒ x + y ∈ I ⇒ y ∈ I.
```

That is, a subtractive ideal is a ideal satisfying a 3-for-2 property.

## Definitions

### The predicate of being a subtractive ideal

```agda
module _
  {l1 l2 : Level} (R : Commutative-Semiring l1) (I : ideal-Commutative-Semiring l2 R)
  where

  is-subtractive-ideal-Commutative-Semiring :
    UU (l1 ⊔ l2)
  is-subtractive-ideal-Commutative-Semiring =
    is-subtractive-subset-Commutative-Semiring R (subset-ideal-Commutative-Semiring R I)

  is-prop-is-subtractive-ideal-Commutative-Semiring :
    is-prop is-subtractive-ideal-Commutative-Semiring
  is-prop-is-subtractive-ideal-Commutative-Semiring =
    is-prop-is-subtractive-subset-Commutative-Semiring R (subset-ideal-Commutative-Semiring R I)

  is-subtractive-prop-ideal-Commutative-Semiring :
    Prop (l1 ⊔ l2)
  pr1 is-subtractive-prop-ideal-Commutative-Semiring =
    is-subtractive-ideal-Commutative-Semiring
  pr2 is-subtractive-prop-ideal-Commutative-Semiring =
    is-prop-is-subtractive-ideal-Commutative-Semiring
```

### The type of subtractive ideals

```agda
subtractive-ideal-Commutative-Semiring :
  {l1 : Level} (l2 : Level) (R : Commutative-Semiring l1) → UU (l1 ⊔ lsuc l2)
subtractive-ideal-Commutative-Semiring l2 R =
  Σ (ideal-Commutative-Semiring l2 R) (is-subtractive-ideal-Commutative-Semiring R)

module _
  {l1 l2 : Level} (R : Commutative-Semiring l1) (I : subtractive-ideal-Commutative-Semiring l2 R)
  where

  ideal-subtractive-ideal-Commutative-Semiring : ideal-Commutative-Semiring l2 R
  ideal-subtractive-ideal-Commutative-Semiring = pr1 I

  is-subtractive-subtractive-ideal-Commutative-Semiring :
    is-subtractive-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring
  is-subtractive-subtractive-ideal-Commutative-Semiring =
    pr2 I

  subset-subtractive-ideal-Commutative-Semiring : subset-Commutative-Semiring l2 R
  subset-subtractive-ideal-Commutative-Semiring =
    subset-ideal-Commutative-Semiring R ideal-subtractive-ideal-Commutative-Semiring

  is-ideal-subtractive-ideal-Commutative-Semiring :
    is-ideal-subset-Commutative-Semiring R subset-subtractive-ideal-Commutative-Semiring
  is-ideal-subtractive-ideal-Commutative-Semiring =
    is-ideal-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-in-subtractive-ideal-Commutative-Semiring : type-Commutative-Semiring R → UU l2
  is-in-subtractive-ideal-Commutative-Semiring =
    is-in-ideal-Commutative-Semiring R ideal-subtractive-ideal-Commutative-Semiring

  is-prop-is-in-subtractive-ideal-Commutative-Semiring :
    (x : type-Commutative-Semiring R) → is-prop (is-in-subtractive-ideal-Commutative-Semiring x)
  is-prop-is-in-subtractive-ideal-Commutative-Semiring =
    is-prop-is-in-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  type-subtractive-ideal-Commutative-Semiring : UU (l1 ⊔ l2)
  type-subtractive-ideal-Commutative-Semiring =
    type-ideal-Commutative-Semiring R ideal-subtractive-ideal-Commutative-Semiring

  inclusion-subtractive-ideal-Commutative-Semiring :
    type-subtractive-ideal-Commutative-Semiring → type-Commutative-Semiring R
  inclusion-subtractive-ideal-Commutative-Semiring =
    inclusion-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  ap-inclusion-subtractive-ideal-Commutative-Semiring :
    (x y : type-subtractive-ideal-Commutative-Semiring) → x ＝ y →
    inclusion-subtractive-ideal-Commutative-Semiring x ＝
    inclusion-subtractive-ideal-Commutative-Semiring y
  ap-inclusion-subtractive-ideal-Commutative-Semiring =
    ap-inclusion-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-in-subset-inclusion-subtractive-ideal-Commutative-Semiring :
    (x : type-subtractive-ideal-Commutative-Semiring) →
    is-in-subtractive-ideal-Commutative-Semiring (inclusion-subtractive-ideal-Commutative-Semiring x)
  is-in-subset-inclusion-subtractive-ideal-Commutative-Semiring =
    is-in-subset-inclusion-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-closed-under-eq-subtractive-ideal-Commutative-Semiring :
    {x y : type-Commutative-Semiring R} → is-in-subtractive-ideal-Commutative-Semiring x →
    (x ＝ y) → is-in-subtractive-ideal-Commutative-Semiring y
  is-closed-under-eq-subtractive-ideal-Commutative-Semiring =
    is-closed-under-eq-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring
    
  is-closed-under-eq-subtractive-ideal-Commutative-Semiring' :
    {x y : type-Commutative-Semiring R} → is-in-subtractive-ideal-Commutative-Semiring y →
    (x ＝ y) → is-in-subtractive-ideal-Commutative-Semiring x
  is-closed-under-eq-subtractive-ideal-Commutative-Semiring' =
    is-closed-under-eq-ideal-Commutative-Semiring' R
      ideal-subtractive-ideal-Commutative-Semiring

  is-additive-submonoid-subtractive-ideal-Commutative-Semiring :
    is-additive-submonoid-subset-Commutative-Semiring R
      subset-subtractive-ideal-Commutative-Semiring
  is-additive-submonoid-subtractive-ideal-Commutative-Semiring =
    is-additive-submonoid-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  additive-submonoid-subtractive-ideal-Commutative-Semiring :
    Submonoid l2 (additive-monoid-Commutative-Semiring R)
  additive-submonoid-subtractive-ideal-Commutative-Semiring =
    additive-submonoid-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  contains-zero-subtractive-ideal-Commutative-Semiring :
    is-in-subtractive-ideal-Commutative-Semiring (zero-Commutative-Semiring R)
  contains-zero-subtractive-ideal-Commutative-Semiring =
    contains-zero-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-closed-under-addition-subtractive-ideal-Commutative-Semiring :
    is-closed-under-addition-subset-Commutative-Semiring R
      subset-subtractive-ideal-Commutative-Semiring
  is-closed-under-addition-subtractive-ideal-Commutative-Semiring =
    is-closed-under-addition-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-closed-under-left-multiplication-subtractive-ideal-Commutative-Semiring :
    is-closed-under-left-multiplication-subset-Commutative-Semiring R
      ( subset-subtractive-ideal-Commutative-Semiring)
  is-closed-under-left-multiplication-subtractive-ideal-Commutative-Semiring =
    is-closed-under-left-multiplication-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-closed-under-right-multiplication-subtractive-ideal-Commutative-Semiring :
    is-closed-under-right-multiplication-subset-Commutative-Semiring R
      ( subset-subtractive-ideal-Commutative-Semiring)
  is-closed-under-right-multiplication-subtractive-ideal-Commutative-Semiring =
    is-closed-under-right-multiplication-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-closed-under-two-sided-multiplication-subtractive-ideal-Commutative-Semiring :
    is-closed-under-two-sided-multiplication-subset-Commutative-Semiring R
      ( subset-subtractive-ideal-Commutative-Semiring)
  is-closed-under-two-sided-multiplication-subtractive-ideal-Commutative-Semiring =
    is-closed-under-two-sided-multiplication-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-closed-under-multiplication-subtractive-ideal-Commutative-Semiring :
    is-closed-under-multiplication-subset-Commutative-Semiring R
      ( subset-subtractive-ideal-Commutative-Semiring)
  is-closed-under-multiplication-subtractive-ideal-Commutative-Semiring =
    is-closed-under-multiplication-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  is-nonunital-subsemiring-subtractive-ideal-Commutative-Semiring :
    is-nonunital-subsemiring-subset-Commutative-Semiring R subset-subtractive-ideal-Commutative-Semiring
  is-nonunital-subsemiring-subtractive-ideal-Commutative-Semiring =
    is-nonunital-subsemiring-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring

  nonunital-subsemiring-subtractive-ideal-Commutative-Semiring :
    Nonunital-Commutative-Subsemiring l2 R
  nonunital-subsemiring-subtractive-ideal-Commutative-Semiring =
    nonunital-subsemiring-ideal-Commutative-Semiring R
      ideal-subtractive-ideal-Commutative-Semiring
```

## Properties

### Characterizing equality of subtractive ideals in commutative semirings

```agda
module _
  {l1 l2 l3 : Level} (R : Commutative-Semiring l1)
  (I : subtractive-ideal-Commutative-Semiring l2 R)
  where

  has-same-elements-subtractive-ideal-Commutative-Semiring :
    (J : subtractive-ideal-Commutative-Semiring l3 R) → UU (l1 ⊔ l2 ⊔ l3)
  has-same-elements-subtractive-ideal-Commutative-Semiring J =
    has-same-elements-subtype
      ( subset-subtractive-ideal-Commutative-Semiring R I)
      ( subset-subtractive-ideal-Commutative-Semiring R J)

module _
  {l1 l2 : Level} (R : Commutative-Semiring l1)
  (I : subtractive-ideal-Commutative-Semiring l2 R)
  where

  refl-has-same-elements-subtractive-ideal-Commutative-Semiring :
    has-same-elements-subtractive-ideal-Commutative-Semiring R I I
  refl-has-same-elements-subtractive-ideal-Commutative-Semiring =
    refl-has-same-elements-ideal-Commutative-Semiring R
      ( ideal-subtractive-ideal-Commutative-Semiring R I)

  is-torsorial-has-same-elements-subtractive-ideal-Commutative-Semiring :
    is-torsorial (has-same-elements-subtractive-ideal-Commutative-Semiring R I)
  is-torsorial-has-same-elements-subtractive-ideal-Commutative-Semiring =
    is-torsorial-Eq-subtype
      ( is-torsorial-has-same-elements-ideal-Commutative-Semiring R
        ( ideal-subtractive-ideal-Commutative-Semiring R I))
      ( is-prop-is-subtractive-ideal-Commutative-Semiring R)
      ( ideal-subtractive-ideal-Commutative-Semiring R I)
      ( refl-has-same-elements-subtractive-ideal-Commutative-Semiring)
      ( is-subtractive-subtractive-ideal-Commutative-Semiring R I)

  has-same-elements-eq-subtractive-ideal-Commutative-Semiring :
    (J : subtractive-ideal-Commutative-Semiring l2 R) →
    (I ＝ J) → has-same-elements-subtractive-ideal-Commutative-Semiring R I J
  has-same-elements-eq-subtractive-ideal-Commutative-Semiring .I refl =
    refl-has-same-elements-subtractive-ideal-Commutative-Semiring

  is-equiv-has-same-elements-eq-subtractive-ideal-Commutative-Semiring :
    (J : subtractive-ideal-Commutative-Semiring l2 R) →
    is-equiv (has-same-elements-eq-subtractive-ideal-Commutative-Semiring J)
  is-equiv-has-same-elements-eq-subtractive-ideal-Commutative-Semiring =
    fundamental-theorem-id
      is-torsorial-has-same-elements-subtractive-ideal-Commutative-Semiring
      has-same-elements-eq-subtractive-ideal-Commutative-Semiring

  extensionality-subtractive-ideal-Commutative-Semiring :
    (J : subtractive-ideal-Commutative-Semiring l2 R) →
    (I ＝ J) ≃ has-same-elements-subtractive-ideal-Commutative-Semiring R I J
  pr1 (extensionality-subtractive-ideal-Commutative-Semiring J) =
    has-same-elements-eq-subtractive-ideal-Commutative-Semiring J
  pr2 (extensionality-subtractive-ideal-Commutative-Semiring J) =
    is-equiv-has-same-elements-eq-subtractive-ideal-Commutative-Semiring J

  eq-has-same-elements-subtractive-ideal-Commutative-Semiring :
    (J : subtractive-ideal-Commutative-Semiring l2 R) →
    has-same-elements-subtractive-ideal-Commutative-Semiring R I J → I ＝ J
  eq-has-same-elements-subtractive-ideal-Commutative-Semiring J =
    map-inv-equiv (extensionality-subtractive-ideal-Commutative-Semiring J)
```

## See also

- [Subtractive commutative semirings](commutative-algebra.subtractive-commutative-semirings.md)
- [Subtractively principal commutative semirings](commutative-algebra.subtractively-principal-commutative-semirings.md)
- [Principally subtractive commutative semirings](commutative-algebra.principally-subtractive-commutative-semirings.md)
