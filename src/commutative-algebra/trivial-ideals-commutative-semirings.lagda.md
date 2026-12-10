# Trivial ideals of commutative semirings

```agda
module commutative-algebra.trivial-ideals-commutative-semirings where
```

<details><summary>Imports</summary>

```agda
open import commutative-algebra.ideals-commutative-semirings
open import commutative-algebra.poset-of-ideals-commutative-semirings
open import commutative-algebra.commutative-semirings
open import commutative-algebra.subsets-commutative-semirings
open import commutative-algebra.subtractive-ideals-commutative-semirings

open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.dependent-function-types
open import foundation.dependent-products-propositions
open import foundation.function-types
open import foundation.identity-types
open import foundation.propositions
open import foundation.sets
open import foundation.universe-levels

open import ring-theory.trivial-ideals-semirings
```

</details>

## Idea

An [ideal](commutative-algebra.ideals-commutative-semirings.md) `I` of a [commutative semiring](commutative-algebra.commutative-semirings.md) `R` is called {{#concept "trivial" Disambiguation="ideal of a commutative semiring" Agda=is-trivial-ideal-Semiring}} if every element of `I` is equal to `0`.

The (standard) {{#concept "trivial ideal" Disambiguation=semiring Agda=trivial-ideal-Commutative-Semiring}} is the ideal whose underlying [subset](commutative-algebra.subsets-semirings.md) is

```text
  { x : R ∣ x ＝ 0 }.
```

## Definitions

### The predicate of being a trivial ideal of a commutative semiring

```agda
module _
  {l1 l2 : Level} (A : Commutative-Semiring l1) (I : ideal-Commutative-Semiring l2 A)
  where

  is-trivial-ideal-Commutative-Semiring : UU (l1 ⊔ l2)
  is-trivial-ideal-Commutative-Semiring =
    is-trivial-ideal-Semiring (semiring-Commutative-Semiring A) I

  is-prop-is-trivial-ideal-Commutative-Semiring :
    is-prop is-trivial-ideal-Commutative-Semiring
  is-prop-is-trivial-ideal-Commutative-Semiring =
    is-prop-is-trivial-ideal-Semiring (semiring-Commutative-Semiring A) I

  is-trivial-prop-ideal-Commutative-Semiring : Prop (l1 ⊔ l2)
  is-trivial-prop-ideal-Commutative-Semiring =
    is-trivial-prop-ideal-Semiring (semiring-Commutative-Semiring A) I
```

### The standard trivial ideal of a commutative semiring

```agda
module _
  {l1 : Level} (A : Commutative-Semiring l1)
  where

  subset-trivial-ideal-Commutative-Semiring :
    subset-Commutative-Semiring l1 A
  subset-trivial-ideal-Commutative-Semiring =
    subset-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  is-in-trivial-ideal-Commutative-Semiring :
    type-Commutative-Semiring A → UU l1
  is-in-trivial-ideal-Commutative-Semiring =
    is-in-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  is-prop-is-in-trivial-ideal-Commutative-Semiring :
    (x : type-Commutative-Semiring A) →
    is-prop (is-in-trivial-ideal-Commutative-Semiring x)
  is-prop-is-in-trivial-ideal-Commutative-Semiring =
    is-prop-is-in-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  type-trivial-ideal-Commutative-Semiring :
    UU l1
  type-trivial-ideal-Commutative-Semiring =
    type-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  inclusion-trivial-ideal-Commutative-Semiring :
    type-trivial-ideal-Commutative-Semiring → type-Commutative-Semiring A
  inclusion-trivial-ideal-Commutative-Semiring =
    inclusion-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  ap-inclusion-trivial-ideal-Commutative-Semiring :
    (x y : type-trivial-ideal-Commutative-Semiring) → x ＝ y →
    inclusion-trivial-ideal-Commutative-Semiring x ＝
    inclusion-trivial-ideal-Commutative-Semiring y
  ap-inclusion-trivial-ideal-Commutative-Semiring =
    ap-inclusion-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  is-in-trivial-ideal-inclusion-trivial-ideal-Commutative-Semiring :
    (x : type-trivial-ideal-Commutative-Semiring) →
    is-in-trivial-ideal-Commutative-Semiring
      ( inclusion-trivial-ideal-Commutative-Semiring x)
  is-in-trivial-ideal-inclusion-trivial-ideal-Commutative-Semiring =
    is-in-trivial-ideal-inclusion-trivial-ideal-Semiring
      ( semiring-Commutative-Semiring A)

  is-closed-under-eq-trivial-ideal-Commutative-Semiring :
    {x y : type-Commutative-Semiring A} →
    is-in-trivial-ideal-Commutative-Semiring x →
    x ＝ y → is-in-trivial-ideal-Commutative-Semiring y
  is-closed-under-eq-trivial-ideal-Commutative-Semiring =
    is-closed-under-eq-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  is-closed-under-eq-trivial-ideal-Commutative-Semiring' :
    {x y : type-Commutative-Semiring A} →
    is-in-trivial-ideal-Commutative-Semiring y →
    x ＝ y → is-in-trivial-ideal-Commutative-Semiring x
  is-closed-under-eq-trivial-ideal-Commutative-Semiring' =
    is-closed-under-eq-trivial-ideal-Semiring' (semiring-Commutative-Semiring A)

  contains-zero-trivial-ideal-Commutative-Semiring :
    contains-zero-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  contains-zero-trivial-ideal-Commutative-Semiring =
    contains-zero-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  is-closed-under-addition-trivial-ideal-Commutative-Semiring :
    is-closed-under-addition-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-closed-under-addition-trivial-ideal-Commutative-Semiring =
    is-closed-under-addition-trivial-ideal-Semiring
      ( semiring-Commutative-Semiring A)

  is-additive-submonoid-trivial-ideal-Commutative-Semiring :
    is-additive-submonoid-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-additive-submonoid-trivial-ideal-Commutative-Semiring =
    is-additive-submonoid-trivial-ideal-Semiring
      ( semiring-Commutative-Semiring A)

  is-closed-under-two-sided-multiplication-trivial-ideal-Commutative-Semiring :
    is-closed-under-two-sided-multiplication-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-closed-under-two-sided-multiplication-trivial-ideal-Commutative-Semiring =
    is-closed-under-two-sided-multiplication-trivial-ideal-Semiring
      ( semiring-Commutative-Semiring A)

  is-closed-under-left-multiplication-trivial-ideal-Commutative-Semiring :
    is-closed-under-left-multiplication-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-closed-under-left-multiplication-trivial-ideal-Commutative-Semiring =
    is-closed-under-left-multiplication-trivial-ideal-Semiring 
      ( semiring-Commutative-Semiring A)

  is-closed-under-right-multiplication-trivial-ideal-Commutative-Semiring :
    is-closed-under-right-multiplication-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-closed-under-right-multiplication-trivial-ideal-Commutative-Semiring =
    is-closed-under-right-multiplication-trivial-ideal-Semiring
      ( semiring-Commutative-Semiring A)

  is-closed-under-multiplication-trivial-ideal-Commutative-Semiring :
    is-closed-under-multiplication-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-closed-under-multiplication-trivial-ideal-Commutative-Semiring =
    is-closed-under-multiplication-trivial-ideal-Semiring
      ( semiring-Commutative-Semiring A)

  is-left-ideal-trivial-ideal-Commutative-Semiring :
    is-left-ideal-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-left-ideal-trivial-ideal-Commutative-Semiring =
    is-left-ideal-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  trivial-left-ideal-Commutative-Semiring :
    left-ideal-Commutative-Semiring l1 A
  trivial-left-ideal-Commutative-Semiring =
    trivial-left-ideal-Semiring (semiring-Commutative-Semiring A)

  is-right-ideal-trivial-ideal-Commutative-Semiring :
    is-right-ideal-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-right-ideal-trivial-ideal-Commutative-Semiring =
    is-right-ideal-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  trivial-right-ideal-Commutative-Semiring :
    right-ideal-Commutative-Semiring l1 A
  trivial-right-ideal-Commutative-Semiring =
    trivial-right-ideal-Semiring (semiring-Commutative-Semiring A)

  is-ideal-trivial-ideal-Commutative-Semiring :
    is-ideal-subset-Commutative-Semiring A
      subset-trivial-ideal-Commutative-Semiring
  is-ideal-trivial-ideal-Commutative-Semiring =
    is-ideal-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  trivial-ideal-Commutative-Semiring :
    ideal-Commutative-Semiring l1 A
  trivial-ideal-Commutative-Semiring =
    trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  is-trivial-trivial-ideal-Commutative-Semiring :
    is-trivial-ideal-Commutative-Semiring A trivial-ideal-Commutative-Semiring
  is-trivial-trivial-ideal-Commutative-Semiring =
    is-trivial-trivial-ideal-Semiring (semiring-Commutative-Semiring A)
```

## Properties

### Any trivial ideal is subtractive

```agda
module _
  {l1 l2 : Level} (A : Commutative-Semiring l1)
  (I : ideal-Commutative-Semiring l2 A)
  where

  is-subtractive-is-trivial-ideal-Commutative-Semiring :
    is-trivial-ideal-Commutative-Semiring A I →
    is-subtractive-ideal-Commutative-Semiring A I
  is-subtractive-is-trivial-ideal-Commutative-Semiring =
    is-subtractive-is-trivial-ideal-Semiring (semiring-Commutative-Semiring A) I

module _
  {l1 : Level} (A : Commutative-Semiring l1)
  where

  is-subtractive-trivial-ideal-Commutative-Semiring :
    is-subtractive-ideal-Commutative-Semiring A
      ( trivial-ideal-Commutative-Semiring A)
  is-subtractive-trivial-ideal-Commutative-Semiring =
    is-subtractive-trivial-ideal-Semiring (semiring-Commutative-Semiring A)

  trivial-subtractive-ideal-Commutative-Semiring :
    subtractive-ideal-Commutative-Semiring l1 A
  trivial-subtractive-ideal-Commutative-Semiring =
    trivial-subtractive-ideal-Semiring (semiring-Commutative-Semiring A)
```

### Any ideal contained in a trivial ideal is trivial

```agda
module _
  {l1 l2 l3 : Level} (A : Commutative-Semiring l1)
  (I : ideal-Commutative-Semiring l2 A) (J : ideal-Commutative-Semiring l3 A)
  where

  is-trivial-leq-ideal-Commutative-Semiring :
    is-trivial-ideal-Commutative-Semiring A J →
    leq-ideal-Commutative-Semiring A I J →
    is-trivial-ideal-Commutative-Semiring A I
  is-trivial-leq-ideal-Commutative-Semiring =
    is-trivial-leq-ideal-Semiring (semiring-Commutative-Semiring A) I J
```

### Any trivial ideal is contained in any other ideal

```agda
module _
  {l1 l2 l3 : Level} (A : Commutative-Semiring l1)
  (I : ideal-Commutative-Semiring l2 A) (J : ideal-Commutative-Semiring l3 A)
  where

  leq-is-trivial-ideal-Commutative-Semiring :
    is-trivial-ideal-Commutative-Semiring A I →
    leq-ideal-Commutative-Semiring A I J
  leq-is-trivial-ideal-Commutative-Semiring =
    leq-is-trivial-ideal-Semiring (semiring-Commutative-Semiring A) I J
```
