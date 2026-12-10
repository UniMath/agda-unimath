# Subsets of the natural numbers

```agda
module elementary-number-theory.subsets-natural-numbers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.addition-natural-numbers
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers
open import elementary-number-theory.semiring-of-natural-numbers

open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.dependent-products-propositions
open import foundation.identity-types
open import foundation.iterated-dependent-product-types
open import foundation.propositional-extensionality
open import foundation.propositions
open import foundation.sets
open import foundation.subtypes
open import foundation.telescopes
open import foundation.universe-levels

open import ring-theory.subsets-semirings
```

</details>

## Idea

A {{#concept "subset" Disambiguation="of the natural numbers" Agda=subset-ℕ}} of the type of [natural numbers](elementary-number-theory.natural-numbers.md) is a [subtype](foundation.subtypes.md) of `ℕ`.

In this file, we define some closure properties of subsets of natural numbers

## Definitions

### Subsets of ℕ

```agda
subset-ℕ :
  (l : Level) → UU (lsuc l)
subset-ℕ l = subtype l ℕ

is-set-subset-ℕ :
  (l : Level) → is-set (subset-ℕ l)
is-set-subset-ℕ l =
  is-set-subset-Semiring l ℕ-Semiring

module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-in-subset-ℕ : ℕ → UU l1
  is-in-subset-ℕ = is-in-subset-Semiring ℕ-Semiring S

  is-prop-is-in-subset-ℕ :
    (x : ℕ) → is-prop (is-in-subset-ℕ x)
  is-prop-is-in-subset-ℕ = is-prop-is-in-subset-Semiring ℕ-Semiring S

  type-subset-ℕ : UU l1
  type-subset-ℕ = type-subset-Semiring ℕ-Semiring S

  inclusion-subset-ℕ : type-subset-ℕ → ℕ
  inclusion-subset-ℕ = inclusion-subset-Semiring ℕ-Semiring S

  ap-inclusion-subset-ℕ :
    (x y : type-subset-ℕ) →
    x ＝ y → inclusion-subset-ℕ x ＝ inclusion-subset-ℕ y
  ap-inclusion-subset-ℕ = ap-inclusion-subset-Semiring ℕ-Semiring S

  is-in-subset-inclusion-subset-ℕ :
    (x : type-subset-ℕ) → is-in-subset-ℕ (inclusion-subset-ℕ x)
  is-in-subset-inclusion-subset-ℕ =
    is-in-subset-inclusion-subset-Semiring ℕ-Semiring S

  is-closed-under-eq-subset-ℕ :
    {x y : ℕ} → is-in-subset-ℕ x → (x ＝ y) → is-in-subset-ℕ y
  is-closed-under-eq-subset-ℕ =
    is-closed-under-eq-subset-Semiring ℕ-Semiring S

  is-closed-under-eq-subset-ℕ' :
    {x y : ℕ} → is-in-subset-ℕ y → (x ＝ y) → is-in-subset-ℕ x
  is-closed-under-eq-subset-ℕ' =
    is-closed-under-eq-subset-Semiring' ℕ-Semiring S
```

### The condition that a subset contains zero

This condition asserts that `0 ∈ S`.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  contains-zero-prop-subset-ℕ : Prop l1
  contains-zero-prop-subset-ℕ =
    contains-zero-prop-subset-Semiring ℕ-Semiring S

  contains-zero-subset-ℕ : UU l1
  contains-zero-subset-ℕ =
    contains-zero-subset-Semiring ℕ-Semiring S

  is-prop-contains-zero-subset-ℕ :
    is-prop contains-zero-subset-ℕ
  is-prop-contains-zero-subset-ℕ =
    is-prop-contains-zero-subset-Semiring ℕ-Semiring S
```

### The condition that a subset contains one

This condition asserts that `1 ∈ S`.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  contains-one-prop-subset-ℕ : Prop l1
  contains-one-prop-subset-ℕ =
    contains-one-prop-subset-Semiring ℕ-Semiring S

  contains-one-subset-ℕ : UU l1
  contains-one-subset-ℕ =
    contains-one-subset-Semiring ℕ-Semiring S

  is-prop-contains-one-subset-ℕ :
    is-prop contains-one-subset-ℕ
  is-prop-contains-one-subset-ℕ =
    is-prop-contains-one-subset-Semiring ℕ-Semiring S
```

### The condition that a subset is closed under addition

This condition asserts that for any `x y ∈ S` we have `x + y ∈ S`.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-addition-subset-ℕ : UU l1
  is-closed-under-addition-subset-ℕ =
    is-closed-under-addition-subset-Semiring ℕ-Semiring S

  is-prop-is-closed-under-addition-subset-ℕ :
    is-prop is-closed-under-addition-subset-ℕ
  is-prop-is-closed-under-addition-subset-ℕ =
    is-prop-is-closed-under-addition-subset-Semiring ℕ-Semiring S

  is-closed-under-addition-prop-subset-ℕ : Prop l1
  is-closed-under-addition-prop-subset-ℕ =
    is-closed-under-addition-prop-subset-Semiring ℕ-Semiring S
```

### The condition that a subset is closed under multiplication

This condition asserts that for any `x y ∈ S` we have `xy ∈ S`.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-multiplication-subset-ℕ : UU l1
  is-closed-under-multiplication-subset-ℕ =
    is-closed-under-multiplication-subset-Semiring ℕ-Semiring S

  is-prop-is-closed-under-multiplication-subset-ℕ :
    is-prop is-closed-under-multiplication-subset-ℕ
  is-prop-is-closed-under-multiplication-subset-ℕ =
    is-prop-is-closed-under-multiplication-subset-Semiring ℕ-Semiring S

  is-closed-under-multiplication-prop-subset-ℕ : Prop l1
  is-closed-under-multiplication-prop-subset-ℕ =
    is-closed-under-multiplication-prop-subset-Semiring ℕ-Semiring S
```

### The condition that a subset is closed under multiplication from the left by an arbitrary element

This condition asserts that for any `r x : R`, if `x ∈ S` then `rx ∈ S`.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-left-multiplication-subset-ℕ : UU l1
  is-closed-under-left-multiplication-subset-ℕ =
    is-closed-under-left-multiplication-subset-Semiring ℕ-Semiring S

  is-prop-is-closed-under-left-multiplication-subset-ℕ :
    is-prop is-closed-under-left-multiplication-subset-ℕ
  is-prop-is-closed-under-left-multiplication-subset-ℕ =
    is-prop-is-closed-under-left-multiplication-subset-Semiring ℕ-Semiring S

  is-closed-under-left-multiplication-prop-subset-ℕ : Prop l1
  is-closed-under-left-multiplication-prop-subset-ℕ =
    is-closed-under-left-multiplication-prop-subset-Semiring ℕ-Semiring S
```

### The condition that a subset is closed under multiplication from the right by an arbitrary element

This condition asserts that for any `x r : R`, if `x ∈ S` then `xr ∈ S`.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-right-multiplication-subset-ℕ : UU l1
  is-closed-under-right-multiplication-subset-ℕ =
    is-closed-under-right-multiplication-subset-Semiring ℕ-Semiring S

  is-prop-is-closed-under-right-multiplication-subset-ℕ :
    is-prop is-closed-under-right-multiplication-subset-ℕ
  is-prop-is-closed-under-right-multiplication-subset-ℕ =
    is-prop-is-closed-under-right-multiplication-subset-Semiring ℕ-Semiring S

  is-closed-under-right-multiplication-prop-subset-ℕ : Prop l1
  is-closed-under-right-multiplication-prop-subset-ℕ =
    is-closed-under-right-multiplication-prop-subset-Semiring ℕ-Semiring S
```

### The condition that a subset is closed under two-sided multiplication arbitrary elements

This condition asserts that for any `r x u : R`, if `x ∈ S` then `(rx)u ∈ S`.

The operation `r x u ↦ (rx)u` is the standard form of two-sided multiplication in `R`, which gives the semiring `R` the structure of an (additive) [monoid with `R`-action](ring-theory.monoids-with-semiring-action.md).

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-two-sided-multiplication-subset-ℕ : UU l1
  is-closed-under-two-sided-multiplication-subset-ℕ =
    is-closed-under-two-sided-multiplication-subset-Semiring ℕ-Semiring S

  is-prop-is-closed-under-two-sided-multiplication-subset-ℕ :
    is-prop is-closed-under-two-sided-multiplication-subset-ℕ
  is-prop-is-closed-under-two-sided-multiplication-subset-ℕ =
    is-prop-is-closed-under-two-sided-multiplication-subset-Semiring
      ( ℕ-Semiring)
      ( S)

  is-closed-under-two-sided-multiplication-prop-subset-ℕ : Prop l1
  is-closed-under-two-sided-multiplication-prop-subset-ℕ =
    is-closed-under-two-sided-multiplication-prop-subset-Semiring ℕ-Semiring S
```

### The condition that a subset of a semiring is an additive submonoid

This condition asserts that the subset contains `0` and is closed under addition.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-additive-submonoid-subset-ℕ : UU l1
  is-additive-submonoid-subset-ℕ =
    is-additive-submonoid-subset-Semiring ℕ-Semiring S

  is-prop-is-additive-submonoid-subset-ℕ :
    is-prop is-additive-submonoid-subset-ℕ
  is-prop-is-additive-submonoid-subset-ℕ =
    is-prop-is-additive-submonoid-subset-Semiring ℕ-Semiring S

  is-additive-submonoid-prop-subset-ℕ : Prop l1
  is-additive-submonoid-prop-subset-ℕ =
    is-additive-submonoid-prop-subset-Semiring ℕ-Semiring S
```

### The condition that a subset of a semiring is an multiplicative submonoid

This condition asserts that the subset contains `1` and is closed under multiplication.

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-multiplicative-submonoid-subset-ℕ : UU l1
  is-multiplicative-submonoid-subset-ℕ =
    is-multiplicative-submonoid-subset-Semiring ℕ-Semiring S

  is-prop-is-multiplicative-submonoid-subset-ℕ :
    is-prop is-multiplicative-submonoid-subset-ℕ
  is-prop-is-multiplicative-submonoid-subset-ℕ =
    is-prop-is-multiplicative-submonoid-subset-Semiring ℕ-Semiring S

  is-multiplicative-submonoid-prop-subset-ℕ : Prop l1
  is-multiplicative-submonoid-prop-subset-ℕ =
    is-multiplicative-submonoid-prop-subset-Semiring ℕ-Semiring S
```

## Properties

### Any subset that is closed under two-sided multiplication is closed under left and right multiplication

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-left-multiplication-is-closed-under-two-sided-multiplication-subset-ℕ :
    is-closed-under-two-sided-multiplication-subset-ℕ S →
    is-closed-under-left-multiplication-subset-ℕ S
  is-closed-under-left-multiplication-is-closed-under-two-sided-multiplication-subset-ℕ =
    is-closed-under-left-multiplication-is-closed-under-two-sided-multiplication-subset-Semiring
      ( ℕ-Semiring)
      ( S)

  is-closed-under-right-multiplication-is-closed-under-two-sided-multiplication-subset-ℕ :
    is-closed-under-two-sided-multiplication-subset-ℕ S →
    is-closed-under-right-multiplication-subset-ℕ S
  is-closed-under-right-multiplication-is-closed-under-two-sided-multiplication-subset-ℕ =
    is-closed-under-right-multiplication-is-closed-under-two-sided-multiplication-subset-Semiring
      ( ℕ-Semiring)
      ( S)
```

### Any subset that is closed under left, right, or two-sided multiplication is closed under multiplication

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  is-closed-under-multiplication-is-closed-under-left-multiplication-subset-ℕ :
    is-closed-under-left-multiplication-subset-ℕ S →
    is-closed-under-multiplication-subset-ℕ S
  is-closed-under-multiplication-is-closed-under-left-multiplication-subset-ℕ =
    is-closed-under-multiplication-is-closed-under-left-multiplication-subset-Semiring
    ( ℕ-Semiring)
    ( S)

  is-closed-under-multiplication-is-closed-under-right-multiplication-subset-ℕ :
    is-closed-under-right-multiplication-subset-ℕ S →
    is-closed-under-multiplication-subset-ℕ S
  is-closed-under-multiplication-is-closed-under-right-multiplication-subset-ℕ =
    is-closed-under-multiplication-is-closed-under-right-multiplication-subset-Semiring
    ( ℕ-Semiring)
    ( S)

  is-closed-under-multiplication-is-closed-under-two-sided-multiplication-subset-ℕ :
    is-closed-under-two-sided-multiplication-subset-ℕ S →
    is-closed-under-multiplication-subset-ℕ S
  is-closed-under-multiplication-is-closed-under-two-sided-multiplication-subset-ℕ =
    is-closed-under-multiplication-is-closed-under-two-sided-multiplication-subset-Semiring
    ( ℕ-Semiring)
    ( S)
```
