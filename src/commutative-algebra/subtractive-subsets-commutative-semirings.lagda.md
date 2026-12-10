# Subtractive subsets of commutative semirings

```agda
module commutative-algebra.subtractive-subsets-commutative-semirings where
```

<details><summary>Imports</summary>

```agda
open import commutative-algebra.commutative-semirings
open import commutative-algebra.subsets-commutative-semirings

open import foundation.dependent-pair-types
open import foundation.iterated-dependent-product-types
open import foundation.propositions
open import foundation.subtypes
open import foundation.telescopes
open import foundation.universe-levels

open import ring-theory.subtractive-subsets-semirings
```

</details>

## Idea

A [subset](commutative-algebra.subsets-commutative-semirings.md) `S` of a [commutative semiring](commutative-algebra.commutative-semirings.md) `R` is said to be
{{#concept "subtractive" Disambiguation="subset of a commutative semiring" Agda=is-subtractive-subset-Commutative-Semiring}}
if for any `x y ∈ R` we have

```text
  x ∈ S ⇒ x + y ∈ S ⇒ y ∈ S.
```

## Definitions

### The predicate of being a subtractive subset

```agda
module _
  {l1 l2 : Level} (R : Commutative-Semiring l1)
  (I : subset-Commutative-Semiring l2 R)
  where

  is-subtractive-subset-Commutative-Semiring :
    UU (l1 ⊔ l2)
  is-subtractive-subset-Commutative-Semiring =
    is-subtractive-subset-Semiring (semiring-Commutative-Semiring R) I

  is-prop-is-subtractive-subset-Commutative-Semiring :
    is-prop is-subtractive-subset-Commutative-Semiring
  is-prop-is-subtractive-subset-Commutative-Semiring =
    is-prop-is-subtractive-subset-Semiring (semiring-Commutative-Semiring R) I

  is-subtractive-prop-subset-Commutative-Semiring :
    Prop (l1 ⊔ l2)
  is-subtractive-prop-subset-Commutative-Semiring =
    is-subtractive-prop-subset-Semiring (semiring-Commutative-Semiring R) I
```
