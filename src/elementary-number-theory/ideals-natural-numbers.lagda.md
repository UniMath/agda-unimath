# Ideals of natural numbers

```agda
module elementary-number-theory.ideals-natural-numbers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.monoid-of-natural-numbers-with-addition
open import elementary-number-theory.semiring-of-natural-numbers
open import elementary-number-theory.subsets-natural-numbers
open import elementary-number-theory.natural-numbers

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

open import ring-theory.ideals-semirings
```

</details>

## Idea

An {{#concept "ideal" Disambiguation="of natural numbers" Agda=ideal-ℕ}}
(resp. a
{{#concept "left ideal" Disambiguation="of natural numbers" Agda=left-ideal-ℕ}}/{{#concept "right ideal" Disambiguation="of natural numbers" Agda=right-ideal-ℕ}})
of [natural numbers](elementary-number-theory.natural-numbers.md) is an additive submodule of `ℕ`
that is closed under [multiplication](elementary-number-theory.multiplication-natural-numbers.md) (from the left/right).

## Definitions

### Ideals of natural numbers

```agda
module _
  {l1 : Level} (P : subset-ℕ l1)
  where
  
  is-ideal-subset-ℕ :
    UU l1
  is-ideal-subset-ℕ =
    is-ideal-subset-Semiring ℕ-Semiring P

  is-prop-is-ideal-subset-ℕ :
    is-prop is-ideal-subset-ℕ
  is-prop-is-ideal-subset-ℕ =
    is-prop-is-ideal-subset-Semiring ℕ-Semiring P

  is-ideal-prop-subset-ℕ :
    Prop l1
  is-ideal-prop-subset-ℕ =
    is-ideal-prop-subset-Semiring ℕ-Semiring P

ideal-ℕ :
  (l : Level) → UU (lsuc l)
ideal-ℕ l =
  ideal-Semiring l ℕ-Semiring

module _
  {l1 : Level} (I : ideal-ℕ l1)
  where

  subset-ideal-ℕ :
    subset-ℕ l1
  subset-ideal-ℕ =
    subset-ideal-Semiring ℕ-Semiring I

  is-ideal-ideal-ℕ :
    is-ideal-subset-ℕ subset-ideal-ℕ
  is-ideal-ideal-ℕ =
    is-ideal-ideal-Semiring ℕ-Semiring I

  is-in-ideal-ℕ :
    ℕ → UU l1
  is-in-ideal-ℕ =
    is-in-ideal-Semiring ℕ-Semiring I

  is-prop-is-in-ideal-ℕ :
    (x : ℕ) → is-prop (is-in-ideal-ℕ x)
  is-prop-is-in-ideal-ℕ =
    is-prop-is-in-ideal-Semiring ℕ-Semiring I

  type-ideal-ℕ :
    UU l1
  type-ideal-ℕ =
    type-ideal-Semiring ℕ-Semiring I

  inclusion-ideal-ℕ :
    type-ideal-ℕ → ℕ
  inclusion-ideal-ℕ =
    inclusion-ideal-Semiring ℕ-Semiring I

  ap-inclusion-ideal-ℕ :
    (x y : type-ideal-ℕ) → x ＝ y →
    inclusion-ideal-ℕ x ＝ inclusion-ideal-ℕ y
  ap-inclusion-ideal-ℕ =
    ap-inclusion-ideal-Semiring ℕ-Semiring I

  is-in-subset-inclusion-ideal-ℕ :
    (x : type-ideal-ℕ) →
    is-in-ideal-ℕ (inclusion-ideal-ℕ x)
  is-in-subset-inclusion-ideal-ℕ =
    is-in-subset-inclusion-ideal-Semiring ℕ-Semiring I

  is-closed-under-eq-ideal-ℕ :
    {x y : ℕ} → is-in-ideal-ℕ x →
    (x ＝ y) → is-in-ideal-ℕ y
  is-closed-under-eq-ideal-ℕ =
    is-closed-under-eq-ideal-Semiring ℕ-Semiring I

  is-closed-under-eq-ideal-ℕ' :
    {x y : ℕ} → is-in-ideal-ℕ y →
    (x ＝ y) → is-in-ideal-ℕ x
  is-closed-under-eq-ideal-ℕ' =
    is-closed-under-eq-ideal-Semiring' ℕ-Semiring I

  is-additive-submonoid-ideal-ℕ :
    is-additive-submonoid-subset-ℕ subset-ideal-ℕ
  is-additive-submonoid-ideal-ℕ =
    is-additive-submonoid-ideal-Semiring ℕ-Semiring I

  additive-submonoid-ideal-ℕ :
    Submonoid l1 ℕ-Monoid
  additive-submonoid-ideal-ℕ =
    additive-submonoid-ideal-Semiring ℕ-Semiring I

  contains-zero-ideal-ℕ :
    is-in-ideal-ℕ 0
  contains-zero-ideal-ℕ =
    contains-zero-ideal-Semiring ℕ-Semiring I

  is-closed-under-addition-ideal-ℕ :
    is-closed-under-addition-subset-ℕ subset-ideal-ℕ
  is-closed-under-addition-ideal-ℕ =
    is-closed-under-addition-ideal-Semiring ℕ-Semiring I

  is-closed-under-two-sided-multiplication-ideal-ℕ :
    is-closed-under-two-sided-multiplication-subset-ℕ
      ( subset-ideal-ℕ)
  is-closed-under-two-sided-multiplication-ideal-ℕ {r} {s} =
    is-closed-under-two-sided-multiplication-ideal-Semiring ℕ-Semiring I {r} {s}
    
  is-closed-under-left-multiplication-ideal-ℕ :
    is-closed-under-left-multiplication-subset-ℕ subset-ideal-ℕ
  is-closed-under-left-multiplication-ideal-ℕ {r} {s} =
    is-closed-under-left-multiplication-ideal-Semiring ℕ-Semiring I {r} {s}

  is-closed-under-right-multiplication-ideal-ℕ :
    is-closed-under-right-multiplication-subset-ℕ
      subset-ideal-ℕ
  is-closed-under-right-multiplication-ideal-ℕ =
    is-closed-under-right-multiplication-ideal-Semiring ℕ-Semiring I

  is-closed-under-multiplication-ideal-ℕ :
    is-closed-under-multiplication-subset-ℕ subset-ideal-ℕ
  is-closed-under-multiplication-ideal-ℕ =
    is-closed-under-multiplication-ideal-Semiring ℕ-Semiring I
```

## Properties

### Characterizing equality of ideals of natural numbers

```agda
module _
  {l1 l2 : Level} (I : ideal-ℕ l1)
  where

  has-same-elements-ideal-ℕ :
    (J : ideal-ℕ l2) → UU (l1 ⊔ l2)
  has-same-elements-ideal-ℕ =
    has-same-elements-ideal-Semiring ℕ-Semiring I

module _
  {l1 : Level} (I : ideal-ℕ l1)
  where

  refl-has-same-elements-ideal-ℕ :
    has-same-elements-ideal-ℕ I I
  refl-has-same-elements-ideal-ℕ =
    refl-has-same-elements-ideal-Semiring ℕ-Semiring I

  is-torsorial-has-same-elements-ideal-ℕ :
    is-torsorial (has-same-elements-ideal-ℕ I)
  is-torsorial-has-same-elements-ideal-ℕ =
    is-torsorial-has-same-elements-ideal-Semiring ℕ-Semiring I

  has-same-elements-eq-ideal-ℕ :
    (J : ideal-ℕ l1) →
    (I ＝ J) → has-same-elements-ideal-ℕ I J
  has-same-elements-eq-ideal-ℕ =
    has-same-elements-eq-ideal-Semiring ℕ-Semiring I

  is-equiv-has-same-elements-eq-ideal-ℕ :
    (J : ideal-ℕ l1) → is-equiv (has-same-elements-eq-ideal-ℕ J)
  is-equiv-has-same-elements-eq-ideal-ℕ =
    is-equiv-has-same-elements-eq-ideal-Semiring ℕ-Semiring I

  extensionality-ideal-ℕ :
    (J : ideal-ℕ l1) →
    (I ＝ J) ≃ has-same-elements-ideal-ℕ I J
  extensionality-ideal-ℕ =
    extensionality-ideal-Semiring ℕ-Semiring I

  eq-has-same-elements-ideal-ℕ :
    (J : ideal-ℕ l1) → has-same-elements-ideal-ℕ I J → I ＝ J
  eq-has-same-elements-ideal-ℕ =
    eq-has-same-elements-ideal-Semiring ℕ-Semiring I
```
