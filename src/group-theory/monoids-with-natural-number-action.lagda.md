# Monoids with two-sided ℕ-action

```agda
module group-theory.monoids-with-natural-number-action where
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
open import foundation.identity-types
open import foundation.sets
open import foundation.universe-levels

open import group-theory.monoids

open import ring-theory.semirings
open import ring-theory.monoids-with-semiring-action
```

</details>

## Idea

A {{#concept "monoid with a two-sided $ℕ$-action" Agda=Monoid-With-ℕ-Action}}
from the [semiring of natural numbers](elementary-number-theory.semiring-of-natural-numbers.md) $ℕ$ consists of a [monoid](group-theory.monoids.md) $M$ and a binary operation $\mu : ℕ \to M \to ℕ \to M$ satisfying the axioms of a semiring action:

1. The action distributes from the over monoid multiplication:
   $$
     r(xy)s = (rxs)(rys).
   $$
2. The action distributes from the right over addition of natural numbers:
   $$
     (r+s)xu = (rxu)(sxu).
   $$
3. The action distributes from the left over addition of natural numbers:
   $$
     rx(u+v) = (rxu)(rxv).
   $$
4. Associativity of the action
   $$
     (sr)x(uv) = s(rxu)v.
   $$
5. The natural number $1$ acts as the identity
   $$
     1x1 = x.
   $$
6. The unit element of the monoid absorbs any action
   $$
     r1u = 1.
   $$

## Definitions

### Two-sided ℕ-actions on monoids

```agda
module _
  {l1 : Level} (M : Monoid l1)
  where

  action-ℕ-Monoid :
    UU l1
  action-ℕ-Monoid =
    action-semiring-Monoid ℕ-Semiring M
```

### Monoids with ℕ-actions

```agda
Monoid-With-ℕ-Action :
  (l1 : Level) → UU (lsuc l1)
Monoid-With-ℕ-Action l1 =
  Monoid-With-Semiring-Action l1 ℕ-Semiring

module _
  {l1 : Level} (M : Monoid-With-ℕ-Action l1)
  where

  monoid-Monoid-With-ℕ-Action :
    Monoid l1
  monoid-Monoid-With-ℕ-Action =
    monoid-Monoid-With-Semiring-Action ℕ-Semiring M

  set-Monoid-With-ℕ-Action :
    Set l1
  set-Monoid-With-ℕ-Action =
    set-Monoid-With-Semiring-Action ℕ-Semiring M

  type-Monoid-With-ℕ-Action :
    UU l1
  type-Monoid-With-ℕ-Action =
    type-Monoid-With-Semiring-Action ℕ-Semiring M

  is-set-type-Monoid-With-ℕ-Action :
    is-set type-Monoid-With-ℕ-Action
  is-set-type-Monoid-With-ℕ-Action =
    is-set-type-Monoid-With-Semiring-Action ℕ-Semiring M

  mul-Monoid-With-ℕ-Action :
    (x y : type-Monoid-With-ℕ-Action) →
    type-Monoid-With-ℕ-Action
  mul-Monoid-With-ℕ-Action =
    mul-Monoid-With-Semiring-Action ℕ-Semiring M

  mul-Monoid-With-ℕ-Action' :
    (x y : type-Monoid-With-ℕ-Action) →
    type-Monoid-With-ℕ-Action
  mul-Monoid-With-ℕ-Action' =
    mul-Monoid-With-Semiring-Action' ℕ-Semiring M

  associative-mul-Monoid-With-ℕ-Action :
    (x y z : type-Monoid-With-ℕ-Action) →
    mul-Monoid-With-ℕ-Action (mul-Monoid-With-ℕ-Action x y) z ＝
    mul-Monoid-With-ℕ-Action x (mul-Monoid-With-ℕ-Action y z)
  associative-mul-Monoid-With-ℕ-Action =
    associative-mul-Monoid-With-Semiring-Action ℕ-Semiring M

  unit-Monoid-With-ℕ-Action :
    type-Monoid-With-ℕ-Action
  unit-Monoid-With-ℕ-Action =
    unit-Monoid-With-Semiring-Action ℕ-Semiring M

  is-unit-Monoid-With-ℕ-Action :
    type-Monoid-With-ℕ-Action → UU l1
  is-unit-Monoid-With-ℕ-Action =
    is-unit-Monoid-With-Semiring-Action ℕ-Semiring M

  left-unit-law-mul-Monoid-With-ℕ-Action :
    (x : type-Monoid-With-ℕ-Action) →
    mul-Monoid-With-ℕ-Action unit-Monoid-With-ℕ-Action x ＝ x
  left-unit-law-mul-Monoid-With-ℕ-Action =
    left-unit-law-mul-Monoid-With-Semiring-Action ℕ-Semiring M

  right-unit-law-mul-Monoid-With-ℕ-Action :
    (x : type-Monoid-With-ℕ-Action) →
    mul-Monoid-With-ℕ-Action x unit-Monoid-With-ℕ-Action ＝ x
  right-unit-law-mul-Monoid-With-ℕ-Action =
    right-unit-law-mul-Monoid-With-Semiring-Action ℕ-Semiring M

  action-Monoid-With-ℕ-Action :
    ℕ → type-Monoid-With-ℕ-Action → ℕ → type-Monoid-With-ℕ-Action
  action-Monoid-With-ℕ-Action =
    action-Monoid-With-Semiring-Action ℕ-Semiring M

  distributive-action-mul-Monoid-With-ℕ-Action :
    (r : ℕ) (x y : type-Monoid-With-ℕ-Action) (u : ℕ) →
    action-Monoid-With-ℕ-Action r (mul-Monoid-With-ℕ-Action x y) u ＝
    mul-Monoid-With-ℕ-Action
      ( action-Monoid-With-ℕ-Action r x u)
      ( action-Monoid-With-ℕ-Action r y u)
  distributive-action-mul-Monoid-With-ℕ-Action =
    distributive-action-mul-Monoid-With-Semiring-Action ℕ-Semiring M

  right-distributive-action-add-Monoid-With-ℕ-Action :
    (r s : ℕ) (x : type-Monoid-With-ℕ-Action) (u : ℕ) →
    action-Monoid-With-ℕ-Action (r +ℕ s) x u ＝
    mul-Monoid-With-ℕ-Action
      ( action-Monoid-With-ℕ-Action r x u)
      ( action-Monoid-With-ℕ-Action s x u)
  right-distributive-action-add-Monoid-With-ℕ-Action =
    right-distributive-action-add-Monoid-With-Semiring-Action ℕ-Semiring M

  left-distributive-action-add-Monoid-With-ℕ-Action :
    (r : ℕ) (x : type-Monoid-With-ℕ-Action) (u v : ℕ) →
    action-Monoid-With-ℕ-Action r x (u +ℕ v) ＝
    mul-Monoid-With-ℕ-Action
      ( action-Monoid-With-ℕ-Action r x u)
      ( action-Monoid-With-ℕ-Action r x v)
  left-distributive-action-add-Monoid-With-ℕ-Action =
    left-distributive-action-add-Monoid-With-Semiring-Action ℕ-Semiring M

  associative-action-Monoid-With-ℕ-Action :
    (s r : ℕ) (x : type-Monoid-With-ℕ-Action) (u v : ℕ) →
    action-Monoid-With-ℕ-Action (s *ℕ r) x (u *ℕ v) ＝
    action-Monoid-With-ℕ-Action s (action-Monoid-With-ℕ-Action r x u) v
  associative-action-Monoid-With-ℕ-Action =
    associative-action-Monoid-With-Semiring-Action ℕ-Semiring M

  unit-law-action-Monoid-With-ℕ-Action :
    (x : type-Monoid-With-ℕ-Action) →
    action-Monoid-With-ℕ-Action 1 x 1 ＝ x
  unit-law-action-Monoid-With-ℕ-Action =
    unit-law-action-Monoid-With-Semiring-Action ℕ-Semiring M

  absorption-law-action-Monoid-With-ℕ-Action :
    (r u : ℕ) →
    action-Monoid-With-ℕ-Action r (unit-Monoid-With-ℕ-Action) u ＝
    unit-Monoid-With-ℕ-Action
  absorption-law-action-Monoid-With-ℕ-Action =
    absorption-law-action-Monoid-With-Semiring-Action ℕ-Semiring M
```

## Properties

### The underlying additive monoid of the natural numbers is a monoid with a two-sided ℕ-action

```agda
two-sided-mul-ℕ :
  (r x u : ℕ) → ℕ
two-sided-mul-ℕ =
  two-sided-mul-Semiring ℕ-Semiring

distributive-two-sided-mul-ℕ :
  (r x y u : ℕ) →
  two-sided-mul-ℕ r (x +ℕ y) u ＝
  two-sided-mul-ℕ r x u +ℕ two-sided-mul-ℕ r y u
distributive-two-sided-mul-ℕ =
  distributive-two-sided-mul-Semiring ℕ-Semiring

right-distributive-two-sided-mul-ℕ :
  (r s x u : ℕ) →
  two-sided-mul-ℕ (r +ℕ s) x u ＝
  two-sided-mul-ℕ r x u +ℕ two-sided-mul-ℕ s x u
right-distributive-two-sided-mul-ℕ =
  right-distributive-two-sided-mul-Semiring ℕ-Semiring

left-distributive-two-sided-mul-ℕ :
  (r x u v : ℕ) →
  two-sided-mul-ℕ r x (u +ℕ v) ＝
  two-sided-mul-ℕ r x u +ℕ two-sided-mul-ℕ r x v
left-distributive-two-sided-mul-ℕ =
  left-distributive-two-sided-mul-Semiring ℕ-Semiring

associative-two-sided-mul-ℕ :
  (s r x u v : ℕ) →
  two-sided-mul-ℕ (s *ℕ r) x (u *ℕ v) ＝
  two-sided-mul-ℕ s (two-sided-mul-ℕ r x u) v
associative-two-sided-mul-ℕ =
  associative-two-sided-mul-Semiring ℕ-Semiring

unit-law-two-sided-mul-ℕ :
  (x : ℕ) → two-sided-mul-ℕ 1 x 1 ＝ x
unit-law-two-sided-mul-ℕ =
  unit-law-two-sided-mul-Semiring ℕ-Semiring

absorption-law-two-sided-mul-ℕ :
  (r u : ℕ) → two-sided-mul-ℕ r 0 u ＝ 0
absorption-law-two-sided-mul-ℕ =
  absorption-law-two-sided-mul-Semiring ℕ-Semiring

additive-monoid-with-semiring-action-ℕ :
  Monoid-With-ℕ-Action lzero
additive-monoid-with-semiring-action-ℕ =
  additive-monoid-with-semiring-action-Semiring ℕ-Semiring
```
