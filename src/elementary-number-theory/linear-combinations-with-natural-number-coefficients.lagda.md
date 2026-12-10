# Linear combinations of natural numbers

```agda
module elementary-number-theory.linear-combinations-of-natural-numbers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.equality-natural-numbers
open import elementary-number-theory.monoid-of-natural-numbers-with-addition
open import elementary-number-theory.multiplication-natural-numbers
open import elementary-number-theory.natural-numbers
open import elementary-number-theory.semiring-of-natural-numbers
open import elementary-number-theory.subsets-natural-numbers

open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.cartesian-product-types
open import foundation.dependent-pair-types
open import foundation.fibers-of-maps
open import foundation.function-types
open import foundation.identity-types
open import foundation.images
open import foundation.propositional-truncations
open import foundation.propositions
open import foundation.raising-universe-levels-unit-type
open import foundation.sets
open import foundation.singleton-subtypes
open import foundation.unit-type
open import foundation.universe-levels

open import group-theory.monoids
open import group-theory.monoids-with-natural-number-action

open import ring-theory.monoids-with-semiring-action
open import ring-theory.semirings
open import ring-theory.subsets-semirings

open import lists.concatenation-lists
open import lists.functoriality-lists
open import lists.lists

open import ring-theory.linear-combinations-of-elements-semirings

open import structured-types.magmas
```

</details>

## Idea

Consider a type $A$. A {#concept "linear combination"}} of elements of $A$ is a [list](lists.lists.md) of pairs $(r,a,s)$ consisting natural numbers $r$ and $s$ and an element $a:A$.

Furthermore, if we are given an action $\mu : ℕ \to A \to ℕ \to M$ taking values in a [unital magma](structured-types.magmas.md) $(M,+,0)$, then we can evaluate a linear combination $((r_0,a_0,s_0),\ldots,(r_{n-1},a_{n-1},s_{n-1}))$ by defining

$$
  ev((r_0,a_0,s_0),\ldots,(r_{n-1},a_{n-1},s_{n-1})) :=
  \sum_{i=0}^{n-1} \mu(r_i,a_i,s_i).
$$

To be explicit, linear combinations of elements of a type $A$ have natural number coefficients on both sides.

## Definitions

### The type of linear combinations

```agda
module _
  {l1 : Level} (A : UU l1)
  where

  linear-combination-ℕ :
    UU l1
  linear-combination-ℕ =
    linear-combination-Semiring ℕ-Semiring A
```

### Multiplying linear combinations by a scalar from the left, from the right, and from both sides

```agda
module _
  {l1 : Level} {A : UU l1}
  where

  left-mul-linear-combination-ℕ :
    ℕ → linear-combination-ℕ A → linear-combination-ℕ A
  left-mul-linear-combination-ℕ =
    left-mul-linear-combination-Semiring ℕ-Semiring

  right-mul-linear-combination-ℕ :
    linear-combination-ℕ A → ℕ → linear-combination-ℕ A
  right-mul-linear-combination-ℕ =
    right-mul-linear-combination-Semiring ℕ-Semiring

  mul-linear-combination-ℕ :
    ℕ → linear-combination-ℕ A → ℕ → linear-combination-ℕ A
  mul-linear-combination-ℕ =
    mul-linear-combination-Semiring ℕ-Semiring
```

### Evaluating linear combinations of elements

```agda
module _
  {l1 l2 : Level} {A : UU l1}
  where

  ev-unital-magma-linear-combination-ℕ :
    (M : Unital-Magma l2) (μ : ℕ → A → ℕ → type-Unital-Magma M) →
    linear-combination-ℕ A → type-Unital-Magma M
  ev-unital-magma-linear-combination-ℕ =
    ev-unital-magma-linear-combination-Semiring ℕ-Semiring

  ev-monoid-linear-combination-ℕ :
    (M : Monoid l2) (μ : ℕ → A → ℕ → type-Monoid M) →
    linear-combination-ℕ A → type-Monoid M
  ev-monoid-linear-combination-ℕ =
    ev-monoid-linear-combination-Semiring ℕ-Semiring
```

### The predicate of being a linear combination

```agda
module _
  {l1 l2 : Level} {A : UU l1}
  where

  is-linear-combination-ℕ :
    (M : Unital-Magma l2) (μ : ℕ → A → ℕ → type-Unital-Magma M) →
    type-Unital-Magma M → UU (l1 ⊔ l2)
  is-linear-combination-ℕ =
    is-linear-combination-Semiring ℕ-Semiring

  is-linear-combination-monoid-ℕ :
    (M : Monoid l2) (μ : ℕ → A → ℕ → type-Monoid M) →
    type-Monoid M → UU (l1 ⊔ l2)
  is-linear-combination-monoid-ℕ =
    is-linear-combination-monoid-Semiring ℕ-Semiring
```

### The predicate of being a mere linear combination

```agda
module _
  {l1 l2 : Level} {A : UU l1} (M : Unital-Magma l2)
  (μ : ℕ → A → ℕ → type-Unital-Magma M)
  where

  is-mere-linear-combination-prop-ℕ :
    type-Unital-Magma M → Prop (l1 ⊔ l2)
  is-mere-linear-combination-prop-ℕ =
    is-mere-linear-combination-prop-Semiring ℕ-Semiring M μ

  is-mere-linear-combination-ℕ :
    type-Unital-Magma M → UU (l1 ⊔ l2)
  is-mere-linear-combination-ℕ =
    is-mere-linear-combination-Semiring ℕ-Semiring M μ

  is-prop-is-mere-linear-combination-ℕ :
    (x : type-Unital-Magma M) →
    is-prop (is-mere-linear-combination-ℕ x)
  is-prop-is-mere-linear-combination-ℕ =
    is-prop-is-mere-linear-combination-Semiring ℕ-Semiring M μ
```

### Linear combinations of elements of subsets of a semiring

```agda
module _
  {l1 : Level} (S : subset-ℕ l1)
  where

  linear-combination-subset-ℕ :
    UU l1
  linear-combination-subset-ℕ =
    linear-combination-subset-Semiring ℕ-Semiring S

  two-sided-scalar-multiplication-subset-ℕ :
    ℕ → type-subset-ℕ S → ℕ → ℕ
  two-sided-scalar-multiplication-subset-ℕ =
    two-sided-scalar-multiplication-subset-Semiring ℕ-Semiring S

  ev-linear-combination-subset-ℕ :
    linear-combination-subset-ℕ → ℕ
  ev-linear-combination-subset-ℕ =
    ev-linear-combination-subset-Semiring ℕ-Semiring S

  is-linear-combination-subset-ℕ :
    ℕ → UU l1
  is-linear-combination-subset-ℕ =
    is-linear-combination-subset-Semiring ℕ-Semiring S

  is-mere-linear-combination-prop-subset-ℕ :
    ℕ → Prop l1
  is-mere-linear-combination-prop-subset-ℕ =
    is-mere-linear-combination-prop-subset-Semiring ℕ-Semiring S

  is-mere-linear-combination-subset-ℕ :
    ℕ → UU l1
  is-mere-linear-combination-subset-ℕ  =
    is-mere-linear-combination-subset-Semiring ℕ-Semiring S
```

### Linear combinations of families of elements in a semiring

```agda
module _
  {l1 : Level} {I : UU l1} (a : I → ℕ)
  where

  linear-combination-family-of-elements-ℕ :
    UU l1
  linear-combination-family-of-elements-ℕ =
    linear-combination-family-of-elements-Semiring ℕ-Semiring a

  ev-linear-combination-family-of-elements-ℕ :
    linear-combination-family-of-elements-ℕ → ℕ
  ev-linear-combination-family-of-elements-ℕ =
    ev-linear-combination-family-of-elements-Semiring ℕ-Semiring a

  is-linear-combination-family-of-elements-ℕ :
    ℕ → UU l1
  is-linear-combination-family-of-elements-ℕ =
    is-linear-combination-family-of-elements-Semiring ℕ-Semiring a
```

### Linear combinations of a single element in a semiring

Even though left linear combinations and right linear combinations of a single element $a$ in a semiring $R$ can always be written in the form $(r,a)$ or $(a,r)$, resepectively, i.e., any element of the form $r_0a + \cdots + r_{n-1}a$ is equal to an element of the form $ra$ and similar for right linear combinations, the two-sided case is a bit different in that there might be semirings in which an element of the form

$$
  r_0as_0 + \cdots + r_{n-1}as_{n-1}
$$

is not equal to an element of the form $ras$, because the distributivity laws don't apply in this more general case.

```agda
module _
  (a : ℕ)
  where

  linear-combination-element-ℕ :
    UU lzero
  linear-combination-element-ℕ =
    linear-combination-element-Semiring ℕ-Semiring a

  ev-linear-combination-element-ℕ :
    linear-combination-element-ℕ → ℕ
  ev-linear-combination-element-ℕ =
    ev-linear-combination-element-Semiring ℕ-Semiring a

  is-linear-combination-element-ℕ :
    ℕ → UU lzero
  is-linear-combination-element-ℕ =
    is-linear-combination-element-Semiring ℕ-Semiring a
```

## Properties

### Given a left action of a semiring $R$ on a type $A$ with values in a monoid, the evaluation function preserves concatenation

We assume a monoid here, because we need associativity for the multiplicative operation of the monoid.

```agda
module _
  {l1 l2 : Level}
  {A : UU l1} (M : Monoid l2)
  (μ : ℕ → A → ℕ → type-Monoid M)
  where

  preserves-concat-ev-monoid-linear-combination-ℕ :
    (u v : linear-combination-ℕ A) →
    ev-monoid-linear-combination-ℕ M μ (concat-list u v) ＝
    mul-Monoid M
      ( ev-monoid-linear-combination-ℕ M μ u)
      ( ev-monoid-linear-combination-ℕ M μ v)
  preserves-concat-ev-monoid-linear-combination-ℕ =
    preserves-concat-ev-monoid-linear-combination-Semiring ℕ-Semiring M μ

  is-linear-combination-mul-monoid-ℕ :
    (x y : type-Monoid M) →
    is-linear-combination-monoid-ℕ M μ x →
    is-linear-combination-monoid-ℕ M μ y →
    is-linear-combination-monoid-ℕ M μ (mul-Monoid M x y)
  is-linear-combination-mul-monoid-ℕ =
    is-linear-combination-mul-monoid-Semiring ℕ-Semiring M μ
```

### Evaluation of linear combinations preserves scalar multiplication

```agda
module _
  {l1 l2 : Level} {A : UU l1} (M : Monoid-With-ℕ-Action l2)
  (μ : ℕ → A → ℕ → type-Monoid-With-ℕ-Action M)
  (α :
    (s r : ℕ) (a : A) (u v : ℕ) → μ (s *ℕ r) a (u *ℕ v) ＝
    action-Monoid-With-ℕ-Action M s (μ r a u) v)
  where

  preserves-mul-ev-linear-combination-ℕ :
    (r : ℕ) (x : linear-combination-ℕ A) (u : ℕ) →
    ev-monoid-linear-combination-ℕ
      ( monoid-Monoid-With-ℕ-Action M)
      ( μ)
      ( mul-linear-combination-ℕ r x u) ＝
    action-Monoid-With-ℕ-Action M
      ( r)
      ( ev-monoid-linear-combination-ℕ
        ( monoid-Monoid-With-ℕ-Action M)
        ( μ)
        ( x))
      ( u)
  preserves-mul-ev-linear-combination-ℕ =
    preserves-mul-ev-linear-combination-Semiring ℕ-Semiring M μ α

  is-linear-combination-action-ℕ :
    (r : ℕ) (x : type-Monoid-With-ℕ-Action M) (u : ℕ) →
    is-linear-combination-monoid-ℕ
      ( monoid-Monoid-With-ℕ-Action M)
      ( μ)
      ( x) →
    is-linear-combination-monoid-ℕ
      ( monoid-Monoid-With-ℕ-Action M)
      ( μ)
      ( action-Monoid-With-ℕ-Action M r x u)
  is-linear-combination-action-ℕ =
    is-linear-combination-action-Semiring ℕ-Semiring M μ α
```

### A linear combination of units in a monoid is the unit

```agda
module _
  {l1 : Level} (M : Monoid-With-ℕ-Action l1)
  where

  is-linear-combination-of-units-Monoid-With-ℕ-Action :
    (x : linear-combination-ℕ (type-Monoid-With-ℕ-Action M)) → UU l1
  is-linear-combination-of-units-Monoid-With-ℕ-Action =
    is-linear-combination-of-units-Monoid-With-Semiring-Action ℕ-Semiring M

  is-unit-ev-is-linear-combination-of-units-Monoid-With-ℕ-Action :
    (x : linear-combination-ℕ (type-Monoid-With-ℕ-Action M)) →
    is-linear-combination-of-units-Monoid-With-ℕ-Action x →
    is-unit-Monoid-With-ℕ-Action M
      ( ev-monoid-linear-combination-ℕ
        ( monoid-Monoid-With-ℕ-Action M)
        ( action-Monoid-With-ℕ-Action M)
        ( x))
  is-unit-ev-is-linear-combination-of-units-Monoid-With-ℕ-Action =
    is-unit-ev-is-linear-combination-of-units-Monoid-With-Semiring-Action
      ( ℕ-Semiring)
      ( M)
```

### A linear combination of zeroes in a semiring is zero

```agda
is-linear-combination-of-zeroes-ℕ :
  (x : linear-combination-ℕ ℕ) → UU lzero
is-linear-combination-of-zeroes-ℕ =
  is-linear-combination-of-zeroes-Semiring ℕ-Semiring

is-zero-ev-is-linear-combination-of-zeroes-ℕ :
  (x : linear-combination-ℕ ℕ) →
  is-linear-combination-of-zeroes-ℕ x →
  is-zero-ℕ (ev-monoid-linear-combination-ℕ ℕ-Monoid two-sided-mul-ℕ x)
is-zero-ev-is-linear-combination-of-zeroes-ℕ =
  is-zero-ev-is-linear-combination-of-zeroes-Semiring ℕ-Semiring
```

## See also

- [`functoriality-linear-combinations-of-elements-semirings`](ring-theory.functoriality-linear-combinations-of-elements-semrings.md)
