# The poset of ideals of natural numbers

```agda
module elementary-number-theory.poset-of-ideals-natural-numbers where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.ideals-natural-numbers
open import elementary-number-theory.natural-numbers
open import elementary-number-theory.semiring-of-natural-numbers

open import foundation.binary-relations
open import foundation.dependent-pair-types
open import foundation.identity-types
open import foundation.powersets
open import foundation.propositions
open import foundation.subtypes
open import foundation.universe-levels

open import order-theory.large-posets
open import order-theory.large-preorders
open import order-theory.order-preserving-maps-large-posets
open import order-theory.order-preserving-maps-large-preorders
open import order-theory.similarity-of-elements-large-posets

open import ring-theory.poset-of-ideals-semirings
```

</details>

## Idea

The [ideals](elementary-number-theory.ideals-natural-numbers.md) of
[natural numbers](elementary-number-theory.natural-numbers.md) form a [large poset](order-theory.large-posets.md)
ordered by inclusion.

## Definition

### The inclusion relation on ideals of natural numbers

```agda
leq-prop-ideal-ℕ :
  {l1 l2 : Level} → ideal-ℕ l1 → ideal-ℕ l2 → Prop (l1 ⊔ l2)
leq-prop-ideal-ℕ =
  leq-prop-ideal-Semiring ℕ-Semiring
                              
leq-ideal-ℕ :
  {l1 l2 : Level} → ideal-ℕ l1 → ideal-ℕ l2 → UU (l1 ⊔ l2)
leq-ideal-ℕ =
  leq-ideal-Semiring ℕ-Semiring

is-prop-leq-ideal-ℕ :
  {l1 l2 : Level}
  (I : ideal-ℕ l1) (J : ideal-ℕ l2) →
  is-prop (leq-ideal-ℕ I J)
is-prop-leq-ideal-ℕ =
  is-prop-leq-ideal-Semiring ℕ-Semiring

refl-leq-ideal-ℕ :
  {l1 : Level} → is-reflexive (leq-ideal-ℕ {l1})
refl-leq-ideal-ℕ =
  refl-leq-ideal-Semiring ℕ-Semiring

transitive-leq-ideal-ℕ :
  {l1 l2 l3 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) (K : ideal-ℕ l3) →
  leq-ideal-ℕ J K → leq-ideal-ℕ I J → leq-ideal-ℕ I K
transitive-leq-ideal-ℕ =
  transitive-leq-ideal-Semiring ℕ-Semiring

antisymmetric-leq-ideal-ℕ :
  {l1 : Level} → is-antisymmetric (leq-ideal-ℕ {l1})
antisymmetric-leq-ideal-ℕ =
  antisymmetric-leq-ideal-Semiring ℕ-Semiring
```

### The large poset of ideals

```agda
ideal-ℕ-Large-Preorder :
  Large-Preorder (λ l → lsuc l) (λ l1 l2 → l1 ⊔ l2)
ideal-ℕ-Large-Preorder =
  ideal-Semiring-Large-Preorder ℕ-Semiring

ideal-ℕ-Large-Poset :
  Large-Poset (λ l → lsuc l) (λ l1 l2 → l1 ⊔ l2)
ideal-ℕ-Large-Poset =
  ideal-Semiring-Large-Poset ℕ-Semiring
```

### The similarity relation on ideals in a semiring

```agda
sim-prop-ideal-ℕ :
  {l1 l2 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) → Prop (l1 ⊔ l2)
sim-prop-ideal-ℕ =
  sim-prop-ideal-Semiring ℕ-Semiring

sim-ideal-ℕ :
  {l1 l2 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) → UU (l1 ⊔ l2)
sim-ideal-ℕ =
  sim-ideal-Semiring ℕ-Semiring

is-prop-sim-ideal-ℕ :
  {l1 l2 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) → is-prop (sim-ideal-ℕ I J)
is-prop-sim-ideal-ℕ =
  is-prop-sim-ideal-Semiring ℕ-Semiring

eq-sim-ideal-ℕ :
  {l1 : Level} (I J : ideal-ℕ l1) → sim-ideal-ℕ I J → I ＝ J
eq-sim-ideal-ℕ =
  eq-sim-ideal-Semiring ℕ-Semiring

has-same-elements-sim-ideal-ℕ :
  {l1 l2 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) →
  sim-ideal-ℕ I J → has-same-elements-ideal-ℕ I J
has-same-elements-sim-ideal-ℕ =
  has-same-elements-sim-ideal-Semiring ℕ-Semiring

sim-has-same-elements-ideal-ℕ :
  {l1 l2 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) →
  has-same-elements-ideal-ℕ I J → sim-ideal-ℕ I J
sim-has-same-elements-ideal-ℕ =
  sim-has-same-elements-ideal-Semiring ℕ-Semiring
```

## Properties

### The forgetful function from ideals to subsets preserves inclusions

```agda
preserves-order-subset-ideal-ℕ :
  {l1 l2 : Level} (I : ideal-ℕ l1) (J : ideal-ℕ l2) →
  leq-ideal-ℕ I J → subset-ideal-ℕ I ⊆ subset-ideal-ℕ J
preserves-order-subset-ideal-ℕ =
  preserves-order-subset-ideal-Semiring ℕ-Semiring

subset-ideal-hom-large-poset-ℕ :
  hom-Large-Poset (λ l → l) (ideal-ℕ-Large-Poset) (powerset-Large-Poset ℕ)
subset-ideal-hom-large-poset-ℕ =
  subset-ideal-hom-large-poset-Semiring ℕ-Semiring
```
