# The equivalence between matrices and grids

```agda
module linear-algebra.equivalence-matrices-grids where
```

<details><summary>Imports</summary>

```agda
open import elementary-number-theory.natural-numbers

open import foundation.equivalences
open import foundation.universe-levels

open import linear-algebra.grids
open import linear-algebra.matrices

open import lists.equivalence-tuples-finite-sequences
open import lists.finite-sequences
open import lists.functoriality-finite-sequences
open import lists.functoriality-tuples
open import lists.functoriality-tuples-finite-sequences
open import lists.tuples
```

</details>

## Idea

For any type `A` and `m n : ℕ`, `m × n` [matrices](linear-algebra.matrices.md)
are [equivalent](foundation.equivalences.md) to `m × n`
[grids](linear-algebra.grids.md).

## Definition

```agda
module _
  {l : Level}
  {A : UU l}
  (m n : ℕ)
  where

  equiv-matrix-grid :
    matrix A m n ≃ grid A m n
  equiv-matrix-grid =
    compute-tuple m ∘e equiv-fin-sequence m (compute-tuple n)

  compute-grid :
    grid A m n → matrix A m n
  compute-grid = map-inv-equiv equiv-matrix-grid
```
