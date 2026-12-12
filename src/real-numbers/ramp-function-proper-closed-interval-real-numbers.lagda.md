# The ramp function over a proper closed interval in the real numbers

```agda
module real-numbers.ramp-function-proper-closed-interval-real-numbers where
```

<details><summary>Imports</summary>

```agda
open import foundation.dependent-pair-types
open import foundation.function-types
open import foundation.identity-types
open import foundation.universe-levels

open import metric-spaces.lipschitz-maps-metric-spaces
open import metric-spaces.metric-spaces
open import metric-spaces.short-maps-metric-spaces

open import real-numbers.clamp-function-closed-interval-real-numbers
open import real-numbers.dedekind-real-numbers
open import real-numbers.inequality-real-numbers
open import real-numbers.metric-space-of-real-numbers
open import real-numbers.proper-closed-intervals-real-numbers
open import real-numbers.rational-real-numbers
open import real-numbers.similarity-real-numbers
open import real-numbers.strict-inequality-real-numbers
open import real-numbers.unit-closed-interval-real-numbers
open import real-numbers.unit-linear-interpolation-proper-closed-intervals-real-numbers
```

</details>

## Idea

The
{{#concept "ramp function" Disambiguation="over a proper closed interval of real numbers" Agda=ramp-proper-closed-inrerval-ℝ}}
over a
[proper closed interval](real-numbers.proper-closed-intervals-real-numbers.md)
of [real numbers](real-numbers.dedekind-real-numbers.md) `[a, b]` is the
function

```text
  ramp-[a,b] : ℝ → [0,1]
  ramp-[a,b] = clamp-[0,1] ∘ inv-lerp-[a,b]
```

where `inv-lerp-[a,b]` is the inverse
[uniit linear interpolation](real-numbers.unit-linear-interpolation-proper-closed-intervals-real-numbers.md)
on `[a,b]`:

```text
  inv-lerp-[a,b] : x ↦ (x - a)/(b - a)
```

The ramp function over an interval is
[Lipschitz](metric-spaces.lipschitz-maps-metric-spaces.md) and for any `x ∈ ℝ`,

- if `x ≤ a` then `ramp-[a,b] x ＝ 0`;
- if `b ≤ x` then `ramp-[a,b] x ＝ 1`;

## Definition

### The ramp function over a proper closed interval of real numbers

```agda
module _
  {l1 l2 l : Level}
  (I@(a , b , a<b) : proper-closed-interval-ℝ l1 l2)
  (x : ℝ l)
  where

  ramp-proper-closed-interval-ℝ : type-unit-interval-ℝ (l1 ⊔ l2 ⊔ l)
  ramp-proper-closed-interval-ℝ =
    clamp-closed-interval-ℝ
      ( unit-closed-interval-ℝ)
      ( real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ
        ( l)
        ( I)
        ( x))

  map-ramp-proper-closed-interval-ℝ : ℝ (l1 ⊔ l2 ⊔ l)
  map-ramp-proper-closed-interval-ℝ =
    pr1 ramp-proper-closed-interval-ℝ

  abstract
    lower-bound-map-ramp-proper-closed-interval-ℝ :
      leq-ℝ zero-ℝ map-ramp-proper-closed-interval-ℝ
    lower-bound-map-ramp-proper-closed-interval-ℝ =
      pr1 (pr2 ramp-proper-closed-interval-ℝ)

    upper-bound-map-ramp-proper-closed-interval-ℝ :
      leq-ℝ map-ramp-proper-closed-interval-ℝ one-ℝ
    upper-bound-map-ramp-proper-closed-interval-ℝ =
      pr2 (pr2 ramp-proper-closed-interval-ℝ)
```

## Properties

### The ramp function over a proper closed interval is Lipschitz

```agda
module _
  {l1 l2 l : Level}
  (I : proper-closed-interval-ℝ l1 l2)
  where

  is-lipschitz-map-ramp-proper-closed-interval-ℝ :
    is-lipschitz-map-Metric-Space
      ( metric-space-ℝ l)
      ( metric-space-ℝ (l1 ⊔ l2 ⊔ l))
      ( map-ramp-proper-closed-interval-ℝ I)
  is-lipschitz-map-ramp-proper-closed-interval-ℝ =
    is-lipschitz-map-comp-Metric-Space
      ( metric-space-ℝ l)
      ( metric-space-ℝ (l1 ⊔ l2 ⊔ l))
      ( metric-space-ℝ (l1 ⊔ l2 ⊔ l))
      ( map-clamp-closed-interval-ℝ unit-closed-interval-ℝ)
      ( real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ l I)
      ( is-lipschitz-is-short-map-Metric-Space
        ( metric-space-ℝ (l1 ⊔ l2 ⊔ l))
        ( metric-space-ℝ (l1 ⊔ l2 ⊔ l))
        ( map-clamp-closed-interval-ℝ unit-closed-interval-ℝ)
        ( is-short-map-clamp-closed-interval-ℝ unit-closed-interval-ℝ))
      ( is-lipschitz-real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ
        ( I))
```

### The ramp function over `[a,b]` is `0` on `(-∞,a]` and `1` on `[b,+∞)`

```agda
module _
  {l1 l2 l : Level}
  (I@(a , b , a<b) : proper-closed-interval-ℝ l1 l2)
  (x : ℝ l)
  where

  sim-ramp-leq-lower-bound-closed-interval-ℝ :
    leq-ℝ x a →
    sim-ℝ
      ( map-ramp-proper-closed-interval-ℝ I x)
      ( zero-ℝ)
  sim-ramp-leq-lower-bound-closed-interval-ℝ x≤a =
    sim-clamp-leq-lower-bound-closed-interval-ℝ
      ( unit-closed-interval-ℝ)
      ( real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ l I x)
      ( preserves-leq-right-sim-ℝ
        ( sim-lower-bound-real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ
          ( l)
          ( I))
        ( preserves-leq-real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ
          ( I)
          ( x)
          ( a)
          ( x≤a)))

  sim-ramp-leq-upper-bound-closed-interval-ℝ :
    leq-ℝ b x →
    sim-ℝ
      ( map-ramp-proper-closed-interval-ℝ I x)
      ( one-ℝ)
  sim-ramp-leq-upper-bound-closed-interval-ℝ b≤x =
    sim-clamp-leq-upper-bound-closed-interval-ℝ
      ( unit-closed-interval-ℝ)
      ( real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ l I x)
      ( preserves-leq-left-sim-ℝ
        ( sim-upper-bound-real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ
          ( l)
          ( I))
        ( preserves-leq-real-map-inv-unit-linear-interpolation-proper-closed-interval-ℝ
          ( I)
          ( b)
          ( x)
          ( b≤x)))
```
