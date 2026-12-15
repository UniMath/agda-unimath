# Splittings of quasicoherently idempotent maps

```agda
module foundation.splittings-of-quasicoherently-idempotent-maps where
```

<details><summary>Imports</summary>

```agda
open import foundation.action-on-identifications-binary-functions
open import foundation.action-on-identifications-functions
open import foundation.dependent-pair-types
open import foundation.equivalences
open import foundation.fibers-of-maps
open import foundation.function-extensionality
open import foundation.functoriality-dependent-pair-types
open import foundation.homotopies
open import foundation.homotopy-algebra
open import foundation.homotopy-induction
open import foundation.idempotent-maps
open import foundation.identity-types
open import foundation.quasicoherently-idempotent-maps
open import foundation.retracts-of-types
open import foundation.split-idempotent-maps
open import foundation.transport-along-identifications
open import foundation.universe-levels
open import foundation.whiskering-homotopies-composition

open import foundation-core.coherently-invertible-maps
open import foundation-core.function-types
open import foundation-core.invertible-maps
open import foundation-core.retractions
```

</details>

## Idea

Every [retract](foundation.retracts-of-types.md) `(B , i , r , H)` of a type `A`
induces a
[quasicoherently idempotent map](foundation.quasicoherently-idempotent-maps.md)
`i ∘ r` on `A`, and every quasicoherently idempotent map on `A`
[splits](foundation.split-idempotent-maps.md), giving a retract of `A`. In
{{#cite Shu17}}, these constructions are called `uli` and `split`. Theorem 6.2
of {{#cite Shu17}} states that `split ∘ uli ＝ id`, i.e., that the type of
retracts of `A` is a retract of the type of quasicoherently idempotent maps on
`A`. We formalize this, as well as Theorem 7.1 of {{#cite Shu17}}: splitting a
quasicoherently idempotent map `(f , I , J)` and then taking the induced
idempotence witness of Lemma 3.3 gives back `I`. Finally, we formalize Corollary
6.4 of {{#cite Shu17}}: for every `f : A → A`, the type of witnesses that `f` is
split idempotent is a retract of the type of witnesses that `f` is
quasicoherently idempotent.

**Remark on the proof of Theorem 6.2.** Given the retract `R ≐ (B , i , r , H)`
and its splitting `S ≐ (B' , i' , r' , H')`, we construct an
[equivalence](foundation-core.equivalences.md) `g ≐ r' ∘ i : B ≃ B'` with
inverse `h ≐ r ∘ i'`, homotopies `i ~ i' ∘ g` and `r ~ h ∘ r'`, and a coherence.
Lemma 6.3 of {{#cite Shu17}} allows the homotopy `h ∘ g ~ id` of the equivalence
to be chosen freely; choosing it so that the coherence holds by construction,
and making the equivalence coherently invertible with this homotopy fixed, the
coherence is immediate. In particular, unlike the proof in {{#cite Shu17}}, this
proof does not need to compute the retracting homotopy `H'` of the splitting.
The construction works for any coherence `J` of the idempotence witness
`i ·l H ·r r`, not only the one given by `uli`, which is used for Corollary 6.4
below.

## Definitions

### The quasicoherently idempotent map induced by a retract

This is Lemma 3.6 of {{#cite Shu17}}, the map `uli`.

```agda
module _
  {l1 l2 : Level} {A : UU l1}
  where

  quasicoherently-idempotent-map-retracts :
    retracts l2 A → quasicoherently-idempotent-map A
  pr1 (quasicoherently-idempotent-map-retracts R) =
    inclusion-retracts R ∘ map-retraction-retracts R
  pr2 (quasicoherently-idempotent-map-retracts R) =
    is-quasicoherently-idempotent-inclusion-retraction
      ( inclusion-retracts R)
      ( map-retraction-retracts R)
      ( is-retraction-map-retraction-retracts R)

  is-idempotent-retracts :
    (R : retracts l2 A) →
    is-idempotent (inclusion-retracts R ∘ map-retraction-retracts R)
  is-idempotent-retracts R =
    is-idempotent-inclusion-retraction
      ( inclusion-retracts R)
      ( map-retraction-retracts R)
      ( is-retraction-map-retraction-retracts R)
```

### The retract given by splitting a quasicoherently idempotent map

This is Theorem 5.3 of {{#cite Shu17}}, the map `split`.

```agda
module _
  {l : Level} {A : UU l}
  where

  retracts-quasicoherently-idempotent-map :
    quasicoherently-idempotent-map A → retracts l A
  retracts-quasicoherently-idempotent-map =
    splitting-quasicoherently-idempotent-map
```

## Properties

### The retracting homotopy of a coherently invertible map obtained from an invertible map

Given an invertible map `(f , g , G , H)`, the equivalence obtained by first
making it coherently invertible has `H` as its retracting homotopy.

```agda
module _
  {l1 l2 : Level} {X : UU l1} {Y : UU l2} {f : X → Y}
  (K : is-invertible f)
  where

  equiv-is-coherently-invertible-is-invertible : X ≃ Y
  pr1 equiv-is-coherently-invertible-is-invertible = f
  pr2 equiv-is-coherently-invertible-is-invertible =
    is-equiv-is-coherently-invertible (is-coherently-invertible-is-invertible K)

  compute-is-retraction-map-inv-equiv-is-coherently-invertible-is-invertible :
    is-retraction-map-inv-equiv equiv-is-coherently-invertible-is-invertible ~
    is-retraction-map-inv-is-invertible K
  compute-is-retraction-map-inv-equiv-is-coherently-invertible-is-invertible
    x =
    ( ap
      ( λ q →
        ( inv (H (g (f x))) ∙ ap g q) ∙ H x)
      ( coh-is-coherently-invertible-is-invertible K x)) ∙
    ( ap
      ( λ q → (inv (H (g (f x))) ∙ q) ∙ H x)
      ( inv (ap-comp g f (H x)) ∙ inv (coh-htpy-id H x))) ∙
    ( ap (_∙ H x) (left-inv (H (g (f x))))) ∙
    ( left-unit)
    where
    g : Y → X
    g = map-inv-is-invertible K
    H : g ∘ f ~ id
    H = is-retraction-map-inv-is-invertible K
```

### Splitting is a retraction of the induced quasicoherently idempotent map

This is Theorem 6.2 of {{#cite Shu17}}.

```agda
module _
  {l : Level} {A : UU l} (R : retracts l A)
  (J :
    quasicoherence-is-idempotent
      ( inclusion-retracts R ∘ map-retraction-retracts R)
      ( is-idempotent-retracts R))
  where

  splitting-retracts : retracts l A
  splitting-retracts =
    splitting-is-quasicoherently-idempotent (is-idempotent-retracts R , J)

  map-equiv-splitting-retracts :
    type-retracts R → type-retracts splitting-retracts
  map-equiv-splitting-retracts =
    map-retraction-retracts splitting-retracts ∘ inclusion-retracts R

  map-inv-equiv-splitting-retracts :
    type-retracts splitting-retracts → type-retracts R
  map-inv-equiv-splitting-retracts =
    map-retraction-retracts R ∘ inclusion-retracts splitting-retracts

  is-section-map-inv-equiv-splitting-retracts :
    map-equiv-splitting-retracts ∘ map-inv-equiv-splitting-retracts ~ id
  is-section-map-inv-equiv-splitting-retracts z =
    ( is-retraction-map-retraction-retracts splitting-retracts
      ( map-retraction-retracts splitting-retracts
        ( inclusion-retracts splitting-retracts z))) ∙
    ( is-retraction-map-retraction-retracts splitting-retracts z)

  htpy-inclusion-splitting-retracts :
    inclusion-retracts R ~
    inclusion-retracts splitting-retracts ∘ map-equiv-splitting-retracts
  htpy-inclusion-splitting-retracts b =
    inv (ap (inclusion-retracts R) (is-retraction-map-retraction-retracts R b))

  htpy-map-retraction-splitting-retracts :
    map-retraction-retracts R ~
    ( map-inv-equiv-splitting-retracts ∘
      map-retraction-retracts splitting-retracts)
  htpy-map-retraction-splitting-retracts x =
    inv
      ( is-retraction-map-retraction-retracts R (map-retraction-retracts R x))

  htpy-comp-inclusion-retraction-splitting-retracts :
    (b : type-retracts R) →
    map-retraction-retracts R (inclusion-retracts R b) ＝
    map-inv-equiv-splitting-retracts (map-equiv-splitting-retracts b)
  htpy-comp-inclusion-retraction-splitting-retracts b =
    ( horizontal-concat-htpy
      ( htpy-map-retraction-splitting-retracts)
      ( htpy-inclusion-splitting-retracts)
      ( b)) ∙
    ( ap
      ( map-inv-equiv-splitting-retracts)
      ( is-retraction-map-retraction-retracts splitting-retracts
        ( map-equiv-splitting-retracts b)))

  is-retraction-map-inv-equiv-splitting-retracts :
    map-inv-equiv-splitting-retracts ∘ map-equiv-splitting-retracts ~ id
  is-retraction-map-inv-equiv-splitting-retracts b =
    ( inv (htpy-comp-inclusion-retraction-splitting-retracts b)) ∙
    ( is-retraction-map-retraction-retracts R b)

  is-invertible-map-equiv-splitting-retracts :
    is-invertible map-equiv-splitting-retracts
  is-invertible-map-equiv-splitting-retracts =
    ( map-inv-equiv-splitting-retracts ,
      is-section-map-inv-equiv-splitting-retracts ,
      is-retraction-map-inv-equiv-splitting-retracts)

  equiv-splitting-retracts : type-retracts R ≃ type-retracts splitting-retracts
  equiv-splitting-retracts =
    equiv-is-coherently-invertible-is-invertible
      ( is-invertible-map-equiv-splitting-retracts)

  coherence-htpy-retract-splitting-retracts :
    coherence-htpy-retract
      ( retract-retracts R)
      ( comp-retract
        ( retract-retracts splitting-retracts)
        ( retract-equiv equiv-splitting-retracts))
      ( htpy-inclusion-splitting-retracts)
      ( htpy-map-retraction-splitting-retracts)
  coherence-htpy-retract-splitting-retracts b =
    inv
      ( ( ap
          ( λ q →
            horizontal-concat-htpy
              ( htpy-map-retraction-splitting-retracts)
              ( htpy-inclusion-splitting-retracts)
              ( b) ∙
            ( ap
              ( map-inv-equiv-splitting-retracts)
              ( is-retraction-map-retraction-retracts splitting-retracts
                ( map-equiv-splitting-retracts b)) ∙
              q))
          ( compute-is-retraction-map-inv-equiv-is-coherently-invertible-is-invertible
            ( is-invertible-map-equiv-splitting-retracts)
            ( b))) ∙
        ( inv
          ( assoc
            ( horizontal-concat-htpy
              ( htpy-map-retraction-splitting-retracts)
              ( htpy-inclusion-splitting-retracts)
              ( b))
            ( ap
              ( map-inv-equiv-splitting-retracts)
              ( is-retraction-map-retraction-retracts splitting-retracts
                ( map-equiv-splitting-retracts b)))
            ( is-retraction-map-inv-equiv-splitting-retracts b))) ∙
        ( is-section-inv-concat
          ( htpy-comp-inclusion-retraction-splitting-retracts b)
          ( is-retraction-map-retraction-retracts R b)))

  equiv-retracts-splitting-retracts :
    equiv-retracts R splitting-retracts
  equiv-retracts-splitting-retracts =
    ( equiv-splitting-retracts ,
      htpy-inclusion-splitting-retracts ,
      htpy-map-retraction-splitting-retracts ,
      coherence-htpy-retract-splitting-retracts)

  eq-splitting-retracts : splitting-retracts ＝ R
  eq-splitting-retracts =
    inv
      ( eq-equiv-retracts R splitting-retracts
        ( equiv-retracts-splitting-retracts))

module _
  {l : Level} {A : UU l}
  where

  is-retraction-retracts-quasicoherently-idempotent-map :
    is-retraction
      ( quasicoherently-idempotent-map-retracts {l2 = l} {A = A})
      ( retracts-quasicoherently-idempotent-map)
  is-retraction-retracts-quasicoherently-idempotent-map R =
    eq-splitting-retracts R
      ( coh-quasicoherently-idempotent-map
        ( quasicoherently-idempotent-map-retracts R))

  retraction-quasicoherently-idempotent-map-retracts :
    retraction (quasicoherently-idempotent-map-retracts {l2 = l} {A = A})
  retraction-quasicoherently-idempotent-map-retracts =
    ( retracts-quasicoherently-idempotent-map ,
      is-retraction-retracts-quasicoherently-idempotent-map)

  retract-quasicoherently-idempotent-map-retracts :
    retracts l A retract-of quasicoherently-idempotent-map A
  retract-quasicoherently-idempotent-map-retracts =
    ( quasicoherently-idempotent-map-retracts ,
      retraction-quasicoherently-idempotent-map-retracts)
```

Since the type of [split idempotent maps](foundation.split-idempotent-maps.md)
on `A` is equivalent to the type of retracts of `A`, it follows that split
idempotent maps are a retract of quasicoherently idempotent maps.

```agda
module _
  {l : Level} {A : UU l}
  where

  retract-quasicoherently-idempotent-map-split-idempotent-map :
    split-idempotent-map l A retract-of quasicoherently-idempotent-map A
  retract-quasicoherently-idempotent-map-split-idempotent-map =
    comp-retract
      ( retract-quasicoherently-idempotent-map-retracts)
      ( retract-equiv compute-split-idempotent-map)
```

### Splitting preserves the idempotence witness

This is Theorem 7.1 of {{#cite Shu17}}: if we split a quasicoherently idempotent
map `(f , I , J)` and then consider the idempotence witness induced by the
splitting as in Lemma 3.3, we get back `I`.

```agda
module _
  {l : Level} {A : UU l} {f : A → A} (H : is-quasicoherently-idempotent f)
  where

  compute-is-idempotent-is-split-idempotent-is-quasicoherently-idempotent :
    is-idempotent-is-split-idempotent
      ( is-split-idempotent-is-quasicoherently-idempotent H) ~
    is-idempotent-is-quasicoherently-idempotent H
  compute-is-idempotent-is-split-idempotent-is-quasicoherently-idempotent x =
    ( right-unit) ∙
    ( compute-ap-inclusion-is-retraction-map-retraction-splitting-type-is-quasicoherently-idempotent
      ( H)
      ( map-retraction-splitting-type-is-quasicoherently-idempotent H x)) ∙
    ( ap (_∙ (I (f x) ∙ inv (inv (I x)))) (ap-inv f (I x))) ∙
    ( ap
      ( λ p → inv p ∙ (I (f x) ∙ inv (inv (I x))))
      ( coh-is-quasicoherently-idempotent H x)) ∙
    ( ap (λ p → inv (I (f x)) ∙ (I (f x) ∙ p)) (inv-inv (I x))) ∙
    ( is-retraction-inv-concat (I (f x)) (I x))
    where
    I : is-idempotent f
    I = is-idempotent-is-quasicoherently-idempotent H
```

### A coherence for homotopies to the identity

The following identity holds for any endomap `φ` with a homotopy `H : φ ~ id`;
it is proved by homotopy induction. Below, it is applied to `φ ≐ r ∘ i` for a
retract `(B , i , r , H)`.

```agda
module _
  {l : Level} {B : UU l}
  where

  htpy-coherence-htpy-id-splitting-retracts :
    (φ : B → B) (H : φ ~ id) → φ ∘ φ ~ id
  htpy-coherence-htpy-id-splitting-retracts φ H b =
    ( inv
      ( ( inv (ap φ (H b)) ∙ inv (H (φ (φ b)))) ∙
        ( ap φ (H (φ b))))) ∙
    ( H b)

  coherence-htpy-id-splitting-retracts :
    (φ : B → B) (H : φ ~ id) → UU l
  coherence-htpy-id-splitting-retracts φ H =
    (b : B) →
    ( inv (ap (φ ∘ φ) (H b)) ∙
      ( ap φ (htpy-coherence-htpy-id-splitting-retracts φ H b) ∙ H b)) ＝
    inv (inv (H b) ∙ inv (H (φ b)))

  abstract
    compute-coherence-htpy-id-splitting-retracts :
      (φ : B → B) (H : φ ~ id) → coherence-htpy-id-splitting-retracts φ H
    compute-coherence-htpy-id-splitting-retracts φ H =
      tr
        ( coherence-htpy-id-splitting-retracts φ)
        ( eq-htpy (inv-inv-htpy H))
        ( ind-htpy
          ( id)
          ( λ ψ K → coherence-htpy-id-splitting-retracts ψ (inv-htpy K))
          ( λ b → refl)
          ( inv-htpy H))
```

### Splitting is a fiberwise retraction

This is Corollary 6.4 of {{#cite Shu17}}: for any `f : A → A`, the type of
splittings of `f` is a retract of the type of quasicoherent idempotence
witnesses of `f`. Equivalently, the identification `split (uli R) ＝ R` of
Theorem 6.2 can be chosen to lie over `refl` in `A → A`.

We first show that for a retract `R ≐ (B , i , r , H)` of `A` and any coherence
`J` of the idempotence witness `I ≐ i ·l H ·r r` of `i ∘ r`, the splitting of
`(i ∘ r , I , J)` is equal to `(B , i , r , H , refl-htpy)` as a witness that
`i ∘ r` is split idempotent. We reuse the equivalence and the homotopies of the
proof of Theorem 6.2. The remaining coherence asks that the section homotopy `G`
of the equivalence `g : B ≃ B'`, which is only determined through the
half-adjoint coherence `G ·r g ~ g ·l ρ`, satisfies

```text
  ap i' (G (r' x)) ＝ inv (ap i (inv (H (r x))) ∙ inv (ap i (H (r (i (r x)))))).
```

This is the analogue of the computations (6.1) and (6.2) of {{#cite Shu17}}.
Using naturality of `G` along `H' (r' x) : g (r x) ＝ r' x`, it reduces to the
computation `ap i' (H' (r' x)) ＝ I x` from the proof of Theorem 7.1, and to the
above coherence for the homotopy `H : r ∘ i ~ id`.

```agda
module _
  {l1 l2 : Level} {A : UU l1} (R : retracts l2 A)
  where

  is-split-idempotent-retracts :
    is-split-idempotent l2 (inclusion-retracts R ∘ map-retraction-retracts R)
  is-split-idempotent-retracts =
    ( type-retracts R , retract-retracts R , refl-htpy)

module _
  {l : Level} {A : UU l} (R : retracts l A)
  (J :
    quasicoherence-is-idempotent
      ( inclusion-retracts R ∘ map-retraction-retracts R)
      ( is-idempotent-retracts R))
  where

  is-split-idempotent-splitting-retracts :
    is-split-idempotent l (inclusion-retracts R ∘ map-retraction-retracts R)
  is-split-idempotent-splitting-retracts =
    is-split-idempotent-is-quasicoherently-idempotent
      ( is-idempotent-retracts R , J)

  compute-ap-inclusion-is-retraction-splitting-retracts :
    (x : A) →
    ap
      ( inclusion-retracts (splitting-retracts R J))
      ( is-retraction-map-retraction-retracts
        ( splitting-retracts R J)
        ( map-retraction-retracts (splitting-retracts R J) x)) ＝
    is-idempotent-retracts R x
  compute-ap-inclusion-is-retraction-splitting-retracts x =
    ( inv right-unit) ∙
    ( compute-is-idempotent-is-split-idempotent-is-quasicoherently-idempotent
      ( is-idempotent-retracts R , J)
      ( x))

  compute-map-retraction-is-retraction-map-inv-equiv-splitting-retracts :
    (b : type-retracts R) →
    is-retraction-map-inv-equiv-splitting-retracts R J b ＝
    htpy-coherence-htpy-id-splitting-retracts
      ( map-retraction-retracts R ∘ inclusion-retracts R)
      ( is-retraction-map-retraction-retracts R)
      ( b)
  compute-map-retraction-is-retraction-map-inv-equiv-splitting-retracts b =
    ap
      ( λ t → inv t ∙ H b)
      ( ap-binary
        ( λ s t → (s ∙ inv (H (φ (φ b)))) ∙ t)
        ( ( ap-inv r (ap i (H b))) ∙
          ( ap inv (inv (ap-comp r i (H b)))))
        ( ( ap-comp r i' (H' (g b))) ∙
          ( ap
            ( ap r)
            ( compute-ap-inclusion-is-retraction-splitting-retracts (i b))) ∙
          ( inv (ap-comp r i (H (φ b))))))
    where
    i = inclusion-retracts R
    r = map-retraction-retracts R
    H = is-retraction-map-retraction-retracts R
    φ = r ∘ i
    i' = inclusion-retracts (splitting-retracts R J)
    H' = is-retraction-map-retraction-retracts (splitting-retracts R J)
    g = map-equiv-splitting-retracts R J

  compute-ap-inclusion-is-section-equiv-splitting-retracts :
    (x : A) →
    ap
      ( inclusion-retracts (splitting-retracts R J))
      ( is-section-map-section-map-equiv
        ( equiv-splitting-retracts R J)
        ( map-retraction-retracts (splitting-retracts R J) x)) ＝
    inv
      ( horizontal-concat-htpy
        ( htpy-inclusion-splitting-retracts R J)
        ( htpy-map-retraction-splitting-retracts R J)
        ( x))
  compute-ap-inclusion-is-section-equiv-splitting-retracts x =
    equational-reasoning
      ap i' (G (r' x))
      ＝ inv (ap (i' ∘ (g ∘ h)) p) ∙ (ap i' (G (g b)) ∙ ap i' p)
        by
        left-transpose-eq-concat
          ( ap (i' ∘ (g ∘ h)) p)
          ( ap i' (G (r' x)))
          ( ap i' (G (g b)) ∙ ap i' p)
          ( inv (nat-htpy (i' ·l G) p))
      ＝ inv (ap (f ∘ f) (ap i' p)) ∙ (ap (i ∘ φ) (ρ b) ∙ ap i' p)
        by
        ap-binary
          ( λ s t → inv s ∙ (t ∙ ap i' p))
          ( ap-comp (f ∘ f) i' p)
          ( ap (ap i') (coh b) ∙ inv (ap-comp i' g (ρ b)))
      ＝ inv (ap (f ∘ f) (ap i P)) ∙ (ap (i ∘ φ) (ρ b) ∙ ap i P)
        by
        ap
          ( λ t → inv (ap (f ∘ f) t) ∙ (ap (i ∘ φ) (ρ b) ∙ t))
          ( compute-ap-inclusion-is-retraction-splitting-retracts x)
      ＝ inv (ap i (ap (φ ∘ φ) P)) ∙ (ap i (ap φ ρ') ∙ ap i P)
        by
        ap-binary
          ( λ s t → inv s ∙ (t ∙ ap i P))
          ( inv (ap-comp (f ∘ f) i P) ∙ ap-comp i (φ ∘ φ) P)
          ( ( ap-comp i φ (ρ b)) ∙
            ( ap
              ( ap i ∘ ap φ)
              ( compute-map-retraction-is-retraction-map-inv-equiv-splitting-retracts
                ( b))))
      ＝ ap i (inv (ap (φ ∘ φ) P) ∙ (ap φ ρ' ∙ P))
        by
        inv
          ( ( ap-concat i (inv (ap (φ ∘ φ) P)) (ap φ ρ' ∙ P)) ∙
            ( ap-binary (_∙_)
              ( ap-inv i (ap (φ ∘ φ) P))
              ( ap-concat i (ap φ ρ') P)))
      ＝ ap i (inv (inv P ∙ inv Q))
        by ap (ap i) (compute-coherence-htpy-id-splitting-retracts φ H b)
      ＝ inv (ap i (inv P) ∙ inv (ap i Q))
        by
        ( ap-inv i (inv P ∙ inv Q)) ∙
        ( ap
          ( inv)
          ( ( ap-concat i (inv P) (inv Q)) ∙
            ( ap (ap i (inv P) ∙_) (ap-inv i Q))))
    where
    i = inclusion-retracts R
    r = map-retraction-retracts R
    H = is-retraction-map-retraction-retracts R
    φ = r ∘ i
    f = i ∘ r
    i' = inclusion-retracts (splitting-retracts R J)
    r' = map-retraction-retracts (splitting-retracts R J)
    H' = is-retraction-map-retraction-retracts (splitting-retracts R J)
    g = map-equiv-splitting-retracts R J
    h = map-inv-equiv-splitting-retracts R J
    ρ = is-retraction-map-inv-equiv-splitting-retracts R J
    G = is-section-map-section-map-equiv (equiv-splitting-retracts R J)
    coh =
      coh-is-coherently-invertible-is-invertible
        ( is-invertible-map-equiv-splitting-retracts R J)
    b = r x
    P = H b
    Q = H (φ b)
    p = H' (r' x)
    ρ' = htpy-coherence-htpy-id-splitting-retracts φ H b

  coherence-equiv-is-split-idempotent-splitting-retracts :
    coherence-equiv-is-split-idempotent
      ( is-split-idempotent-retracts R)
      ( is-split-idempotent-splitting-retracts)
      ( equiv-splitting-retracts R J)
      ( htpy-inclusion-splitting-retracts R J ,
        htpy-map-retraction-splitting-retracts R J ,
        coherence-htpy-retract-splitting-retracts R J)
  coherence-equiv-is-split-idempotent-splitting-retracts x =
    inv
      ( ( ap (σ ∙_) right-unit) ∙
        ( ap
          ( σ ∙_)
          ( compute-ap-inclusion-is-section-equiv-splitting-retracts x)) ∙
        ( right-inv σ))
    where
    σ =
      horizontal-concat-htpy
        ( htpy-inclusion-splitting-retracts R J)
        ( htpy-map-retraction-splitting-retracts R J)
        ( x)

  equiv-is-split-idempotent-splitting-retracts :
    equiv-is-split-idempotent
      ( is-split-idempotent-retracts R)
      ( is-split-idempotent-splitting-retracts)
  equiv-is-split-idempotent-splitting-retracts =
    ( equiv-splitting-retracts R J ,
      ( htpy-inclusion-splitting-retracts R J ,
        htpy-map-retraction-splitting-retracts R J ,
        coherence-htpy-retract-splitting-retracts R J) ,
      coherence-equiv-is-split-idempotent-splitting-retracts)

  eq-is-split-idempotent-splitting-retracts :
    is-split-idempotent-splitting-retracts ＝ is-split-idempotent-retracts R
  eq-is-split-idempotent-splitting-retracts =
    inv
      ( eq-equiv-is-split-idempotent
        ( is-split-idempotent-retracts R)
        ( is-split-idempotent-splitting-retracts)
        ( equiv-is-split-idempotent-splitting-retracts))
```

By homotopy induction, the same holds for any idempotence witness homotopic to
`i ·l H ·r r`, and hence, by homotopy induction on `K : i ∘ r ~ f`, for any
witness `(B , i , r , H , K)` that `f` is split idempotent.

```agda
module _
  {l : Level} {A : UU l} (R : retracts l A)
  where

  eq-is-split-idempotent-is-quasicoherently-idempotent-htpy-retracts :
    {I : is-idempotent (inclusion-retracts R ∘ map-retraction-retracts R)} →
    is-idempotent-retracts R ~ I →
    (J :
      quasicoherence-is-idempotent
        ( inclusion-retracts R ∘ map-retraction-retracts R)
        ( I)) →
    is-split-idempotent-is-quasicoherently-idempotent (I , J) ＝
    is-split-idempotent-retracts R
  eq-is-split-idempotent-is-quasicoherently-idempotent-htpy-retracts =
    ind-htpy
      ( is-idempotent-retracts R)
      ( λ I _ →
        ( J :
          quasicoherence-is-idempotent
            ( inclusion-retracts R ∘ map-retraction-retracts R)
            ( I)) →
        is-split-idempotent-is-quasicoherently-idempotent (I , J) ＝
        is-split-idempotent-retracts R)
      ( eq-is-split-idempotent-splitting-retracts R)

module _
  {l : Level} {A : UU l} {f : A → A}
  where

  is-retraction-is-split-idempotent-is-quasicoherently-idempotent :
    is-retraction
      ( is-quasicoherently-idempotent-is-split-idempotent {l2 = l} {f = f})
      ( is-split-idempotent-is-quasicoherently-idempotent)
  is-retraction-is-split-idempotent-is-quasicoherently-idempotent (B , R , K) =
    ind-htpy
      ( inclusion-retract R ∘ map-retraction-retract R)
      ( λ g K →
        is-split-idempotent-is-quasicoherently-idempotent
          ( is-quasicoherently-idempotent-is-split-idempotent (B , R , K)) ＝
        ( B , R , K))
      ( eq-is-split-idempotent-is-quasicoherently-idempotent-htpy-retracts
        ( B , R)
        ( λ x → inv right-unit)
        ( _))
      ( K)

  retraction-is-quasicoherently-idempotent-is-split-idempotent :
    retraction
      ( is-quasicoherently-idempotent-is-split-idempotent {l2 = l} {f = f})
  retraction-is-quasicoherently-idempotent-is-split-idempotent =
    ( is-split-idempotent-is-quasicoherently-idempotent ,
      is-retraction-is-split-idempotent-is-quasicoherently-idempotent)

  retract-is-quasicoherently-idempotent-is-split-idempotent :
    is-split-idempotent l f retract-of is-quasicoherently-idempotent f
  retract-is-quasicoherently-idempotent-is-split-idempotent =
    ( is-quasicoherently-idempotent-is-split-idempotent ,
      retraction-is-quasicoherently-idempotent-is-split-idempotent)
```

### Retracts over a base restrict to fibers

Consider maps `s : X → Y` and `r : Y → X` with `p : r ∘ s ~ id`, a map
`v : Y → Z`, and a homotopy `τ : v ∘ s ∘ r ~ v`. Then for every `z : Z`, the
fiber of `v ∘ s` over `z` is a retract of the fiber of `v` over `z`. The
inclusion is induced by `s`. The retraction is induced by `r`, with the
identification `v (s (r y)) ＝ z` given by `τ y` corrected by the loop
`inv (τ (s (r y))) ∙ ap (v ∘ s) (p (r y))`. No compatibility between `p` and `τ`
is needed.

```agda
module _
  {l1 l2 l3 : Level} {X : UU l1} {Y : UU l2} {Z : UU l3}
  (s : X → Y) (r : Y → X) (p : is-retraction s r)
  (v : Y → Z) (τ : v ∘ s ∘ r ~ v)
  (z : Z)
  where

  inclusion-retract-fiber-retraction-over-map :
    fiber (v ∘ s) z → fiber v z
  inclusion-retract-fiber-retraction-over-map (x , θ) = (s x , θ)

  correction-retract-fiber-retraction-over-map :
    (y : Y) → v (s (r y)) ＝ v (s (r y))
  correction-retract-fiber-retraction-over-map y =
    inv (τ (s (r y))) ∙ ap (v ∘ s) (p (r y))

  map-retraction-retract-fiber-retraction-over-map :
    fiber v z → fiber (v ∘ s) z
  map-retraction-retract-fiber-retraction-over-map (y , φ) =
    ( r y ,
      correction-retract-fiber-retraction-over-map y ∙ (τ y ∙ φ))

  compute-correction-retract-fiber-retraction-over-map :
    (x : X) →
    correction-retract-fiber-retraction-over-map (s x) ∙ τ (s x) ＝
    ap (v ∘ s) (p x)
  compute-correction-retract-fiber-retraction-over-map x =
    equational-reasoning
      (inv (τ (s (r (s x)))) ∙ ap (v ∘ s) (p (r (s x)))) ∙ τ (s x)
      ＝ (inv (τ (s (r (s x)))) ∙ ap (v ∘ s) (ap (r ∘ s) (p x))) ∙ τ (s x)
        by
        ap
          ( λ t → (inv (τ (s (r (s x)))) ∙ ap (v ∘ s) t) ∙ τ (s x))
          ( coh-htpy-id p x)
      ＝ (inv (τ (s (r (s x)))) ∙ ap (v ∘ s ∘ r ∘ s) (p x)) ∙ τ (s x)
        by
        ap
          ( λ t → (inv (τ (s (r (s x)))) ∙ t) ∙ τ (s x))
          ( inv (ap-comp (v ∘ s) (r ∘ s) (p x)))
      ＝ inv (τ (s (r (s x)))) ∙ (ap (v ∘ s ∘ r ∘ s) (p x) ∙ τ (s x))
        by
        assoc
          ( inv (τ (s (r (s x)))))
          ( ap (v ∘ s ∘ r ∘ s) (p x))
          ( τ (s x))
      ＝ inv (τ (s (r (s x)))) ∙ (τ (s (r (s x))) ∙ ap (v ∘ s) (p x))
        by
        ap (inv (τ (s (r (s x)))) ∙_) (inv (nat-htpy (τ ·r s) (p x)))
      ＝ ap (v ∘ s) (p x)
        by is-retraction-inv-concat (τ (s (r (s x)))) (ap (v ∘ s) (p x))

  is-retraction-map-retraction-retract-fiber-retraction-over-map :
    is-retraction
      ( inclusion-retract-fiber-retraction-over-map)
      ( map-retraction-retract-fiber-retraction-over-map)
  is-retraction-map-retraction-retract-fiber-retraction-over-map (x , θ) =
    eq-Eq-fiber
      ( v ∘ s)
      ( z)
      ( p x)
      ( ( ap
          ( _∙ θ)
          ( inv (compute-correction-retract-fiber-retraction-over-map x))) ∙
        ( assoc
          ( correction-retract-fiber-retraction-over-map (s x))
          ( τ (s x))
          ( θ)))

  retract-fiber-retraction-over-map : fiber (v ∘ s) z retract-of fiber v z
  retract-fiber-retraction-over-map =
    ( inclusion-retract-fiber-retraction-over-map ,
      map-retraction-retract-fiber-retraction-over-map ,
      is-retraction-map-retraction-retract-fiber-retraction-over-map)
```

### Splitting is a retraction over idempotence witnesses

This is Corollary 6.5 of {{#cite Shu17}}: for any `f : A → A` and
`I : is-idempotent f`, the type of witnesses `S` that `f` is split idempotent
together with a homotopy from the induced idempotence witness of Lemma 3.3 to
`I` is a retract of the type of coherences `J` of `I`. It follows from Corollary
6.4, Theorem 7.1, and the previous lemma, applied to `s ≐ uli`, `r ≐ split`, and
the projection `v` onto the idempotence witness.

**Remark.** The retraction does not send `J` to the pair consisting of the
splitting of `(f , I , J)` and the homotopy of Theorem 7.1. Its first component
is the splitting, but the homotopy of Theorem 7.1 is corrected by the loop
`inv (τ (s (r y))) ∙ ap (v ∘ s) (p (r y))` of the previous lemma. We do not show
that this loop is trivial, i.e., that the identification of Corollary 6.4 lies
over the homotopy of Theorem 7.1.

```agda
split-idempotence-over-is-idempotent :
  {l1 : Level} (l2 : Level) {A : UU l1} {f : A → A} →
  is-idempotent f → UU (l1 ⊔ lsuc l2)
split-idempotence-over-is-idempotent l2 {f = f} I =
  Σ ( is-split-idempotent l2 f)
    ( λ S → is-idempotent-is-split-idempotent S ~ I)

module _
  {l : Level} {A : UU l} {f : A → A} (I : is-idempotent f)
  where

  retract-fiber-is-idempotent-is-split-idempotent :
    fiber (is-idempotent-is-split-idempotent {l2 = l} {f = f}) I retract-of
    fiber (is-idempotent-is-quasicoherently-idempotent {f = f}) I
  retract-fiber-is-idempotent-is-split-idempotent =
    retract-fiber-retraction-over-map
      ( is-quasicoherently-idempotent-is-split-idempotent)
      ( is-split-idempotent-is-quasicoherently-idempotent)
      ( is-retraction-is-split-idempotent-is-quasicoherently-idempotent)
      ( is-idempotent-is-quasicoherently-idempotent)
      ( λ H →
        eq-htpy
          ( compute-is-idempotent-is-split-idempotent-is-quasicoherently-idempotent
            ( H)))
      ( I)

  retract-quasicoherence-is-idempotent-split-idempotence-over-is-idempotent :
    split-idempotence-over-is-idempotent l I retract-of
    quasicoherence-is-idempotent f I
  retract-quasicoherence-is-idempotent-split-idempotence-over-is-idempotent =
    comp-retract
      ( retract-equiv (equiv-fiber-pr1 (quasicoherence-is-idempotent f) I))
      ( comp-retract
        ( retract-fiber-is-idempotent-is-split-idempotent)
        ( retract-inv-equiv (equiv-tot (λ S → equiv-funext))))
```

## References

{{#bibliography}}
