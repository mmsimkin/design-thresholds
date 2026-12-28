module

public import DesignThresholds.Cascade
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Finite history counting behind the damage inequality in §7, Lemma 10. -/

namespace DesignThresholds.Damage

/-- Fix the ridge coordinates and all remaining coordinates except a witness position
outside the ridge. The last vertex completes a set in the deletion list `holes`. -/
theorem two_test_count {A R P V : Type*} [DecidableEq R] [DecidableEq P] [DecidableEq V]
    (Q : Finset A) (ridges : Finset R) (partials : Finset P) (holes : Finset (Finset V))
    (ridge : A → R) (partialCode : A → P) (last : A → V) (rest : R → P → Finset V) {bound : ℝ}
    (hb : 0 ≤ bound) (encode : Set.InjOn (fun x => (ridge x, partialCode x, last x)) Q)
    (lands : ∀ x ∈ Q, ridge x ∈ ridges ∧ partialCode x ∈ partials)
    (fresh : ∀ x ∈ Q, last x ∉ rest (ridge x) (partialCode x))
    (witness : ∀ x ∈ Q, insert (last x) (rest (ridge x) (partialCode x)) ∈ holes)
    (degree : ∀ x ∈ Q, ((holes.filter (rest (ridge x) (partialCode x) ⊆ ·)).card : ℝ) ≤ bound) :
    (Q.card : ℝ) ≤ ridges.card * partials.card * bound := by
  classical
  let code := fun x => (ridge x, partialCode x)
  let codes := ridges ×ˢ partials
  have hlands : (Q : Set A).MapsTo code codes := fun x hx => Finset.mem_product.mpr (lands x hx)
  have hfiber (z : R × P) (_hz : z ∈ codes) :
      (((Q.filter (code · = z)).card) : ℝ) ≤ bound := by
    let T := rest z.1 z.2
    have key {x} (hx : x ∈ Q.filter (code · = z)) :
        x ∈ Q ∧ ridge x = z.1 ∧ partialCode x = z.2 := by
      obtain ⟨h, eq⟩ := Finset.mem_filter.mp hx
      exact ⟨h, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
    have h := Finset.card_le_card_of_injOn (s := Q.filter (code · = z))
      (t := holes.filter (T ⊆ ·)) (fun x => insert (last x) T) (by
        intro x hx
        obtain ⟨hx, hr, hc⟩ := key hx
        exact Finset.mem_filter.mpr ⟨by simpa only [T, ← hr, ← hc] using witness x hx,
          Finset.subset_insert ..⟩) (by
        intro x hx y hy eq
        obtain ⟨hx, hrx, hcx⟩ := key hx
        obtain ⟨hy, hry, hcy⟩ := key hy
        have hx' : last x ∉ T := by simpa only [T, ← hrx, ← hcx] using fresh x hx
        have mem : last x ∈ insert (last y) T := by
          change insert (last x) T = insert (last y) T at eq
          rw [← eq]
          exact Finset.mem_insert_self _ _
        exact encode hx hy (by simp [hrx, hry, hcx, hcy, (Finset.mem_insert.mp mem).resolve_right hx']) )
    by_cases hn : (Q.filter (code · = z)).Nonempty
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨hx, hr, hc⟩ := key hx
      exact (Nat.cast_le.mpr h).trans (by simpa only [T, ← hr, ← hc] using degree x hx)
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using hb
  calc
    (Q.card : ℝ) = ∑ z ∈ codes, (((Q.filter (code · = z)).card) : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hlands
    _ ≤ ∑ _ ∈ codes, bound := Finset.sum_le_sum hfiber
    _ = _ := by simp [codes, nsmul_eq_mul]

/-- Named positions arranged as `k` ridge labels, `u` other labels, and one witness
label outside the ridge. This includes the empty ridge (`k=0`); `k^k` bounds its orderings. -/
theorem tuple_test_count {V : Type*} [DecidableEq V] [Fintype V] {k u : ℕ}
    (Q : Finset ((Fin k → V) × (Fin u → V) × V)) (L holes : Finset (Finset V))
    (rest : (Fin k → V) → (Fin u → V) → Finset V) {bound : ℝ} (hb : 0 ≤ bound)
    (rank : ∀ R ∈ L, R.card = k)
    (firstTest : ∀ x ∈ Q, Finset.univ.image x.1 ∈ L)
    (fresh : ∀ x ∈ Q, x.2.2 ∉ rest x.1 x.2.1)
    (secondTest : ∀ x ∈ Q, insert x.2.2 (rest x.1 x.2.1) ∈ holes)
    (degree : ∀ x ∈ Q, ((holes.filter (rest x.1 x.2.1 ⊆ ·)).card : ℝ) ≤ bound) :
    (Q.card : ℝ) ≤ L.card * (k : ℝ)^k * (Fintype.card V : ℝ)^u * bound := by
  classical
  let orders (R : Finset V) := Fintype.piFinset (fun _ : Fin k => R)
  let ords := L.biUnion orders
  have ho : ords.card ≤ L.card * k^k := Finset.card_biUnion_le_card_mul L orders _ (by
    intro R hr; simp [orders, rank R hr])
  have h := two_test_count Q ords Finset.univ holes Prod.fst (fun x => x.2.1) (fun x => x.2.2) rest hb
    (fun _ _ _ _ h => h) (by
      intro x hx
      exact ⟨Finset.mem_biUnion.mpr ⟨_, firstTest x hx, Fintype.mem_piFinset.mpr (fun i =>
        Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, Finset.mem_univ _⟩)
    fresh secondTest degree
  have ho' : (ords.card : ℝ) ≤ L.card * (k : ℝ)^k := by exact_mod_cast ho
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho' (by positivity)) hb)

/-- At a fixed damaged root, discard losses to retirements and original demand defects
before charging the remaining losses to lower-set obstructions. Each positional test fixes
a free coordinate last. Only partial faces actually attained by a blocked assignment need
the retirement/defect degree bound, as required at a currently good ridge. -/
theorem root_witness_count {A I V : Type*} [DecidableEq A] [DecidableEq V] [Fintype V] {v : ℕ}
    (original live witnessed : Finset A) (positions : Finset I) (blocked : I → Finset A)
    (forbidden : I → Finset (Finset V)) (coords : I → A → (Fin v → V) × V)
    (rest : I → (Fin v → V) → Finset V) {density n ambient δ : ℝ} (hn : 0 ≤ n) (hδ : 0 ≤ δ)
    (hV : (Fintype.card V : ℝ) ≤ ambient*n)
    (initial : 5/6 * density * n^(v+1) ≤ original.card)
    (damaged : (live.card : ℝ) ≤ density * n^(v+1)/2)
    (causes : ∀ x ∈ original, x ∈ live ∨ x ∈ witnessed ∨ ∃ t ∈ positions, x ∈ blocked t)
    (injective : ∀ t ∈ positions, Set.InjOn (coords t) (blocked t))
    (testData : ∀ t ∈ positions, ∀ x ∈ blocked t, let z := coords t x; let C := rest t z.1
      z.2 ∉ C ∧ insert z.2 C ∈ forbidden t ∧ ((forbidden t).filter (C ⊆ ·)).card ≤ (δ*n : ℝ))
    (small : positions.card * ambient^v * δ ≤ density/12) :
    density * n^(v+1)/4 ≤ witnessed.card := by
  classical
  have hblock (t : I) (ht : t ∈ positions) : ((blocked t).card : ℝ) ≤ (ambient*n)^v * (δ*n) := by
    have H := two_test_count (blocked t) ({()} : Finset Unit) (Finset.univ : Finset (Fin v → V))
      (forbidden t) (fun _ => ()) (fun x => (coords t x).1) (fun x => (coords t x).2) (fun _ => rest t)
      (show 0 ≤ δ*n by positivity) (by
        intro x hx y hy eq
        exact injective t ht hx hy (congrArg Prod.snd eq)) (fun _ _ => by simp)
      (fun x hx => (testData t ht x hx).1) (fun x hx => (testData t ht x hx).2.1)
      (fun x hx => (testData t ht x hx).2.2)
    simp only [Finset.card_singleton, Nat.cast_one, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, one_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hV v) (by positivity))
  have hcover : original ⊆ (live ∪ witnessed) ∪ positions.biUnion blocked := by
    intro x hx
    rcases causes x hx with hl | hw | hh
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hl)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hw)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr hh)
  have hcard := (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_biUnion_le (t := blocked))))
  have hreal : (original.card : ℝ) ≤ live.card + witnessed.card + ∑ t ∈ positions, ((blocked t).card : ℝ) :=
    by exact_mod_cast hcard
  have hsum := positions.sum_le_card_nsmul _ _ hblock
  simp only [nsmul_eq_mul, mul_pow] at hsum
  have hscaled := mul_le_mul_of_nonneg_right small (pow_nonneg hn (v+1))
  rw [pow_succ] at initial damaged hscaled ⊢
  linarith only [initial, damaged, hreal, hsum, hscaled]

/-- CONDITIONAL finite damage bound. `pairs` records a ridge and a lost assignment at the
state when that ridge was deleted. Positional tests `tests t` may be chosen using the entire
history. The density multiplies the unrestricted test count before the incidence charge. -/
theorem damage_charge {R E A I : Type*} [DecidableEq R] [DecidableEq E] [DecidableEq A]
    (L : Finset R) (bad : R → Finset E) (pairs : Finset (R × A)) (root : A → E)
    (positions : Finset I) (tests : I → Finset A) (sample : Finset A) (ridgeAt : I → A → R)
    {a b density beta error : ℝ} (hb : 0 ≤ b) (hprob : 0 ≤ density)
    (manyRoots : ∀ R ∈ L, a ≤ ((bad R).card : ℝ))
    (manyLosses : ∀ R ∈ L, ∀ e ∈ bad R,
      b ≤ ((pairs.filter (fun x => x.1 = R ∧ root x.2 = e)).card : ℝ))
    (witness : ∀ x ∈ pairs, ∃ t ∈ positions, x.1 = ridgeAt t x.2 ∧ x.2 ∈ tests t ∩ sample)
    (testCount : ∀ t ∈ positions, ((tests t).card : ℝ) ≤ beta * L.card)
    (uniform : ∀ t ∈ positions, ((tests t ∩ sample).card : ℝ) ≤ density * (tests t).card + error) :
    (a*b - positions.card*density*beta) * L.card ≤ positions.card*error := by
  classical
  let endpoints := L.sigma bad
  have hcs : (L.card : ℝ)*a ≤ (endpoints.card : ℝ) := by
    simpa [endpoints, Finset.card_sigma, nsmul_eq_mul] using L.card_nsmul_le_sum (fun R => ((bad R).card : ℝ)) a manyRoots
  have hl := Finset.card_nsmul_le_card_nsmul (s := endpoints) (t := pairs)
    (fun (v : Sigma (fun _ : R => E)) (x : R × A) => x.1 = v.1 ∧ root x.2 = v.2)
    (m := b) (n := (1 : ℝ)) (fun v hv => manyLosses _ (Finset.mem_sigma.mp hv).1 _ (Finset.mem_sigma.mp hv).2) (by
      intro x hx
      have hs : endpoints.bipartiteBelow (fun v x => x.1 = v.1 ∧ root x.2 = v.2) x ⊆
          {⟨x.1, root x.2⟩} := by
        intro v hv
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hv
        cases v; simp_all
      exact_mod_cast (Finset.card_le_card hs).trans_eq (Finset.card_singleton _))
  simp only [nsmul_eq_mul, mul_one] at hl
  let charged (t : I) := (tests t ∩ sample).image (fun x => (ridgeAt t x, x))
  have incl : pairs ⊆ positions.biUnion charged := by
    rintro ⟨R,x⟩ hx
    obtain ⟨t, ht, eq, hm⟩ := witness (R,x) hx
    exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨x, hm, Prod.ext eq.symm rfl⟩⟩
  have hu : (pairs.card : ℝ) ≤ positions.card*(density * (beta*L.card) + error) := calc
    _ ≤ (((positions.biUnion charged).card : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card incl)
    _ ≤ ∑ t ∈ positions, ((charged t).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := positions) (t := charged))
    _ ≤ ∑ _ ∈ positions, (density * (beta*L.card) + error) := by
      apply Finset.sum_le_sum
      intro t ht
      have hc : ((charged t).card : ℝ) ≤ (tests t ∩ sample).card := Nat.cast_le.mpr Finset.card_image_le
      exact (hc.trans (uniform t ht)).trans (add_le_add_left (mul_le_mul_of_nonneg_left (testCount t ht) hprob) _)
    _ = _ := by simp [nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hcs hb, hl, hu]

/-- CONDITIONAL finite version of the damage estimate. Rank is `k+1`, with `u` free
positions after fixing a root. Each `coords t` reorders the named positions to put a
witness coordinate outside the ridge last. `ambient*n` bounds the vertex count, so
`ambient=1` in the ordinary setting and `ambient=q` suffices in the partite setting.
The bracket on the left is independent of the sampled-face density. -/
theorem finite_damage {A I E V : Type*} [DecidableEq A] [DecidableEq V] [DecidableEq E] [Fintype V]
    {k u : ℕ} (L : Finset (Finset V)) (bad : Finset V → Finset E)
    (pairs : Finset (Finset V × A)) (root : A → E) (positions : Finset I)
    (tests : I → Finset A) (sample : Finset A) (holes : I → Finset (Finset V))
    (coords : I → A → (Fin k → V) × (Fin u → V) × V) (rest : I → (Fin k → V) → (Fin u → V) → Finset V)
    {density n κ η ambient error : ℝ} (hp : 0 ≤ density) (hn : 0 ≤ n) (hκ : 0 ≤ κ)
    (hV : (Fintype.card V : ℝ) ≤ ambient*n) (rank : ∀ R ∈ L, R.card = k)
    (manyRoots : ∀ R ∈ L, η*n ≤ ((bad R).card : ℝ))
    (manyLosses : ∀ R ∈ L, ∀ e ∈ bad R, density*n^u/4 ≤ ((pairs.filter (fun x => x.1 = R ∧ root x.2 = e)).card : ℝ))
    (witness : ∀ x ∈ pairs, ∃ t ∈ positions, x.1 = Finset.univ.image (coords t x.2).1 ∧ x.2 ∈ tests t ∩ sample)
    (injective : ∀ t ∈ positions, Set.InjOn (coords t) (tests t))
    (testData : ∀ t ∈ positions, ∀ x ∈ tests t, let z := coords t x; let C := rest t z.1 z.2.1
      Finset.univ.image z.1 ∈ L ∧ z.2.2 ∉ C ∧ insert z.2.2 C ∈ holes t ∧ ((holes t).filter (C ⊆ ·)).card ≤ (2*κ*n : ℝ))
    (uniform : ∀ t ∈ positions, ((tests t ∩ sample).card : ℝ) ≤ density * (tests t).card + error) :
    (η/4 - 2*κ*positions.card*(k : ℝ)^k*ambient^u) * density * n^(u+1) * L.card ≤ positions.card * error := by
  classical
  let beta := (k : ℝ)^k * (ambient*n)^u * (2*κ*n)
  have hcount (t : I) (ht : t ∈ positions) : ((tests t).card : ℝ) ≤ beta * L.card := by
    let Q := (tests t).image (coords t)
    have hdata z (hz : z ∈ Q) : let C := rest t z.1 z.2.1
        Finset.univ.image z.1 ∈ L ∧ z.2.2 ∉ C ∧ insert z.2.2 C ∈ holes t ∧
          ((holes t).filter (C ⊆ ·)).card ≤ (2*κ*n : ℝ) := by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact testData t ht x hx
    have hh := tuple_test_count Q L (holes t) (rest t) (show 0 ≤ 2*κ*n by positivity) rank
      (fun z hz => (hdata z hz).1) (fun z hz => (hdata z hz).2.1)
      (fun z hz => (hdata z hz).2.2.1) (fun z hz => (hdata z hz).2.2.2)
    have hcard : Q.card = (tests t).card := Finset.card_image_of_injOn (injective t ht)
    rw [hcard] at hh
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hV u
    have hsc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (L.card : ℝ) * (k : ℝ)^k by positivity)) (show 0 ≤ 2*κ*n by positivity)
    dsimp [beta]
    linarith only [hsc, hh]
  have H := damage_charge L bad pairs root positions tests sample (fun t x => Finset.univ.image (coords t x).1)
    (show 0 ≤ density*n^u/4 by positivity) hp manyRoots manyLosses witness hcount uniform
  dsimp [beta] at H
  rw [mul_pow] at H
  rw [pow_succ]
  linarith only [H]

end DesignThresholds.Damage
