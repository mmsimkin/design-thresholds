module

public import DesignThresholds.ReservePattern
public import DesignThresholds.RootedRate
public import DesignThresholds.PatternAssignments

@[expose] public section

/-! Rooted reserve counts for the physical depth-two pattern of §7. -/
noncomputable section
namespace DesignThresholds.ReservePattern

open Pattern

variable {q : ℕ} (root : Finset (Fin q)) (r : ℕ) {V : Type*} [DecidableEq V]

/-- The members of a named face in a specified coordinate set. -/
def coordinates (S T : Finset (Position q)) := S.attach.filter (fun x => x.val ∈ T)

def rootedPool (a : ↥(fixed root) ↪ V) (alphabet : ↥(free root r) → Finset V) :=
  placements alphabet (Finset.univ.map a)

def physicalFace (a : ↥(fixed root) ↪ V) (f : ↥(free root r) → V) (T : Finset (Position q)) :=
  (coordinates (fixed root) T).image a ∪ (coordinates (free root r) T).image f

def rootedFaces (a : ↥(fixed root) ↪ V) (f : ↥(free root r) → V) :=
  (required root r).image (physicalFace root r a f)

private theorem coords_mem {S T : Finset (Position q)} (x : S) :
    x ∈ coordinates S T ↔ x.val ∈ T := by simp [coordinates]

theorem required_subset_positions (hr : root.card = r) {T : Finset (Position q)} (ht : T ∈ required root r) :
    T ⊆ fixed root ∪ free root r := by
  obtain ⟨f,hf,hT⟩ := Finset.mem_biUnion.mp ht
  rw [requests_eq_boundary] at hT
  have sub := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hT).2).1
  rw [← positions_eq root hr]
  exact sub.trans (Finset.subset_biUnion_of_mem _ hf)

private def splitFace (T : Finset (Position q)) :=
  (coordinates (fixed root) T).disjSum (coordinates (free root r) T)

private theorem split_image {S T X : Finset (Position q)} (a : S → V) (f : T → V) :
    ((coordinates S X).disjSum (coordinates T X)).image (Sum.elim a f) =
      (coordinates S X).image a ∪ (coordinates T X).image f := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    cases i with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.inl_mem_disjSum.mp hi))
    | inr j => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.inr_mem_disjSum.mp hi))
  · intro hv
    rcases Finset.mem_union.mp hv with hl | hr
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact Finset.mem_image.mpr ⟨Sum.inl i,Finset.inl_mem_disjSum.mpr hi,rfl⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_image.mpr ⟨Sum.inr j,Finset.inr_mem_disjSum.mpr hj,rfl⟩

private def name := Sum.elim (Subtype.val : ↥(fixed root) → Position q) (Subtype.val : ↥(free root r) → Position q)

private theorem names (hr : root.card = r) {T : Finset (Position q)} (ht : T ∈ required root r) :
    (splitFace root r T).image (name root r) = T := by
  rw [splitFace,name,split_image]
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with ha | hb
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
      exact (coords_mem _).mp hi
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
      exact (coords_mem _).mp hi
  · intro hx
    rcases Finset.mem_union.mp (required_subset_positions root r hr ht hx) with ha | hf
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨x,ha⟩,(coords_mem _).mpr hx,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x,hf⟩,(coords_mem _).mpr hx,rfl⟩)

private theorem naming_inj : Function.Injective (name root r) :=
  Subtype.val_injective.sumElim Subtype.val_injective fun i j eq =>
    Finset.disjoint_left.mp (free_disjoint_fixed root r) (eq ▸ j.prop) i.prop

private theorem label_inj {a : ↥(fixed root) ↪ V} {alphabet : ↥(free root r) → Finset V}
    {f : ↥(free root r) → V} (hf : f ∈ rootedPool root r a alphabet) : Function.Injective (Sum.elim a f) := by
  obtain ⟨_,inj,off⟩ := Finset.mem_filter.mp hf
  exact a.injective.sumElim inj fun i j eq => off j (eq ▸ Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem physicalFace_card {a : ↥(fixed root) ↪ V} {alphabet : ↥(free root r) → Finset V}
    {f : ↥(free root r) → V} (hf : f ∈ rootedPool root r a alphabet)
    (hr : root.card = r) {T : Finset (Position q)} (ht : T ∈ required root r) :
    (physicalFace root r a f T).card = r := by
  rw [physicalFace, ← split_image, Finset.card_image_of_injective _ (label_inj root r hf)]
  change (splitFace root r T).card = r
  rw [← Finset.card_image_of_injective _ (naming_inj root r),names root r hr ht]
  exact (required_rank root ht).1

theorem rootedFaces_card {a : ↥(fixed root) ↪ V} {alphabet : ↥(free root r) → Finset V}
    {f : ↥(free root r) → V} (hf : f ∈ rootedPool root r a alphabet) (hr : root.card = r) :
    (rootedFaces root r a f).card = (required root r).card := by
  apply Finset.card_image_of_injOn
  intro T hT R hR heq
  change physicalFace root r a f T = physicalFace root r a f R at heq
  simp only [physicalFace,← split_image] at heq
  have eq : splitFace root r T = splitFace root r R := Finset.image_injective (label_inj root r hf) heq
  rw [← names root r hr hT, ← names root r hr hR,eq]

/-- Finite placement normalization for either ordinary or part-specific alphabets. -/
theorem rootedPool_count (a : ↥(fixed root) ↪ V) (alphabet : ↥(free root r) → Finset V)
    {n : ℕ} (size : ∀ i, (alphabet i).card = n) (hr : root.card = r) :
    let u := (q-r)*q.choose r
    (rootedPool root r a alphabet).card ≤ n^u ∧ n^u ≤ (rootedPool root r a alphabet).card +
      (u^2 + u*r)*n^(u-1) := by
  simpa only [rootedPool,Fintype.card_coe,card_free,Finset.card_map,Finset.card_univ,card_fixed,hr]
    using placement_count alphabet (Finset.univ.map a) size

/-- The exact mean and finite exponential tail at the chosen tilt. -/
def CountEstimate [Fintype V] (a : ↥(fixed root) ↪ V) (alphabet : ↥(free root r) → Finset V)
    (Q : Finset (Finset V)) (p t z : ℝ) : Prop :=
    let A := rootedPool root r a alphabet
    let l := q.choose r*(q.choose r-1)
    let Δ : ℝ := (l*(r*(Fintype.card V)^((q-r)*q.choose r-1)):ℕ)
    let count := Pattern.count A (rootedFaces root r a)
    Bernoulli.expect Q p (fun H => (count H:ℝ)) = p^l*A.card ∧
      Bernoulli.prob Q p (fun H => z ≤ |(count H:ℝ)-p^l*A.card|) ≤
        2*Real.exp (t^2*Δ*(A.card*l:ℕ)-t*z)

/-- Finite expectation and concentration for all eligible injections fixing
one root embedding. Only membership in the ambient physical face universe is
needed beyond its rank; transversality is discharged below for partite hosts. -/
theorem rooted_estimate_on [Fintype V] (a : ↥(fixed root) ↪ V) (alphabet : ↥(free root r) → Finset V)
    (Q : Finset (Finset V)) (hr : root.card = r) (rank : ∀ e ∈ Q, e.card = r)
    (inside : ∀ f ∈ rootedPool root r a alphabet, rootedFaces root r a f ⊆ Q)
    {p t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (tilt : t*((q.choose r*(q.choose r-1))*(r*(Fintype.card V)^((q-r)*q.choose r-1)):ℕ) ≤ 1) :
    CountEstimate root r a alphabet Q p t z := by
  constructor
  · apply Pattern.expected_count _ _ _ _ inside
    intro f hf
    exact (rootedFaces_card root r hf hr).trans (card_required root r)
  · have pos (T : Finset (Position q)) (hT : T ∈ required root r) :
        (coordinates (free root r) T).Nonempty := by
      obtain ⟨x,hx,hf⟩ := required_uses_free root hT
      exact ⟨⟨x,hf⟩,(coords_mem _).mpr hx⟩
    have h := Pattern.rooted_estimate (z := z) Q (rootedPool root r a alphabet) (required root r)
      (fun T => (coordinates (fixed root) T).image a) (coordinates (free root r)) pos rank inside
      (fun f hf => rootedFaces_card root r hf hr) hp hp' ht
      (by simpa only [Fintype.card_coe,card_free,card_required] using tilt)
    simpa only [Fintype.card_coe,card_free,card_required] using! h


/-- All ambient vertices are available at each free ordinary position. -/
def ordinaryAlphabet (n : ℕ) (_ : ↥(free root r)) := (Finset.univ : Finset (Fin n))

/-- A named partite position takes its label in its own part. -/
def partiteAlphabet (n : ℕ) (i : ↥(free root r)) : Finset (Fin q × Fin n) :=
  (Finset.univ : Finset (Fin n)).map ⟨(i.val.1, ·),fun _ _ h => congrArg Prod.snd h⟩

theorem card_partiteAlphabet (n : ℕ) (i : ↥(free root r)) :
    (partiteAlphabet root r n i).card = n := by simp [partiteAlphabet]

theorem rootedFaces_ordinary {n : ℕ} (a : ↥(fixed root) ↪ Fin n) (hr : root.card = r)
    {f : ↥(free root r) → Fin n} (hf : f ∈ rootedPool root r a (ordinaryAlphabet root r n)) :
    rootedFaces root r a f ⊆ ordinary n r := by
  intro e he
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp he
  exact mem_ordinary.mpr (physicalFace_card root r hf hr hT)

theorem rootedFaces_partite {n : ℕ} (a : ↥(fixed root) ↪ Fin q × Fin n)
    (part : ∀ i, (a i).1 = i.val.1) (hr : root.card = r)
    {f : ↥(free root r) → Fin q × Fin n} (hf : f ∈ rootedPool root r a (partiteAlphabet root r n)) :
    rootedFaces root r a f ⊆ partite q n r := by
  intro e he
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp he
  have inside := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1
  have comp (y : ↥(fixed root) ⊕ ↥(free root r)) :
      (Sum.elim a f y).1 = (name root r y).1 := by
    cases y with
    | inl i => exact part i
    | inr j =>
      obtain ⟨k,_,eq⟩ := Finset.mem_map.mp (inside j)
      exact (congrArg Prod.fst eq).symm
  have parts : (physicalFace root r a f T).image Prod.fst = T.image Prod.fst := calc
    _ = ((splitFace root r T).image (Sum.elim a f)).image Prod.fst := by rw [splitFace,split_image]; rfl
    _ = ((splitFace root r T).image (name root r)).image Prod.fst := by
      rw [Finset.image_image,Finset.image_image]
      exact Finset.image_congr fun y _ => comp y
    _ = T.image Prod.fst := by rw [names root r hr hT]
  exact mem_partite.mpr ⟨physicalFace_card root r hf hr hT,parts ▸ (required_rank root hT).2⟩

theorem rooted_ordinary {n : ℕ} (hr : root.card = r) (a : ↥(fixed root) ↪ Fin n)
    {p t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (tilt : t*((q.choose r*(q.choose r-1))*(r*n^((q-r)*q.choose r-1)):ℕ) ≤ 1) :
    CountEstimate root r a (ordinaryAlphabet root r n) (ordinary n r) p t z :=
  rooted_estimate_on root r a _ _ hr (fun _ he => mem_ordinary.mp he)
    (fun _ hf => rootedFaces_ordinary root r a hr hf) hp hp' ht (by simpa using tilt)

theorem rooted_partite {n : ℕ} (hr : root.card = r) (a : ↥(fixed root) ↪ Fin q × Fin n)
    (part : ∀ i, (a i).1 = i.val.1) {p t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (tilt : t*((q.choose r*(q.choose r-1))*(r*(q*n)^((q-r)*q.choose r-1)):ℕ) ≤ 1) :
    CountEstimate root r a (partiteAlphabet root r n) (partite q n r) p t z :=
  rooted_estimate_on root r a _ _ hr (fun _ he => (mem_partite.mp he).1)
    (fun _ hf => rootedFaces_partite root r a part hr hf) hp hp' ht (by simpa using tilt)


/-- Error after replacing the exact number of allowed injections by n^u. -/
def rootedFailure (a : ↥(fixed root) ↪ V) (alphabet : ↥(free root r) → Finset V)
    (p ε : ℝ) (n : ℕ) (H : Finset (Finset V)) : Prop :=
  let u := (q-r)*q.choose r
  let l := q.choose r*(q.choose r-1)
  ε*(n:ℝ)^u ≤ |(Pattern.count (rootedPool root r a alphabet) (rootedFaces root r a) H:ℝ) - p^l*(n:ℝ)^u|

universe uV

/-- Uniformly for fixed positive tolerance, a prescribed ordered root has an
exponentially small probability of a normalized count error. Here Q may be only
the transversal faces of the physical host. -/
theorem uniform_rooted_reserve {q r : ℕ} (hrq : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Type uV} [DecidableEq V] [Fintype V], Fintype.card V ≤ q*n →
      ∀ (root : Finset (Fin q)), root.card = r → ∀ (a : ↥(fixed root) ↪ V)
        (alphabet : ↥(free root r) → Finset V), (∀ i, (alphabet i).card = n) →
      ∀ (Q : Finset (Finset V)), (∀ e ∈ Q, e.card = r) →
        (∀ f ∈ rootedPool root r a alphabet, rootedFaces root r a f ⊆ Q) →
        ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
          Bernoulli.prob Q p (rootedFailure root r a alphabet p ε n) ≤ 2*Real.exp (-c*n) := by
  let u := (q-r)*q.choose r
  let l := q.choose r*(q.choose r-1)
  let b := u^2+u*r
  have hu : 0 < u := Nat.mul_pos (Nat.sub_pos_of_lt hrq) (Nat.choose_pos hrq.le)
  obtain ⟨c,hc,rate⟩ := Pattern.uniform_rooted_count.{0,uV,0} u l r q hu (half_pos hε)
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge (2*(b:ℝ)/ε)
  refine ⟨c,hc,max n₀ 1,?_⟩
  intro n hn V _ _ ambient root hr a alphabet size Q rank inside p hp hp'
  have np : 0 < n := (le_max_right n₀ 1).trans hn
  have large : 2*(b:ℝ) ≤ ε*n := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (hn₀.trans (Nat.cast_le.mpr ((le_max_left n₀ 1).trans hn)))
  obtain ⟨pool,defect⟩ := rootedPool_count root r a alphabet size hr
  have positive (T : Finset (Position q)) (hT : T ∈ required root r) : (coordinates (free root r) T).Nonempty := by
    obtain ⟨x,hx,hf⟩ := required_uses_free root hT
    exact ⟨⟨x,hf⟩,(coords_mem _).mpr hx⟩
  have bound := rate n Q (rootedPool root r a alphabet) (required root r)
    (fun T => (coordinates (fixed root) T).image a) (coordinates (free root r)) p np
    (by rw [Fintype.card_coe,card_free]) (card_required root r) ambient pool positive rank inside
    (fun f hf => (rootedFaces_card root r hf hr).trans (card_required root r)) hp hp'
  apply (Bernoulli.prob_mono_event hp hp' ?_).trans bound
  intro H _ bad
  exact rooted_normalize_deviation hu pool defect hp hp' large bad


/-- A single sampled host fails when some allowed ordered root of any type
has too few or too many successful assignments. -/
def anyRootFailure (q r n : ℕ) {V : Type*} [DecidableEq V]
    (alphabet : (R : Finset (Fin q)) → ↥(free R r) → Finset V)
    (allowed : (R : Finset (Fin q)) → (↥(fixed R) ↪ V) → Prop) (p ε : ℝ) (H : Finset (Finset V)) : Prop :=
  ∃ R ∈ ordinary q r, ∃ a : ↥(fixed R) ↪ V, allowed R a ∧ rootedFailure R r a (alphabet R) p ε n H

private theorem all_roots_bound {q r n : ℕ} [Fintype V] (Q : Finset (Finset V))
    (alphabet : (R : Finset (Fin q)) → ↥(free R r) → Finset V)
    (allowed : (R : Finset (Fin q)) → (↥(fixed R) ↪ V) → Prop)
    {p ε c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (size : Fintype.card V ≤ q*n)
    (single : ∀ R ∈ ordinary q r, ∀ a : ↥(fixed R) ↪ V, allowed R a →
      Bernoulli.prob Q p (rootedFailure R r a (alphabet R) p ε n) ≤ 2*Real.exp (-c*n)) :
    Bernoulli.prob Q p (anyRootFailure q r n alphabet allowed p ε) ≤
      (q.choose r:ℝ)*((q*n:ℕ):ℝ)^r*(2*Real.exp (-c*n)) := by
  classical
  apply (Bernoulli.prob_exists_le_sum Q hp hp' (ordinary q r) _).trans
  rw [mul_assoc,← card_ordinary q r,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro R hR
  let A := (Finset.univ : Finset (↥(fixed R) ↪ V)).filter (allowed R)
  have eq : (fun H => ∃ a : ↥(fixed R) ↪ V, allowed R a ∧ rootedFailure R r a (alphabet R) p ε n H) =
      (fun H => ∃ a ∈ A, rootedFailure R r a (alphabet R) p ε n H) := by
    funext H
    simp [A]
  rw [eq]
  apply (Bernoulli.prob_exists_le_sum Q hp hp' A _).trans
  have per := Finset.sum_le_sum (s := A) (fun a ha => single R hR a (Finset.mem_filter.mp ha).2)
  rw [Finset.sum_const,nsmul_eq_mul] at per
  apply per.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have bound := Fintype.card_le_of_injective (fun a : ↥(fixed R) ↪ V => ⇑a) Function.Embedding.coe_injective
  rw [Fintype.card_fun,Fintype.card_coe,card_fixed,mem_ordinary.mp hR] at bound
  exact_mod_cast (A.card_le_univ.trans (bound.trans (Nat.pow_le_pow_left size _)))

/-- Both physical host models, simultaneously over all root types and all ordered
embeddings (part-respecting in the partite host), with the same constants. -/
theorem all_rooted_reserves {q r : ℕ} (hrq : r < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      let bound := (q.choose r:ℝ)*((q*n:ℕ):ℝ)^r*(2*Real.exp (-c*n))
      Bernoulli.prob (ordinary n r) p (anyRootFailure q r n (fun R => ordinaryAlphabet R r n)
        (fun _ _ => True) p ε) ≤ bound ∧
      Bernoulli.prob (partite q n r) p (anyRootFailure q r n (fun R => partiteAlphabet R r n)
        (fun _ a => ∀ i, (a i).1 = i.val.1) p ε) ≤ bound := by
  obtain ⟨c,hc,N₀,uniform⟩ := uniform_rooted_reserve.{0} hrq hε
  refine ⟨c,hc,N₀,?_⟩
  intro n hn p hp hp'
  have ambOrd : Fintype.card (Fin n) ≤ q*n := by
    rw [Fintype.card_fin]
    exact Nat.le_mul_of_pos_left n (Nat.zero_lt_of_lt hrq)
  have ambPar : Fintype.card (Fin q × Fin n) ≤ q*n := by simp
  constructor
  · apply all_roots_bound _ _ _ hp hp' ambOrd
    intro R hR a _
    exact uniform n hn ambOrd R (mem_ordinary.mp hR) a _ (fun _ => by simp [ordinaryAlphabet]) _
      (fun _ he => mem_ordinary.mp he) (fun _ hf => rootedFaces_ordinary R r a (mem_ordinary.mp hR) hf) p hp hp'
  · apply all_roots_bound _ _ _ hp hp' ambPar
    intro R hR a part
    exact uniform n hn ambPar R (mem_ordinary.mp hR) a _ (card_partiteAlphabet R r n) _
      (fun _ he => (mem_partite.mp he).1) (fun _ hf => rootedFaces_partite R r a part (mem_ordinary.mp hR) hf)
      p hp hp'

open Filter Topology in
/-- The rooted assertion of Lemma 9 holds with probability tending to one in
each host model, uniformly in the Bernoulli parameter. -/
theorem rooted_reserves_eventually {q r : ℕ} (hrq : r < q) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Bernoulli.prob (ordinary n r) p (anyRootFailure q r n (fun R => ordinaryAlphabet R r n)
        (fun _ _ => True) p ε) ≤ δ ∧
      Bernoulli.prob (partite q n r) p (anyRootFailure q r n (fun R => partiteAlphabet R r n)
        (fun _ a => ∀ i, (a i).1 = i.val.1) p ε) ≤ δ := by
  obtain ⟨c,hc,N₀,bound⟩ := all_rooted_reserves hrq hε
  have vanishes := polynomial_root_tail r (2*(q.choose r:ℝ)*(q:ℝ)^r) hc
  filter_upwards [eventually_ge_atTop N₀, vanishes.eventually_lt_const hδ] with n hn hsmall
  intro p hp hp'
  obtain ⟨ordinaryBound,partiteBound⟩ := bound n hn p hp hp'
  have budget : (q.choose r:ℝ)*((q*n:ℕ):ℝ)^r*(2*Real.exp (-c*n)) ≤ δ := by
    apply le_trans _ hsmall.le
    simp only [Nat.cast_mul,mul_pow]
    ring_nf
    rfl
  exact ⟨ordinaryBound.trans budget,partiteBound.trans budget⟩

end DesignThresholds.ReservePattern
