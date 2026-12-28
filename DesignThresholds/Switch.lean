module

public import DesignThresholds.Basic
public import DesignThresholds.SwitchLabels
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Physical packings and arms in the orthogonal-array switch of §6. -/
noncomputable section
namespace DesignThresholds.Switch

variable {q r : ℕ} {A : Type*} [DecidableEq A]

/-- Vertices in the indicated parts, one label per part. -/
def graph (I : Finset (Fin q)) (w : Fin q → A) : Finset (Fin q × A) :=
  I.image fun i => (i,w i)

@[simp] theorem mem_graph {I : Finset (Fin q)} {w : Fin q → A} {i : Fin q} {a : A} :
    (i,a) ∈ graph I w ↔ i ∈ I ∧ w i = a := by simp [graph]

@[simp] theorem graph_card (I : Finset (Fin q)) (w : Fin q → A) : (graph I w).card = I.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

@[simp] theorem graph_parts (I : Finset (Fin q)) (w : Fin q → A) :
    (graph I w).image Prod.fst = I := by simp [graph,Finset.image_image,Function.comp_def]

/-- A physical face has r vertices in r distinct parts. -/
def Transversal (r : ℕ) (f : Finset (Fin q × A)) : Prop :=
  f.card = r ∧ (f.image Prod.fst).card = r

/-- A transversal face is precisely the restriction of a word to r parts. -/
theorem transversal_iff_graph [Zero A] {f : Finset (Fin q × A)} :
    Transversal r f ↔ ∃ I : Finset (Fin q), I.card = r ∧ ∃ w : Fin q → A, f = graph I w := by
  constructor
  · rintro ⟨size, parts⟩
    have inj : Set.InjOn Prod.fst (f : Set (Fin q × A)) := Finset.card_image_iff.mp (parts.trans size.symm)
    let I := f.image Prod.fst
    have existsLabel (i : Fin q) (hi : i ∈ I) : ∃ a, (i,a) ∈ f := by
      obtain ⟨⟨j,a⟩,h,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨a,h⟩
    let w (i : Fin q) := if hi : i ∈ I then (existsLabel i hi).choose else 0
    have member (i : Fin q) (hi : i ∈ I) : (i,w i) ∈ f := by
      simpa [w,hi] using (existsLabel i hi).choose_spec
    refine ⟨I,parts,w,?_⟩
    ext ⟨i,a⟩
    rw [mem_graph]
    constructor
    · intro h
      have hi : i ∈ I := Finset.mem_image.mpr ⟨(i,a),h,rfl⟩
      exact ⟨hi,congrArg Prod.snd (inj (member i hi) h rfl)⟩
    · rintro ⟨hi,rfl⟩
      exact member i hi
  · rintro ⟨I,hi,w,rfl⟩
    simp [Transversal,hi]

theorem graph_subset_iff {I : Finset (Fin q)} {w v : Fin q → A} :
    graph I w ⊆ graph Finset.univ v ↔ ∀ i ∈ I, w i = v i := by
  constructor
  · intro sub i hi
    exact (mem_graph.mp (sub (mem_graph.mpr ⟨hi,rfl⟩))).2.symm
  · rintro h ⟨i,a⟩ hp
    obtain ⟨hi,rfl⟩ := mem_graph.mp hp
    exact mem_graph.mpr ⟨Finset.mem_univ _, (h i hi).symm⟩

/-- Orthogonality is the unique extension of every assignment to r distinct parts. -/
def Orthogonal (r : ℕ) (rows : Finset (Fin q → A)) : Prop :=
  ∀ I : Finset (Fin q), I.card = r → ∀ w : Fin q → A,
    ∃! v, v ∈ rows ∧ ∀ i ∈ I, v i = w i

/-- Every physical transversal face lies in exactly one block of the array. -/
theorem unique_cover [Zero A] {rows : Finset (Fin q → A)} (array : Orthogonal r rows)
    {f : Finset (Fin q × A)} (hf : Transversal r f) :
    ∃! B, B ∈ rows.image (graph Finset.univ) ∧ f ⊆ B := by
  obtain ⟨I,size,w,rfl⟩ := transversal_iff_graph.mp hf
  obtain ⟨v,⟨hv,agree⟩,only⟩ := array I size w
  refine ⟨graph Finset.univ v, ⟨Finset.mem_image_of_mem _ hv,graph_subset_iff.mpr (fun i hi => (agree i hi).symm)⟩,?_⟩
  rintro B ⟨hB,inc⟩
  obtain ⟨v',hv',rfl⟩ := Finset.mem_image.mp hB
  rw [only v' ⟨hv',fun i hi => (graph_subset_iff.mp inc i hi).symm⟩]

/-- The all-old block, in the physical labels of both states. -/
def root (q : ℕ) (A : Type*) [DecidableEq A] [Zero A] : Finset (Fin q × A) :=
  graph Finset.univ (fun _ => 0)

/-- W consists of all transversal r-faces with at least one fresh vertex. -/
def freshFaces (q r : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Zero A] :
    Finset (Finset (Fin q × A)) := by
  classical
  exact Finset.univ.filter fun f => Transversal r f ∧ ¬ f ⊆ root q A

@[simp] theorem mem_freshFaces [Fintype A] [Zero A] {f : Finset (Fin q × A)} :
    f ∈ freshFaces q r A ↔ Transversal r f ∧ ¬ f ⊆ root q A := by
  classical
  simp [freshFaces]

/-- An actual switch, with families of distinct physical q-sets as its two states.
The arm of an r-subset I contains precisely its old vertices. -/
structure Pattern (q r : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Zero A] where
  inactive : Finset (Finset (Fin q × A))
  active : Finset (Finset (Fin q × A))
  blocks : ∀ B ∈ inactive ∪ active, ∃ w : Fin q → A, B = graph Finset.univ w
  inactive_degree : ∀ f, f.card = r → degree inactive f = if f ∈ freshFaces q r A then 1 else 0
  active_degree : ∀ f, f.card = r → degree active f =
    if f ∈ freshFaces q r A ∨ f ⊆ root q A then 1 else 0
  arm : {I : Finset (Fin q) // I.card = r} → Finset (Fin q × A)
  arm_mem : ∀ I, arm I ∈ active
  arm_old : ∀ I, arm I ∩ root q A = graph I.val (fun _ => 0)
  arm_fresh : ∀ I J, I ≠ J → Disjoint (arm I \ root q A) (arm J \ root q A)


theorem transversal_of_subset_graph {f : Finset (Fin q × A)} {w : Fin q → A}
    (size : f.card = r) (sub : f ⊆ graph Finset.univ w) : Transversal r f := by
  refine ⟨size, (Finset.card_image_iff.mpr ?_).trans size⟩
  rintro ⟨i,a⟩ hi ⟨j,b⟩ hj eq
  change i = j at eq
  subst j
  exact Prod.ext rfl ((mem_graph.mp (sub hi)).2.symm.trans (mem_graph.mp (sub hj)).2)

private theorem degree_one {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {f : Finset V}
    (u : ∃! B, B ∈ F ∧ f ⊆ B) : degree F f = 1 := by
  obtain ⟨B,hB,uniq⟩ := u
  apply Finset.card_eq_one.mpr
  exact ⟨B,Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr hB, fun _ h => uniq _ (Finset.mem_filter.mp h)⟩⟩

theorem array_degree [Zero A] {rows : Finset (Fin q → A)} (array : Orthogonal r rows)
    (f : Finset (Fin q × A)) (size : f.card = r) [Decidable (Transversal r f)] :
    degree (rows.image (graph Finset.univ)) f = if Transversal r f then 1 else 0 := by
  split_ifs with trans
  · exact degree_one (unique_cover array trans)
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp mem
    exact trans (transversal_of_subset_graph size sub)

/-- Translating each coordinate by its chosen old label preserves unique extension. -/
theorem translate_orthogonal [AddGroup A] {rows : Finset (Fin q → A)} (array : Orthogonal r rows)
    (z : Fin q → A) : Orthogonal r (rows.image (fun w i => w i-z i)) := by
  intro I hi b
  obtain ⟨w,⟨hw,hwi⟩,only⟩ := array I hi (fun i => b i+z i)
  refine ⟨fun i => w i-z i, ⟨Finset.mem_image_of_mem _ hw,fun i h => sub_eq_iff_eq_add.mpr (hwi i h)⟩,?_⟩
  rintro b' ⟨mem,matchI⟩
  obtain ⟨w',hw',rfl⟩ := Finset.mem_image.mp mem
  rw [only w' ⟨hw',fun i hi => sub_eq_iff_eq_add.mp (matchI i hi)⟩]

/-- From an orthogonal array and separated arms, construct both physical packings.
At coordinate i the active array translates its old label zᵢ to the physical label 0.
The inactive array uses the original labels and deletes the all-old block. -/
def patternOfArray [Fintype A] [AddGroup A] (rows : Finset (Fin q → A))
    (array : Orthogonal r rows) (zeroRow : (fun _ => 0) ∈ rows) (z : Fin q → A)
    (armRow : {I : Finset (Fin q) // I.card = r} → Fin q → A)
    (mem : ∀ I, armRow I ∈ rows)
    (agree : ∀ I i, armRow I i = z i ↔ i ∈ I.val)
    (split : ∀ I J, I ≠ J → ∀ i, i ∉ I.val → i ∉ J.val → armRow I i ≠ armRow J i) :
    Pattern q r A := by
  classical
  let full := rows.image (graph Finset.univ)
  let shift (w : Fin q → A) (i : Fin q) := w i-z i
  let active := (rows.image shift).image (graph Finset.univ)
  have rootMem : root q A ∈ full := Finset.mem_image_of_mem _ zeroRow
  refine ⟨full.erase (root q A), active, ?_, ?_, ?_, fun I => graph Finset.univ (shift (armRow I)), ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_union.mp hB with h | h
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h)
      exact ⟨w,rfl⟩
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨w,rfl⟩
  · intro f hf
    have count := array_degree array f hf
    by_cases old : f ⊆ root q A
    · have tf := transversal_of_subset_graph hf old
      have rootIn : root q A ∈ full.filter (fun B => f ⊆ B) := Finset.mem_filter.mpr ⟨rootMem,old⟩
      rw [degree,Finset.filter_erase,Finset.card_erase_of_mem rootIn]
      change degree full f - 1 = _
      simp [full, count, tf, old]
    · have rootOut : root q A ∉ full.filter (fun B => f ⊆ B) :=
        fun h => old (Finset.mem_filter.mp h).2
      rw [degree,Finset.filter_erase,Finset.erase_eq_of_notMem rootOut]
      change degree full f = _
      simpa [old] using count
  · intro f hf
    have count := array_degree (translate_orthogonal array z) f hf
    by_cases old : f ⊆ root q A
    · simpa [old,transversal_of_subset_graph hf old] using count
    · simpa [old] using count
  · intro I
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (mem I))
  · intro I
    ext ⟨i,a⟩
    by_cases ha : a = 0
    · subst a
      simp [root,shift,sub_eq_zero,agree]
    · simp [root, Ne.symm ha]
  · intro I J hIJ
    apply Finset.disjoint_left.mpr
    rintro ⟨i,a⟩ hi hj
    obtain ⟨hi, fresh⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hj,_⟩ := Finset.mem_sdiff.mp hj
    have hi' := (mem_graph.mp hi).2
    have hj' := (mem_graph.mp hj).2
    have hne : a ≠ 0 := by simpa [root,eq_comm] using fresh
    have avoid (X : {I : Finset (Fin q) // I.card = r}) (hx : shift (armRow X) i = a) :
        i ∉ X.val := by
      intro inside
      apply hne
      rw [← hx]
      dsimp only [shift]
      rw [(agree X i).mpr inside,sub_self]
    exact split I J hIJ i (avoid I hi') (avoid J hj') (sub_left_inj.mp (hi'.trans hj'.symm))


/-- Non-arm blocks in either state have at most r−1 old vertices. -/
theorem Pattern.role_old_le [Fintype A] [Zero A] (sw : Pattern q r A) (hr : 0 < r)
    {B : Finset (Fin q × A)}
    (role : B ∈ sw.inactive ∨ (B ∈ sw.active ∧ ∀ I, B ≠ sw.arm I)) :
    (B ∩ root q A).card ≤ r-1 := by
  classical
  by_contra! h
  obtain ⟨f,hf,size⟩ := Finset.exists_subset_card_eq (show r ≤ (B ∩ root q A).card by omega)
  have inB : f ⊆ B := hf.trans Finset.inter_subset_left
  have old : f ⊆ root q A := hf.trans Finset.inter_subset_right
  rcases role with inactive | ⟨active,notArm⟩
  · have zero : degree sw.inactive f = 0 := by simp [sw.inactive_degree f size,old]
    have pos : 0 < degree sw.inactive f := Finset.card_pos.mpr ⟨B,Finset.mem_filter.mpr ⟨inactive,inB⟩⟩
    omega
  · have tf := transversal_of_subset_graph size old
    let I : {I : Finset (Fin q) // I.card = r} := ⟨f.image Prod.fst,tf.2⟩
    have inArm : f ⊆ sw.arm I := by
      rintro ⟨i,a⟩ h
      have hi : i ∈ I.val := Finset.mem_image.mpr ⟨(i,a),h,rfl⟩
      have hzero := (mem_graph.mp (old h)).2
      have inBoth : (i,a) ∈ sw.arm I ∩ root q A := by rw [sw.arm_old]; exact mem_graph.mpr ⟨hi,hzero⟩
      exact (Finset.mem_inter.mp inBoth).1
    have one : degree sw.active f = 1 := by simp [sw.active_degree f size,old]
    obtain ⟨P,hP⟩ := Finset.card_eq_one.mp one
    have uniq := Finset.eq_singleton_iff_unique_mem.mp hP
    exact notArm I ((uniq.2 B (Finset.mem_filter.mpr ⟨active,inB⟩)).trans
      (uniq.2 (sw.arm I) (Finset.mem_filter.mpr ⟨sw.arm_mem I,inArm⟩)).symm)

/-- Distinct root faces have distinct physical arms, even for r=1. -/
theorem Pattern.arm_injective [Fintype A] [Zero A] (sw : Pattern q r A) :
    Function.Injective sw.arm := by
  intro I J h
  apply Subtype.ext
  have eq := (sw.arm_old I).symm.trans ((congrArg (· ∩ root q A) h).trans (sw.arm_old J))
  simpa using congrArg (Finset.image Prod.fst) eq

open Polynomial

/-- Construct the physical pattern on a sufficiently large finite field using the
evaluations of every polynomial of degree strictly less than r. -/
theorem pattern_over_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (x : Fin q → F) (hx : Function.Injective x)
    (large : q*(q.choose r+(q.choose r)^2) < Fintype.card F) : Nonempty (Pattern q r F) := by
  classical
  let rows : Finset (Fin q → F) := Finset.univ.filter fun w =>
    ∃ p : Polynomial F, p.degree < r ∧ ∀ i, p.eval (x i) = w i
  have isRow (w : Fin q → F) : w ∈ rows ↔
      ∃ p : Polynomial F, p.degree < r ∧ ∀ i, p.eval (x i) = w i := by simp [rows]
  let evalRow (I : Finset (Fin q)) (w : Fin q → F) (i : Fin q) := (Lagrange.interpolate I x w).eval (x i)
  have inside (I : Finset (Fin q)) (hi : I.card = r) (w : Fin q → F) : evalRow I w ∈ rows := by
    exact (isRow _).mpr ⟨Lagrange.interpolate I x w, hi ▸ Lagrange.degree_interpolate_lt w hx.injOn, fun _ => rfl⟩
  have array : Orthogonal r rows := by
    intro I hi w
    refine ⟨evalRow I w, ⟨inside I hi w,fun _ hj => Lagrange.eval_interpolate_at_node w hx.injOn hj⟩,?_⟩
    rintro v ⟨member,agree⟩
    obtain ⟨p,deg,eval⟩ := (isRow v).mp member
    have eq := Lagrange.eq_interpolate_of_eval_eq w hx.injOn (hi.symm ▸ deg)
      (fun i hj => (eval i).trans (agree i hj))
    funext i
    exact (eval i).symm.trans (congrArg (fun p : Polynomial F => p.eval (x i)) eq)
  obtain ⟨z,fresh,sep⟩ := exists_separated_labels x hx large
  refine ⟨patternOfArray rows array ((isRow _).mpr ⟨0,by simp,by simp⟩) z
    (fun I => evalRow I.val z) (fun I => inside I.val I.property z) ?_ ?_⟩
  · intro I i
    exact ⟨fun h => by_contra (fun hi => fresh I.val I.property i hi h),
      fun hi => Lagrange.eval_interpolate_at_node z hx.injOn hi⟩
  · intro I J ne i ni nj
    exact sep I.val J.val I.property J.property (fun eq => ne (Subtype.ext eq)) i ni nj

/-- Lemma 8. For every q>r≥1 the pattern exists on q finite parts of equal prime size. -/
theorem exists_pattern (q r : ℕ) (_hr : 0 < r) (_hrq : r < q) :
    ∃ n : ℕ, (n+1).Prime ∧ Nonempty (Pattern q r (ZMod (n+1))) := by
  let bound := q*(q.choose r+(q.choose r)^2)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max q (bound+1))
  cases p with
  | zero => exact (Nat.not_prime_zero prime).elim
  | succ n =>
    letI : Fact (n+1).Prime := ⟨prime⟩
    have hq : q ≤ n+1 := (le_max_left _ _).trans hp
    let x (i : Fin q) : ZMod (n+1) := ZMod.finEquiv (n+1) (Fin.castLE hq i)
    have inj : Function.Injective x := by
      intro i j h
      exact Fin.ext (congrArg (fun t : Fin (n+1) => t.val) ((ZMod.finEquiv (n+1)).injective h))
    refine ⟨n,prime,pattern_over_field x inj ?_⟩
    rw [ZMod.card]
    exact (le_max_right q (bound+1)).trans hp

end DesignThresholds.Switch
