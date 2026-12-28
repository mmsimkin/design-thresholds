module

public import DesignThresholds.RootedReserve
public import DesignThresholds.UnrootedReserve

@[expose] public section

/-! The unrooted two-test estimate for the actual depth-two extension pattern. -/
noncomputable section
namespace DesignThresholds.ReservePattern

variable {q : ℕ} (root : Finset (Fin q)) (r : ℕ)

/-- Only positions that occur in a block belong to the domain of an assignment. -/
abbrev domain := fixed root ∪ free root r

def testsShape := (required root r).image (coordinates (domain root r))

private theorem restore {T : Finset (Position q)} (hr : root.card = r) (ht : T ∈ required root r) :
    (coordinates (domain root r) T).image Subtype.val = T := by
  ext x
  simp only [Finset.mem_image,coordinates,Finset.mem_filter,Finset.mem_attach,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  · intro h
    exact ⟨⟨x,required_subset_positions root r hr ht h⟩,h,rfl⟩

theorem testsShape_card (hr : root.card = r) :
    (testsShape root r).card = q.choose r*(q.choose r-1) := by
  rw [testsShape, Finset.card_image_of_injOn, card_required]
  intro X hX Y hY eq
  rw [← restore root r hr hX,← restore root r hr hY,eq]

theorem testsShape_rank (hr : root.card = r) {R : Finset ↥(domain root r)} (hR : R ∈ testsShape root r) :
    R.card = r ∧ (R.image (fun i => i.val.1)).card = r := by
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hR
  have eq := restore root r hr hT
  have rank := required_rank root hT
  constructor
  · rw [← Finset.card_image_of_injective _ Subtype.val_injective,eq]
    exact rank.1
  · rw [← eq,Finset.image_image] at rank
    exact rank.2

/-- The two tests on positions may be chosen after viewing the sampled faces.
In the partite case n below is the total number of vertices. For fixed q this
changes the n^(m−1/4) and exponential bounds by constants alone. -/
theorem unrooted_physical (hr : root.card = r) (hrpos : 1 ≤ r) :
    let m := r+(q-r)*q.choose r
    ∃ c > (0:ℝ), ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (Q : Finset (Finset V)) (A : Finset (↥(domain root r) → V)) (p : ℝ),
      N₀ ≤ Fintype.card V → 0 ≤ p → p ≤ 1 → (∀ e ∈ Q, e.card = r) →
      (∀ f ∈ A, Function.Injective f) → (∀ f ∈ A, Pattern.requirements (testsShape root r) f ⊆ Q) →
      let n : ℝ := Fintype.card V
      Bernoulli.prob Q p (fun H => ∃ S : Finset ↥(domain root r), S.card < r ∧
        ∃ T : Finset ↥(domain root r), T.card < r ∧
          Pattern.twoTestFailure A (testsShape root r) S T p (n^((m:ℝ)-1/4)) H)
        ≤ Real.exp (-c*n^((r:ℝ)-1/2)) := by
  intro m
  obtain ⟨c,hc,N₀,tail⟩ := Pattern.unrooted_reserve m r hrpos (Nat.le_add_right ..)
  refine ⟨c,hc,N₀,?_⟩
  intro V _ _ Q A p large hp hp' rank inj inside
  have size : Fintype.card ↥(domain root r) = m := by
    rw [Fintype.card_coe,domain,← positions_eq root hr,card_positions root hr]
  exact tail size large Q A (testsShape root r) (fun R hR => (testsShape_rank root r hr hR).1)
    rank inj inside p hp hp'

/-- All ordinary injections; in a partite assignment each named position
keeps its original part. No reserve bits enter the choice of either pool. -/
def ordinaryPool (n : ℕ) := (Finset.univ : Finset (↥(domain root r) → Fin n)).filter Function.Injective

def partitePool (n : ℕ) := (Finset.univ : Finset (↥(domain root r) → Fin q × Fin n)).filter
    (fun f => Function.Injective f ∧ ∀ i, (f i).1 = i.val.1)

/-- The probability statement shared by the two physical host models. -/
def Discrepancy {V : Type*} [DecidableEq V] (Q : Finset (Finset V))
    (A : Finset (↥(domain root r) → V)) (n : ℕ) (p c : ℝ) : Prop :=
  let m := r+(q-r)*q.choose r
  Bernoulli.prob Q p (fun H => ∃ S : Finset ↥(domain root r), S.card < r ∧
    ∃ T : Finset ↥(domain root r), T.card < r ∧ Pattern.twoTestFailure A (testsShape root r) S T p
      ((n:ℝ)^((m:ℝ)-1/4)) H) ≤ Real.exp (-c*(n:ℝ)^((r:ℝ)-1/2))

/-- The unrooted estimate on ordinary vertices and on all q labelled parts.
The partite bound is written in terms of the total qn vertices. -/
theorem unrooted_ordinary_partite (hr : root.card = r) (hrpos : 1 ≤ r) (hrq : r < q) :
    ∃ c > (0:ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Discrepancy root r (ordinary n r) (ordinaryPool root r n) n p c ∧
      Discrepancy root r (partite q n r) (partitePool root r n) (q*n) p c := by
  classical
  obtain ⟨c,hc,N₀,bound⟩ := unrooted_physical.{0} root r hr hrpos
  refine ⟨c,hc,N₀,?_⟩
  intro n hn p hp hp'
  constructor
  · have h := bound (ordinary n r) (ordinaryPool root r n) p (by simpa using hn) hp hp'
      (fun _ he => mem_ordinary.mp he) (fun f hf => (Finset.mem_filter.mp hf).2) (by
        intro f hf e he
        obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp he
        exact mem_ordinary.mpr ((Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2).trans
          (testsShape_rank root r hr hR).1))
    simpa only [Discrepancy,Fintype.card_fin] using h
  · have hqn := hn.trans (Nat.le_mul_of_pos_left n (by omega : 0 < q))
    have h := bound (partite q n r) (partitePool root r n) p (by simpa using hqn) hp hp'
      (fun _ he => (mem_partite.mp he).1) (fun f hf => (Finset.mem_filter.mp hf).2.1) (by
        intro f hf e he
        obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp he
        have spec := (Finset.mem_filter.mp hf).2
        obtain ⟨rank,parts⟩ := testsShape_rank root r hr hR
        apply mem_partite.mpr
        refine ⟨(Finset.card_image_of_injective _ spec.1).trans rank,?_⟩
        rw [Finset.image_image]
        exact (congrArg Finset.card (Finset.image_congr (fun i _ => spec.2 i))).trans parts)
    simpa only [Discrepancy,Fintype.card_prod,Fintype.card_fin] using h

end DesignThresholds.ReservePattern
