module

public import DesignThresholds.TypeResidual

@[expose] public section

/-! Ridge degrees and the one-coordinate line sums on a face type agree.
The correspondence includes the empty ridge at rank one. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V : Type} [Fintype ι] [Fintype V] [Nonempty V]

omit [Fintype ι] [Nonempty V] in
theorem erase_line (I : Finset ι) (i : I) (C : (I→V)→ℕ) (w : I→V) :
    (∑ v∈univ.filter (fun v => Peaks.agrees ({i}ᶜ) v w),C v)=
      marginal (erase_subset i.val I) C (restrict (erase_subset i.val I) w) := by
  unfold marginal
  apply sum_congr _ fun _ _ => rfl
  ext v
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h;funext j;apply h;apply mem_compl.mpr;intro hj;exact (mem_erase.mp j.property).1 (congrArg Subtype.val (mem_singleton.mp hj))
  · intro h j hj
    have ne : j.val≠i.val := fun eq => (mem_compl.mp hj) (mem_singleton.mpr (Subtype.ext eq))
    exact congrFun h ⟨j.val,mem_erase.mpr ⟨ne,j.property⟩⟩

omit [Fintype ι] [Nonempty V] in
theorem lines_of_ridges {s B : ℕ} (C : Rows ι V ℕ)
    (ridge : ∀ (J K : Finset ι) (h : K⊆J),J.card=s+1 → K.card=s → ∀ u,marginal h (C J) u≤B*Fintype.card V)
    (I : Finset ι) (rank : I.card=s+1) : lineBound (C I) B := by
  intro i w
  have h := (erase_line I i (C I) w).le.trans (ridge I _ _ rank (by rw [card_erase_of_mem i.property,rank];omega) _)
  convert h using 1
  congr 1
  ext v;simp [Peaks.agrees]

theorem ridges_of_lines {s B : ℕ} (room : s<Fintype.card ι) (L : (ι→V)→ℕ)
    (line : ∀ (I : Finset ι),I.card=s+1 → lineBound (project I L) B)
    (K : Finset ι) (rank : K.card=s) (u : K→V) : project K L u≤B*Fintype.card V := by
  obtain ⟨j,_,out⟩ := not_subset.mp (show ¬(univ : Finset ι)⊆K from fun h => by
    have n := card_le_card h;rw [card_univ,rank] at n;omega)
  let I := insert j K
  have hi : j∈I := mem_insert_self ..
  have dif : I.erase j=K := erase_insert out
  let v := full K u
  let w (a : I) := v a.val
  have h := line I (by simp [I,out,rank]) ⟨j,hi⟩ w
  have h' : marginal (erase_subset j I) (project I L) (restrict (erase_subset j I) w)≤B*Fintype.card V := by
    rw [←erase_line I ⟨j,hi⟩]
    convert h using 1
    congr 1
    ext v;simp [Peaks.agrees]
  rw [marginal_project] at h' 
  have eq : restrict (erase_subset j I) w=(fun a : I.erase j => v a.val) := rfl
  rw [eq] at h'
  have transport := congrArg (fun T : Finset ι => project T L (fun i => v i.val)) dif
  change project (I.erase j) L (fun i => v i.val)=project K L (fun i => v i.val) at transport
  rw [show (fun a : K => v a.val)=u from funext (full_eq K u)] at transport
  exact transport.ge.trans h'

end DesignThresholds.PartiteList
