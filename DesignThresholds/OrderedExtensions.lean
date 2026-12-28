module

public import DesignThresholds.BulkExtensions
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! Ordered label extensions of a fixed good physical ground. -/
noncomputable section
namespace DesignThresholds.Bulk.Extension
open Finset Cascade
open scoped Classical
variable {P V : Type*} [DecidableEq P] [Fintype P] [DecidableEq V] [Fintype V]

def ordered (P : Type*) [DecidableEq P] [Fintype P] (records : Finset (Finset V)) (Q : Finset V) :=
  (univ : Finset (P→V)).filter fun f => Function.Injective f ∧ (∀ i, f i∉Q) ∧ Survives records (Q∪univ.image f)

/-- Every clean enlarged ground supplies all v! bijections of the variable
positions to its new labels. Thus ordering recovers the entire leading term. -/
theorem ordered_layer (records : Finset (Finset V)) (Q : Finset V) :
    (Fintype.card P).factorial*(layer records Q (Fintype.card P)).card ≤ (ordered P records Q).card := by
  classical
  let sites := layer records Q (Fintype.card P)
  have inLayer (S : ↥sites) := (mem_filter.mp S.property).2
  have sizes (S : ↥sites) : (S.val \ Q).card=Fintype.card P := by
    rw [card_sdiff_of_subset (inLayer S).1,(inLayer S).2.1]
    omega
  let ren (S : ↥sites) : P ≃ ↥(S.val \ Q) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,sizes S])
  let assign (u : ↥sites × Equiv.Perm P) (i : P) : V := (ren u.1 (u.2 i)).val
  have images (u : ↥sites × Equiv.Perm P) : univ.image (assign u)=u.1.val \ Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (ren u.1 (u.2 i)).property
    · intro hx
      let i := u.2.symm ((ren u.1).symm ⟨x,hx⟩)
      exact mem_image.mpr ⟨i,mem_univ _,by simp [assign,i]⟩
  have full (u : ↥sites × Equiv.Perm P) : Q∪univ.image (assign u)=u.1.val := by
    rw [images,union_sdiff_of_subset (inLayer u.1).1]
  have allowed (u : ↥sites × Equiv.Perm P) : assign u∈ordered P records Q :=
    mem_filter.mpr ⟨mem_univ _,fun i j eq => u.2.injective ((ren u.1).injective (Subtype.ext eq)),
      fun i => (mem_sdiff.mp (ren u.1 (u.2 i)).property).2,(full u).symm ▸ (inLayer u.1).2.2⟩
  let code (u : ↥sites × Equiv.Perm P) : ↥(ordered P records Q) := ⟨assign u,allowed u⟩
  have inj : Function.Injective code := by
    rintro ⟨S,f⟩ ⟨T,g⟩ eq
    have ae := congrArg Subtype.val eq
    change assign (S,f)=assign (T,g) at ae
    have ident : S=T := Subtype.ext ((full (S,f)).symm.trans ((congrArg (fun a => Q∪univ.image a) ae).trans (full (T,g))))
    subst T
    have fg : f=g := Equiv.ext (fun i => (ren S).injective (Subtype.ext (congrFun ae i)))
    rw [fg]
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,mul_comm,sites] using Fintype.card_le_of_injective code inj

theorem ordered_bound (records : Finset (Finset V)) (Q : Finset V) (live : Survives records Q)
    {b M : ℝ} (hb : 0≤b) (hm : 0≤M) (load : ∀ T,extensionLoad records T≤b)
    (step : M≤Fintype.card V-(Q.card+Fintype.card P:ℕ)-(2:ℝ)^(Q.card+Fintype.card P)*b) :
    M^(Fintype.card P)≤(ordered P records Q).card := by
  have base := layer_bound records Q (Fintype.card P) live hb hm load step
  exact base.trans (by exact_mod_cast ordered_layer (P:=P) records Q)

end DesignThresholds.Bulk.Extension
