module

public import DesignThresholds.PartiteMultiBalance
public import DesignThresholds.NamedCopies
public import DesignThresholds.Demand

@[expose] public section

/-! Signed balance of the two simple copies on genuine physical partite labels. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Template.Copies ReservePattern
open scoped Classical
variable {q r n : ℕ}
local notation "Face" => Row (Fin q) (Fin n)

def projectZ (type : Finset (Fin q)) (u : Face) : (Face→ℤ) →+ ℤ where
  toFun w := ∑e∈star ((partite q n type.card).filter (fun e=>e.image Prod.fst=type)) u,w e
  map_zero' := by simp
  map_add' _ _ := sum_add_distrib

def balancedGroup (q r n : ℕ) : AddSubgroup (Row (Fin q) (Fin n)→ℤ) where
  carrier := {w | ∀ j<r,∀u∈partite q n j,∀I∈ordinary q r,∀J∈ordinary q r,
    u.image Prod.fst⊆I → u.image Prod.fst⊆J → projectZ I u w=projectZ J u w}
  zero_mem' := fun _ _ _ _ _ _ _ _ _ _=>by simp
  add_mem' := by
    intro a b ha hb j small u sz I hI J hJ sub inc
    simp only [map_add,ha j small u sz I hI J hJ sub inc,hb j small u sz I hI J hJ sub inc]
  neg_mem' := by
    intro a ha j small u sz I hI J hJ sub inc
    simp only [map_neg,ha j small u sz I hI J hJ sub inc]

theorem z_of_nat (w : Face→ℕ) : (fun e=>(w e:ℤ))∈balancedGroup q r n ↔ Robust.Balanced q r n w := by
  have cast (I) (u) : projectZ I u (fun e=>(w e:ℤ))=(Robust.projection w I u:ℤ) := by
    simp [projectZ,Robust.projection]
  constructor
  · intro right j small u sz I hI J hJ sub inc
    exact_mod_cast (cast I u).symm.trans ((right j small u sz I hI J hJ sub inc).trans (cast J u))
  · intro right j small u sz I hI J hJ sub inc
    rw [cast,cast,right j small u sz I hI J hJ sub inc]

theorem balanced_congr_rows {a b : Face→ℤ} (ha : a∈balancedGroup q r n)
    (eq : ∀e∈partite q n r,a e=b e) : b∈balancedGroup q r n := by
  have bounds (I) (hI:I∈ordinary q r) (u : Face) : projectZ I u a=projectZ I u b := by
    apply sum_congr rfl
    intro e he
    exact eq e ((mem_ordinary.mp hI) ▸ (mem_filter.mp (mem_filter.mp he).1).1)
  intro j small u sz I hI J hJ sub inc
  rw [←bounds I hI,←bounds J hJ]
  exact ha j small u sz I hI J hJ sub inc

theorem boundary_balanced {Q : Face} (hq : Q∈partite q n q) :
    indicator (Q.powersetCard r)∈balancedGroup q r n := by
  apply balanced_congr_rows ((z_of_nat (degree {Q})).mpr (Robust.balanced_degree (singleton_subset_iff.mpr hq)))
  intro e he
  by_cases sub : e⊆Q <;> simp [degree,filter_singleton,indicator,(mem_partite.mp he).1,mem_powersetCard,sub]

theorem copy_balanced (root : Finset (Fin q)) (rank : root∈ordinary q r) (p : Position q↪Fin q×Fin n)
    (colored : ∀x,(p x).1=x.1) (pos : Bool) :
    (fun e=>indicator (familyMap p (Named.gadget root r pos)) e-(if pos then (1:ℤ) else -1)*indicator {(fixed root).map p} e)
      ∈balancedGroup q r n := by
  have valid (f) : (block root f).map p∈partite q n q := by
    refine mem_partite.mpr ⟨(card_map _).trans (card_block root f),?_⟩
    have types : ((block root f).map p).image Prod.fst=univ := by
      calc
        _ = (block root f).image Prod.fst := by rw [map_eq_image,image_image];exact image_congr (fun x _=>colored x)
        _ = _ := face_parts root f univ
    simp [types]
  let R := (block root root).map p
  let family := (ordinary q r).erase root
  cases pos with
  | false =>
    have eq : (fun e=>indicator (familyMap p (Named.gadget root r false)) e-(if false then (1:ℤ) else -1)*indicator {(fixed root).map p} e)=indicator (R.powersetCard r) := by
      funext e;simpa [Named.gadget] using (placed_identities root p rank e).1
    rw [eq]
    exact boundary_balanced (valid root)
  | true =>
    have eq : (fun e=>indicator (familyMap p (Named.gadget root r true)) e-(if true then (1:ℤ) else -1)*indicator {(fixed root).map p} e)=
        (∑ f∈family,indicator (((block root f).map p).powersetCard r))-indicator (R.powersetCard r) := by
      funext e;simpa [Named.gadget,Finset.sum_apply,Pi.sub_apply] using (placed_identities root p rank e).2
    rw [eq]
    exact (balancedGroup q r n).sub_mem ((balancedGroup q r n).sum_mem (fun f _=>boundary_balanced (valid f))) (boundary_balanced (valid root))

end DesignThresholds.PartiteLift
