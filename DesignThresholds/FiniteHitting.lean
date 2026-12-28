module

public import DesignThresholds.MarkedHistory
public import DesignThresholds.PaidHistory
public import DesignThresholds.FiberSum

@[expose] public section

/-! Sum the residual completion estimates over the disclosed low-star histories,
then average over the auxiliary priority to recover the original uniform order. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V]

theorem finite_hitting (Q F : Finset (Finset V)) (r n lam : ℕ) (b : ℝ) (P : Rates)
    (shape : ∀e∈F,e.card=r) (lp : 1≤lam) (δ : ℝ) (dn : 0≤δ)
    (charge : ∀ L (y : Q→Mark),GoodHistory Q F L r n lam ⌈b*Real.log n⌉₊ y → ∀R : LowRepair Q F L lam,
      let D := Q\L.biUnion (star Q)
      let U := configs D (F\L) (star Q) (need Q L ⌈b*Real.log n⌉₊ y)
      let w := fun C=>Bernoulli.weight D C P.core
      Dependent.failure w U id Q F ∅ R.residual P.aux ≤ Dependent.mass w U*δ) :
    1-Bulk.Product.prob (P.law Q) (abort Q F r n lam b P)-δ≤fraction Q F lam := by
  let stop := abort Q F r n lam b P
  let law := P.law Q
  let t := ⌈b*Real.log n⌉₊
  let tag := historyTag Q F t
  rw [sub_sub]
  apply fraction_of_bands Q F lam P.weight P.nonneg P.total arrivalBand _
  intro priority
  let good (x : Q→Mark) := Good Q F lam (order priority arrivalBand x)
  rw [←sub_sub]
  apply sum_histories law tag stop good dn
  rintro _ ⟨z,rfl,live⟩
  let L := (tag z).1
  let y := (tag z).2
  let H := L.biUnion (star Q)
  let D := Q\H
  let ok := enough (F\L) (star Q) (need Q L t y)
  have hist : GoodHistory Q F L r n lam t y := historyTag_good P shape z live
  obtain ⟨R,finish⟩ := hist.repair shape lp priority
  have paid := paid_history P H F y ok R.residual δ (charge L y hist R)
  have key (x : Q→Mark) : tag x=tag z ↔ pinned H y x ∧ ok (flags D x Prod.fst) :=
    historyTag_configs x z
  have den : (fun x=>tag x=tag z)=(fun x=>pinned H y x ∧ ok (flags D x Prod.fst)) :=
    funext fun x=>propext (key x)
  apply le_trans _ (paid.trans_eq (congrArg (fun G=>Bulk.Product.prob law G*δ) den.symm))
  apply Bulk.Product.prob_le_of_imp
  rintro x ⟨same,run,bad⟩
  obtain ⟨pin,enoughCore⟩ := (key x).mp same
  refine ⟨pin,enoughCore,fun solution=>bad (finish x pin ?_ ?_ solution)⟩
  · intro i hit
    exact bits_early (c:=P.core) (a:=P.aux) (m:=P.early) (l:=P.late)
      (fun zero=>run (Or.inr (Or.inr ⟨i,zero⟩))) hit
  · exact fun ready=>run (Or.inr (Or.inl ready))

end DesignThresholds.Process.Arrival
