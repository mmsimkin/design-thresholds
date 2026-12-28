module

public import DesignThresholds.OrdinaryThreshold
public import DesignThresholds.PartiteStaticTemplate
public import DesignThresholds.PartiteThreshold

@[expose] public section

/-! The sharp threshold for ordinary and transversal designs at every fixed
positive rank and multiplicity. -/
noncomputable section
namespace DesignThresholds
namespace Precover.Partite

theorem partite_installation {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    InstallationInput q r lam := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let s := q-(h+1)
  have hs : 0<s := Nat.sub_pos_of_lt rq
  have eq : h+1+s=q := by dsimp [s];omega
  rw [←eq]
  apply Higher.installation_of_template h s lam hs hl
  exact ⟨240,PartiteList.partite_template (h+1+s) h (by omega)⟩

theorem partite_robust {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    Robust.PartiteInput q r lam := by
  have all := partite_robust_of_installations (q-r) lam (by omega) hl r hr
    (fun k hk _=>partite_installation hk (by omega) hl)
  rwa [show q-r+r=q by omega] at all

theorem partite_sharp {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    PartiteSharp q r lam := partiteSharp_of_robust hr rq hl (partite_robust hr rq hl)

end Precover.Partite

/-- Theorem 1 on the original two probability laws. -/
theorem main_theorem : MainTarget := fun _ _ _ hr rq hl =>
  ⟨Precover.ordinary_sharp hr rq hl,Precover.Partite.partite_sharp hr rq hl⟩

end DesignThresholds
