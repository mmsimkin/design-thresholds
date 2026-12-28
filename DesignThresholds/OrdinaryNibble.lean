module

public import DesignThresholds.BulkPacking
public import RefinedAbsorption.Pending.Theorem28

@[expose] public section

/-! Application of Juan Pablo Traverso Gianini's Lean formalization of the
Delcourt–Postle nibble with reserves. See vendor/refined-absorption/PROVENANCE.md. -/
namespace DesignThresholds.Bulk

/-- The reserve matching theorem at the §2 exponent, with constants uniform in
the labelled copy hypergraph and no external matching hypothesis. -/
theorem reserveNibble (d : ℕ) (hd : 2 ≤ d) : ReserveNibbleInput d :=
  reserveNibble_of_faithful RefinedAbsorption.Pending.theorem_2_8 d hd

/-- Conditional only on the finite §2 sampling and degree events in Ready. -/
theorem ordinary_packing_of_ready (q r : ℕ) (hr : 0 < r) (hrq : r < q) :
    ∃ N : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1/4 ∧ ∀ D : ℝ, (N:ℝ) ≤ D →
    ∀ (n : ℕ) (m : Finset (Fin n) → ℕ) (Y : Finset (Finset (Fin n))), (∀ f ∈ Y, 0 < m f) →
    ∀ (bad S main ord res : Finset (Finset (Fin n)))
      (edge : Finset (Fin n) → Finset (Finset (Fin n) × ℕ)) (b k lam : ℕ),
    Ready (fun t => t.powersetCard r) Prod.fst (fun f => (f,0)) edge
      (demandCopies (ordinary n r) Y m) (reserveCopies Y m) bad S main ord res (q.choose r) b k lam D ξ →
    ∃ packing ⊆ main ∪ (ord ∪ res), ∃ leftover ⊆ Y, ∀ f ∈ ordinary n r,
      degree packing f = m f - if f ∈ leftover then 1 else 0 :=
  ordinary_repair_and_pack RefinedAbsorption.Pending.theorem_2_8 q r hr hrq

end DesignThresholds.Bulk
