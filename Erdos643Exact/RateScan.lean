module

public import Erdos643Exact.PriceQuote

-- Astra compiled these files with Lean's default options (auto-bound implicits on).
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Three scan shapes. The first uses only the maximum degree of
the whole graph. The last uses only the degree at x and a uniform
upper bound away from x. -/

@[expose] public section

noncomputable section
open Finset
namespace Furedi.Small.Four
open Spectral Columns Weighted

variable {n v w h u z b k d i j l x y P Q hi lo S A R J L : ℕ}

inductive Shape where
  | whole
  | grid (cap : ℕ)
  | fixed (cap : ℕ)

def Prices.rows (p : Prices) (n lo hi : ℕ) : Shape → Bool
  | .whole => scan (fun i => p.check (p.floor i i) (max i ((n-1)/4)) 0 0
      (p.quote n hi 0 (bothMin n hi i) 0 0)) (n-3+1)
  | .grid u => peakOK n lo u &&
      scan (fun w => scan (fun h => p.fit (n-1) w h
        (p.quote n hi w (bothMin n hi (max w h)) (starMin n lo h) (outMin n hi w)))
          (u+1)) (n-3+1)
  | .fixed u => peakOK n lo u &&
      scan (fun w => p.fit (n-1) w u
        (p.quote n hi w 0 0 (outMin n hi w))) (n-3+1)

lemma Prices.rows_sound {p : Prices} {shape : Shape}
    (hv : p.rates.valid) (hp : 0 < p.pair)
    (he : p.rows n lo hi shape = true) : p.rates.allPairs n lo hi := by
  intro w h P Q a
  obtain ⟨g₁,g₂,g₃⟩ := a.minima
  have e := a.left
  cases shape with
  | whole =>
    have t := a.right
    have f := scan_ok he (i := max w h) (by omega)
    exact ⟨_,p.quote_mono n hi (Nat.zero_le _) g₁ (Nat.zero_le _) (Nat.zero_le _),
      Prices.whole hv hp f le_rfl⟩
  | grid u =>
    rw [rows,Bool.and_eq_true] at he
    have k := a.cap he.1
    have fw := scan_ok he.2 (i := w) (t := n-3+1) (by omega)
    have f := scan_ok fw (i := h) (t := u+1) (by omega)
    exact ⟨_,p.quote_mono n hi le_rfl g₁ g₂ g₃,Prices.fit_sound hv hp f le_rfl⟩
  | fixed u =>
    rw [rows,Bool.and_eq_true] at he
    have f := scan_ok he.2 (i := w) (by omega)
    exact ⟨_,p.quote_mono n hi le_rfl (Nat.zero_le _) (Nat.zero_le _) g₃,
      Prices.fit_sound hv hp f (a.cap he.1)⟩

end Furedi.Small.Four
