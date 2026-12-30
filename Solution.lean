module

public import VoronovskajaBernstein

@[expose] public section

open Topology Filter Real unitInterval Polynomial

namespace VoronovskajaTypeFormula

theorem voronovskaja_theorem.bernstein_operators
    (f : ℝ → ℝ) (x : ℝ) (hx : x ∈ I)
    (hf : ContDiffOn ℝ 2 f I) :
    let f'' : ℝ := iteratedDerivWithin 2 f I x
    Tendsto (fun (n : ℕ) => (n : ℝ) * (bezierBernstein n 1 f x - f x))
    atTop
    (𝓝 ((1 / 2) * x * (1 - x) * f'')) :=
  VoronovskajaBernstein.bernstein_operators_proof f x hx hf

end VoronovskajaTypeFormula
