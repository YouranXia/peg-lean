import OrderA.Model
namespace OrderA
noncomputable section
def av (i : ℕ) := (lam + mu*al^i)/6
def dv (i : ℕ) := (mu + lam*al^i)/12
def evenT (i j : ℕ) (u z : ℝ) : ℝ :=
  av i * av j + u * dv i * dv j + z * ((1-al^i)*(1-al^j)/360)
def oddT (i j : ℕ) (u z : ℝ) : ℝ :=
  let h := fun n : ℕ => ((5+3*p)+(7*p-15)*al^n)/24
  let l := fun n : ℕ => ((3*p-5)+2*p*al^n)/60
  let k := fun n : ℕ => (2-(3-p)*al^n)/12
  (16/5)*h i*h j + 5*u*l i*l j + z*k i*k j
end
end OrderA
