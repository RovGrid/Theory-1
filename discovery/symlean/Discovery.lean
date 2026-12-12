import CAS

#cas [factor] (108*x^3 - 224*x^2 + 16*x)
#cas [derive x] (4*x^3 + 4*x)

example (x : ℝ) : 108*x^3 - 224*x^2 + 16*x = 4*x*(x-2)*(27*x-2) := by ring

-- Sum and product of the two normalized projector traces.
#cas [factor] (25600*x^2 - 11680*x + 1332)
example (x : ℝ) : 25600*x^2 - 11680*x + 1332 = (160*x-36)*(160*x-37) := by ring

-- Centered minimal polynomial: two normalized traces are one unit apart.
#cas [factor] ((320*x-73)^2-1)
example (x : ℝ) :
    (320*x-73)^2-1 = 4*(25600*x^2-11680*x+1332) := by ring

-- Rational unit-circle parametrization in the meridional plane.
example (t : ℝ) :
    (1-t^2)^2+4*t^2 = (1+t^2)^2 := by ring

-- Hopf sphere identity before dividing by the squared norm.
example (a b c d : ℝ) :
    (2*(a*c+b*d))^2+(2*(a*d-b*c))^2+
    (a^2+b^2-c^2-d^2)^2 = (a^2+b^2+c^2+d^2)^2 := by ring
