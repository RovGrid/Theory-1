"""Regression and rejection checks for the two finite interpretation rules."""
import math
import unittest

from closed_nat import Blocked, Compiler, Store, base_header, num, value


class Finite(unittest.TestCase):
    def setUp(self):
        self.c=Compiler(Store(),base_header())
        self.u=self.c.units

    def test_zero_one_composite_prime_and_power(self):
        for n in (0,1,2,3,4,12,25,36,37,1024):
            r,_=self.c.norm(('units',num(n)))
            self.assertEqual(value(r),sum(math.gcd(k,n)==1 for k in range(n)))

    def test_count_interval(self):
        for start,size,expected in [(0,0,0),(0,2,0),(2,1,1),(0,20,8),(20,20,4),(40,1,0)]:
            x=('primeCount',num(start),num(size))
            r,_=self.c.norm(x)
            self.assertEqual(value(r),expected)
        self.assertEqual(value(self.c.norm(('primeCount',num(0),('add',num(20),num(20))))[0]),12)

    def test_square_divisor_boundary(self):
        for composite in (0,1,4,9,25,49,121,961):
            self.assertRaises(Blocked,self.u.prime,composite)

    def test_forged_factor(self):
        self.u.hints[30]=6
        self.assertRaises(Blocked,self.u.factors,30)
        self.u.hints[30]=7
        self.assertRaises(Blocked,self.u.factors,30)

    def test_false_equalities(self):
        self.assertRaises(Blocked,self.c.nat_equal,('units',num(12)),num(5))
        self.assertRaises(Blocked,self.c.nat_equal,('primeCount',num(0),num(20)),num(9))

    def test_bad_witness(self):
        self.assertRaises(Blocked,self.u.nondiv,12,3)
        self.assertRaises(Blocked,self.u.product,4,3,13)

    def test_over_limit(self):
        self.assertRaises(Blocked,self.c.norm,('units',num(1025)))
        self.assertRaises(Blocked,self.c.norm,('primeCount',num(1499),num(2)))

    def test_forged_range_definition(self):
        name=('fake',)
        self.c.s.decls[name]=('def',496,999,())
        self.assertRaises(Blocked,self.u.match_range,('const',name,()),[1,2])


if __name__=='__main__':
    unittest.main()
