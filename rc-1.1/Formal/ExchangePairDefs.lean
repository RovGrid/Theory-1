import ExchangeBridgeBase
namespace ROVGRID.ExchangeBridge
def wordPair (h : Fin 256) (t : Fin 8) (c : ℕ) := (fword h c,fword h (gword t c))
def upperPair (h : Fin 256) (t : Fin 8) (u : ℕ) := (fupper h u,fupper h (gupper h t u))

end ROVGRID.ExchangeBridge
