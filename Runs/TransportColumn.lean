module

public import Runs.TransportProbeParameters

@[expose] public section
namespace Consecutive.IntegerProxy.PrimeTransport

/-- A target index and one sign channel. -/
abbrev Column (P : ProbeParameters) := P.Target × Fin P.σ.n

end Consecutive.IntegerProxy.PrimeTransport
