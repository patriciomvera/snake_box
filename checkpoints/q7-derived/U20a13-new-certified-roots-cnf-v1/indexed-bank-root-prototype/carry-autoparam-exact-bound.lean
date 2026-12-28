namespace Probe
def Valid (f : Nat → Bool) (m : Nat) : Prop := m = m
def total (t p d : Nat) : Nat → Bool := fun _ => true
theorem carry {t p d m : Nat} (h : Valid (total t p d) m) (bound : m < 2^5722) : m < 2^5722 := bound
private theorem c {t p d m : Nat} (h : Valid (total t p d) m) (bound : m < 2^5722 := by decide +kernel) : m < 2^5722 := carry h bound
theorem exact : 0x70000000000000 < 2^5722 := c (show Valid (total 1 2 3) 0x70000000000000 from rfl)
#print axioms exact
end Probe
