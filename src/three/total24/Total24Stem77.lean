import Total24
namespace C24
open SnakePairProgram
set_option maxRecDepth 28000
set_option maxHeartbeats 800000000
def root308 : State × Nat := (⟨44,233953208378332160,13835146018359902347,6⟩,233916855775134720)
def list308 : List Nat := []
theorem cover308 : (collect 15 root308.1 root308.2).all list308.contains = true := by
  decide +kernel
#print axioms cover308
def root309 : State × Nat := (⟨42,233953208378332160,13835132824220369035,6⟩,233943295593811968)
def list309 : List Nat := []
theorem cover309 : (collect 15 root309.1 root309.2).all list309.contains = true := by
  decide +kernel
#print axioms cover309
def root310 : State × Nat := (⟨38,233953208378332160,13835128701051764875,6⟩,233953122478986240)
def list310 : List Nat := [13910321209239966859, 13917050220401955979, 13917613170353280139, 13920146445095437451, 14061727258917508235]
theorem cover310 : (collect 15 root310.1 root310.2).all list310.contains = true := by
  decide +kernel
#print axioms cover310
def root311 : State × Nat := (⟨56,310554259071702016,12754194146860761227,6⟩,22041308414874624)
def list311 : List Nat := []
theorem cover311 : (collect 15 root311.1 root311.2).all list311.contains = true := by
  decide +kernel
#print axioms cover311
end C24
