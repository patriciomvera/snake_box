import Quick
section
namespace C3Low
open C3Affine C3Rows SnakeCross3PortColor C24Far
def bank240 : List (Nat × Nat) := [(120835711268069515,1850777739),(120839009802952843,1850777739),(120856327111090315,1850777739),(129246974410281099,1040502923),(129246975218466955,1848688779),(129248022382301323,1040502923),(129248023190487179,1848688779),(129248073921908875,1040502923)]
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem okbank240 : bank240.all (fun (m,d) => C24Far.accepted 12 m d) = true := by decide +kernel
end C3Low
end
#print axioms C3Low.okbank240
