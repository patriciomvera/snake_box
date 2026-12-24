# Packed replay and exact links

Fixed ledger 27/40. All results here are component checks on Linux Lean 4.33.1. No standalone checker verdict is claimed.

Profiles11.lean imports FinalTriples, V36a33Closed and SevenParents. It supplies both triple exclusions and the V group and proves both exact profile expressions from the eleven Done statements in seven-imports.json. Each Reuse file imports BindGROUP and GROUPRefutation. It proves the exact corresponding Done statement through the packed seed equivalence and archived witness link. These eleven imports reuse the old checked refutations. Only U60a21 also ran a new 512-step window with live outputs, after matching all ten archived part hashes. The 733380 live resolution operations in this group alone would use 5500350 hex characters at 30 bits per operation, before spill or proof overhead. The present format cannot deliver even that single group in one 4 MiB file.

For private replay put the matching archived objects on LEAN_PATH and compile Replay, Store, Interface and Over in that order using lean -j1 -s65536 -o NAME.olean NAME.lean. Compile BindGROUP the same way and run lean -j1 -s65536 ReuseGROUP.lean for each group with its matching Refutation objects. Run lean -j1 -s65536 First.lean for U60a21 and lean -j1 -s65536 Profiles11.lean for the join. The receipt timings exclude archive extraction. Compiled objects and private proofs are excluded from Git.

For C4, Full033556.lean checks all 13602 resolutions in windows of at most 512 and applies the actual model and link at ordered ports [0,30,38,56]. Run lean -j1 -s65536 Full033556.lean with Z033556Model, Z033556Link and Over on LEAN_PATH. No old refutation import is used in that file. This ordered exclusion does not by itself prove either public C4 obligation.
