import FourPart014
set_option maxHeartbeats 0
set_option maxRecDepth 65536
run_cmd Lean.Elab.Command.liftCoreM (OrbitCert.loadProof "parts/015")
