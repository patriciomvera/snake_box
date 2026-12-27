import Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM OrbitCert.loadBase
