import G25Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM CertG25.loadBase
