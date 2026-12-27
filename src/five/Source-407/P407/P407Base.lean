import P407Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P407.loadBase
