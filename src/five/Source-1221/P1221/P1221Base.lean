import P1221Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P1221.loadBase
