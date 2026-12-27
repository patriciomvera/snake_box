import P40112Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40112.loadBase
