import P40353Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40353.loadBase
