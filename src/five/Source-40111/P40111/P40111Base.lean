import P40111Checker
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftCoreM P40111.loadBase
