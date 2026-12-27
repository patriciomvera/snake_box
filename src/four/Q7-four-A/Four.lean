import Reuse
import Rows003456
import Rows012447
import Rows013446
import Rows012456
import Rows033455
import Rows123444
import Rows344456
import Rows112446
import Rows133445
namespace Census
open SnakeAllCrossings Batch

theorem nine (B : Nat → Prop) : ∀ v ∈ targets, SetClosed v B :=
  (consAll (fun u eq => Q7.Orbit003456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit012447.setDonor u eq B) (consAll (fun u eq => Q7.Orbit013446.setDonor u eq B) (consAll (fun u eq => Q7.Orbit012456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit033455.setDonor u eq B) (consAll (fun u eq => Q7.Orbit123444.setDonor u eq B) (consAll (fun u eq => Q7.Orbit344456.setDonor u eq B) (consAll (fun u eq => Q7.Orbit112446.setDonor u eq B) (consAll (fun u eq => Q7.Orbit133445.setDonor u eq B) (by simp))))))))))

theorem otherBudgets :
    PhysicalBudgetExcluded (fun n => 4 ≤ n ∧ n ≤ 26 ∧ n ≠ 22 ∧ n ≠ 24) :=
  remaining_of_nine (nine _)

theorem four_crossings_impossible : ¬ CaseWitness 4 :=
  four_of_other_budgets otherBudgets

#check four_crossings_impossible
#print axioms nine
#print axioms otherBudgets
#print axioms four_crossings_impossible
end Census

