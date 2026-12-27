import G9RootPart000
import G9RootPart001
import G9RootPart002
import G9RootPart003
import G9RootPart004
import G9RootPart005
import G9RootPart006
import G9RootPart007
import G9RootPart008
import G9RootPart009
import G9RootPart010
import G9RootPart011
import G9RootPart012
import G9RootPart013
import G9RootPart014
import G9RootPart015
import G9RootPart016
import G9RootPart017
import G9RootPart018
import G9RootPart019
import G9RootPart020
import G9RootPart021
import G9RootPart022
import G9RootPart023
import G9RootPart024
import G9RootPart025
import G9RootPart026
import G9RootPart027
import G9RootPart028
import G9RootPart029
import G9RootPart030
import G9RootPart031
import G9RootPart032
import G9RootPart033
import G9RootPart034
import G9RootPart035
import G9RootPart036
import G9RootPart037
import G9RootPart038
import G9RootPart039
import G9RootPart040
import G9RootPart041
import G9RootPart042
import G9RootPart043
import G9RootPart044
import G9RootPart045
import G9RootPart046
import G9RootPart047
import G9RootPart048
import G9RootPart049
import G9RootPart050
import G9RootPart051
import G9RootPart052
import G9RootPart053
import G9RootPart054
import G9RootPart055
import G9RootPart056
import G9RootPart057
import G9RootPart058
import G9RootPart059
import G9RootPart060
import G9RootPart061
import G9RootPart062
import G9RootPart063
import G9RootPart064
import G9RootPart065
import G9RootPart066
import G9RootPart067
import G9RootPart068
import G9RootPart069
import G9RootPart070
import G9RootPart071
import G9RootPart072
import G9RootPart073
import G9RootPart074
import G9RootPart075
import G9RootPart076
import G9RootPart077
import G9RootPart078
import G9RootPart079
import G9RootPart080
import G9RootPart081
import G9RootPart082
import G9RootPart083
import G9RootPart084
import G9RootPart085
import G9RootPart086
import G9RootPart087
import G9RootPart088
import G9RootPart089
import G9RootPart090
import G9RootPart091
import G9RootPart092
import G9RootPart093
import G9RootPart094
import G9RootPart095
import G9RootPart096
import G9RootPart097
import G9RootPart098
import G9RootPart099
namespace Q7Direct.G9RootProof
open Wedge Higher Higher.Six Higher.Slack Higher.Glued Higher.Forty TriangleSeed
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem sound {p : Path} {d w : List Nat} (h : Sheet p 6 w d) (c : crossings p=6)
    (sub : G9Config.root ⊆ d) (fit : Higher.Family.Fits G9Config.root G9Config.pairs d) :
    Q7Direct.G9Roots.ValidRoots (model p d w) := by
  have lim : ((side true).map (penalty G9Config.support w)).sum ≤ G9Config.cap :=
    budget h (fun x hx => sub ((by decide : G9Config.support ⊆ G9Config.root) hx)) (by decide)
  intro j hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 ∨ j=39 ∨ j=40 ∨ j=41 ∨ j=42 ∨ j=43 ∨ j=44 ∨ j=45 ∨ j=46 ∨ j=47 ∨ j=48 ∨ j=49 ∨ j=50 ∨ j=51 ∨ j=52 ∨ j=53 ∨ j=54 ∨ j=55 ∨ j=56 ∨ j=57 ∨ j=58 ∨ j=59 ∨ j=60 ∨ j=61 ∨ j=62 ∨ j=63 ∨ j=64 ∨ j=65 ∨ j=66 ∨ j=67 ∨ j=68 ∨ j=69 ∨ j=70 ∨ j=71 ∨ j=72 ∨ j=73 ∨ j=74 ∨ j=75 ∨ j=76 ∨ j=77 ∨ j=78 ∨ j=79 ∨ j=80 ∨ j=81 ∨ j=82 ∨ j=83 ∨ j=84 ∨ j=85 ∨ j=86 ∨ j=87 ∨ j=88 ∨ j=89 ∨ j=90 ∨ j=91 ∨ j=92 ∨ j=93 ∨ j=94 ∨ j=95 ∨ j=96 ∨ j=97 ∨ j=98 ∨ j=99 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact G9RootPart000.sound h c sub fit lim
  · exact G9RootPart001.sound h c sub fit lim
  · exact G9RootPart002.sound h c sub fit lim
  · exact G9RootPart003.sound h c sub fit lim
  · exact G9RootPart004.sound h c sub fit lim
  · exact G9RootPart005.sound h c sub fit lim
  · exact G9RootPart006.sound h c sub fit lim
  · exact G9RootPart007.sound h c sub fit lim
  · exact G9RootPart008.sound h c sub fit lim
  · exact G9RootPart009.sound h c sub fit lim
  · exact G9RootPart010.sound h c sub fit lim
  · exact G9RootPart011.sound h c sub fit lim
  · exact G9RootPart012.sound h c sub fit lim
  · exact G9RootPart013.sound h c sub fit lim
  · exact G9RootPart014.sound h c sub fit lim
  · exact G9RootPart015.sound h c sub fit lim
  · exact G9RootPart016.sound h c sub fit lim
  · exact G9RootPart017.sound h c sub fit lim
  · exact G9RootPart018.sound h c sub fit lim
  · exact G9RootPart019.sound h c sub fit lim
  · exact G9RootPart020.sound h c sub fit lim
  · exact G9RootPart021.sound h c sub fit lim
  · exact G9RootPart022.sound h c sub fit lim
  · exact G9RootPart023.sound h c sub fit lim
  · exact G9RootPart024.sound h c sub fit lim
  · exact G9RootPart025.sound h c sub fit lim
  · exact G9RootPart026.sound h c sub fit lim
  · exact G9RootPart027.sound h c sub fit lim
  · exact G9RootPart028.sound h c sub fit lim
  · exact G9RootPart029.sound h c sub fit lim
  · exact G9RootPart030.sound h c sub fit lim
  · exact G9RootPart031.sound h c sub fit lim
  · exact G9RootPart032.sound h c sub fit lim
  · exact G9RootPart033.sound h c sub fit lim
  · exact G9RootPart034.sound h c sub fit lim
  · exact G9RootPart035.sound h c sub fit lim
  · exact G9RootPart036.sound h c sub fit lim
  · exact G9RootPart037.sound h c sub fit lim
  · exact G9RootPart038.sound h c sub fit lim
  · exact G9RootPart039.sound h c sub fit lim
  · exact G9RootPart040.sound h c sub fit lim
  · exact G9RootPart041.sound h c sub fit lim
  · exact G9RootPart042.sound h c sub fit lim
  · exact G9RootPart043.sound h c sub fit lim
  · exact G9RootPart044.sound h c sub fit lim
  · exact G9RootPart045.sound h c sub fit lim
  · exact G9RootPart046.sound h c sub fit lim
  · exact G9RootPart047.sound h c sub fit lim
  · exact G9RootPart048.sound h c sub fit lim
  · exact G9RootPart049.sound h c sub fit lim
  · exact G9RootPart050.sound h c sub fit lim
  · exact G9RootPart051.sound h c sub fit lim
  · exact G9RootPart052.sound h c sub fit lim
  · exact G9RootPart053.sound h c sub fit lim
  · exact G9RootPart054.sound h c sub fit lim
  · exact G9RootPart055.sound h c sub fit lim
  · exact G9RootPart056.sound h c sub fit lim
  · exact G9RootPart057.sound h c sub fit lim
  · exact G9RootPart058.sound h c sub fit lim
  · exact G9RootPart059.sound h c sub fit lim
  · exact G9RootPart060.sound h c sub fit lim
  · exact G9RootPart061.sound h c sub fit lim
  · exact G9RootPart062.sound h c sub fit lim
  · exact G9RootPart063.sound h c sub fit lim
  · exact G9RootPart064.sound h c sub fit lim
  · exact G9RootPart065.sound h c sub fit lim
  · exact G9RootPart066.sound h c sub fit lim
  · exact G9RootPart067.sound h c sub fit lim
  · exact G9RootPart068.sound h c sub fit lim
  · exact G9RootPart069.sound h c sub fit lim
  · exact G9RootPart070.sound h c sub fit lim
  · exact G9RootPart071.sound h c sub fit lim
  · exact G9RootPart072.sound h c sub fit lim
  · exact G9RootPart073.sound h c sub fit lim
  · exact G9RootPart074.sound h c sub fit lim
  · exact G9RootPart075.sound h c sub fit lim
  · exact G9RootPart076.sound h c sub fit lim
  · exact G9RootPart077.sound h c sub fit lim
  · exact G9RootPart078.sound h c sub fit lim
  · exact G9RootPart079.sound h c sub fit lim
  · exact G9RootPart080.sound h c sub fit lim
  · exact G9RootPart081.sound h c sub fit lim
  · exact G9RootPart082.sound h c sub fit lim
  · exact G9RootPart083.sound h c sub fit lim
  · exact G9RootPart084.sound h c sub fit lim
  · exact G9RootPart085.sound h c sub fit lim
  · exact G9RootPart086.sound h c sub fit lim
  · exact G9RootPart087.sound h c sub fit lim
  · exact G9RootPart088.sound h c sub fit lim
  · exact G9RootPart089.sound h c sub fit lim
  · exact G9RootPart090.sound h c sub fit lim
  · exact G9RootPart091.sound h c sub fit lim
  · exact G9RootPart092.sound h c sub fit lim
  · exact G9RootPart093.sound h c sub fit lim
  · exact G9RootPart094.sound h c sub fit lim
  · exact G9RootPart095.sound h c sub fit lim
  · exact G9RootPart096.sound h c sub fit lim
  · exact G9RootPart097.sound h c sub fit lim
  · exact G9RootPart098.sound h c sub fit lim
  · exact G9RootPart099.sound h c sub fit lim
end Q7Direct.G9RootProof
#print axioms Q7Direct.G9RootProof.sound
