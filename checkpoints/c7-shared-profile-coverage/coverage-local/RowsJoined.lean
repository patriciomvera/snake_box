import RowUnit00
import RowUnit01
import RowUnit02
import RowUnit03
import RowUnit04
import RowUnit05
import RowUnit06
import RowUnit07
import RowUnit08
import RowUnit09
import RowUnit10
import RowUnit11
import RowUnit12
import RowUnit13
import RowUnit14
import RowUnit15
import RowUnit16
import RowUnit17
import RowUnit18
import RowUnit19
import RowUnit20
import RowUnit21
import RowUnit22
import RowUnit23
import RowUnit24
import RowUnit25
import RowUnit26
import RowUnit27
import RowUnit28
import RowUnit29
import RowUnit30
import RowUnit31
import RowUnit32
import RowUnit33
import RowUnit34
import RowUnit35
import RowUnit36
import RowUnit37
import RowUnit38
import RowUnit39
import RowUnit40
import RowUnit41
import RowUnit42
import RowUnit43
import RowUnit44
import RowUnit45
import RowUnit46
import RowUnit47
import RowUnit48
import RowUnit49
import RowUnit50
import RowUnit51
import RowUnit52
import RowUnit53
import RowUnit54
import RowUnit55
import RowUnit56
import RowUnit57
import RowUnit58
namespace SevenCover
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem allRows : ∀ i, i < 233 → rowOK i = true := by
  intro i hi
  by_cases q29 : i < 116
  ·
    by_cases q14 : i < 56
    ·
      by_cases q7 : i < 28
      ·
        by_cases q3 : i < 12
        ·
          by_cases q1 : i < 4
          ·
            let j : Fin 4 := ⟨i-0, by omega⟩
            have eq : 0+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked0 j
          ·
            by_cases q2 : i < 8
            ·
              let j : Fin 4 := ⟨i-4, by omega⟩
              have eq : 4+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked1 j
            ·
              let j : Fin 4 := ⟨i-8, by omega⟩
              have eq : 8+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked2 j
        ·
          by_cases q5 : i < 20
          ·
            by_cases q4 : i < 16
            ·
              let j : Fin 4 := ⟨i-12, by omega⟩
              have eq : 12+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked3 j
            ·
              let j : Fin 4 := ⟨i-16, by omega⟩
              have eq : 16+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked4 j
          ·
            by_cases q6 : i < 24
            ·
              let j : Fin 4 := ⟨i-20, by omega⟩
              have eq : 20+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked5 j
            ·
              let j : Fin 4 := ⟨i-24, by omega⟩
              have eq : 24+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked6 j
      ·
        by_cases q10 : i < 40
        ·
          by_cases q8 : i < 32
          ·
            let j : Fin 4 := ⟨i-28, by omega⟩
            have eq : 28+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked7 j
          ·
            by_cases q9 : i < 36
            ·
              let j : Fin 4 := ⟨i-32, by omega⟩
              have eq : 32+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked8 j
            ·
              let j : Fin 4 := ⟨i-36, by omega⟩
              have eq : 36+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked9 j
        ·
          by_cases q12 : i < 48
          ·
            by_cases q11 : i < 44
            ·
              let j : Fin 4 := ⟨i-40, by omega⟩
              have eq : 40+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked10 j
            ·
              let j : Fin 4 := ⟨i-44, by omega⟩
              have eq : 44+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked11 j
          ·
            by_cases q13 : i < 52
            ·
              let j : Fin 4 := ⟨i-48, by omega⟩
              have eq : 48+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked12 j
            ·
              let j : Fin 4 := ⟨i-52, by omega⟩
              have eq : 52+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked13 j
    ·
      by_cases q21 : i < 84
      ·
        by_cases q17 : i < 68
        ·
          by_cases q15 : i < 60
          ·
            let j : Fin 4 := ⟨i-56, by omega⟩
            have eq : 56+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked14 j
          ·
            by_cases q16 : i < 64
            ·
              let j : Fin 4 := ⟨i-60, by omega⟩
              have eq : 60+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked15 j
            ·
              let j : Fin 4 := ⟨i-64, by omega⟩
              have eq : 64+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked16 j
        ·
          by_cases q19 : i < 76
          ·
            by_cases q18 : i < 72
            ·
              let j : Fin 4 := ⟨i-68, by omega⟩
              have eq : 68+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked17 j
            ·
              let j : Fin 4 := ⟨i-72, by omega⟩
              have eq : 72+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked18 j
          ·
            by_cases q20 : i < 80
            ·
              let j : Fin 4 := ⟨i-76, by omega⟩
              have eq : 76+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked19 j
            ·
              let j : Fin 4 := ⟨i-80, by omega⟩
              have eq : 80+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked20 j
      ·
        by_cases q25 : i < 100
        ·
          by_cases q23 : i < 92
          ·
            by_cases q22 : i < 88
            ·
              let j : Fin 4 := ⟨i-84, by omega⟩
              have eq : 84+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked21 j
            ·
              let j : Fin 4 := ⟨i-88, by omega⟩
              have eq : 88+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked22 j
          ·
            by_cases q24 : i < 96
            ·
              let j : Fin 4 := ⟨i-92, by omega⟩
              have eq : 92+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked23 j
            ·
              let j : Fin 4 := ⟨i-96, by omega⟩
              have eq : 96+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked24 j
        ·
          by_cases q27 : i < 108
          ·
            by_cases q26 : i < 104
            ·
              let j : Fin 4 := ⟨i-100, by omega⟩
              have eq : 100+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked25 j
            ·
              let j : Fin 4 := ⟨i-104, by omega⟩
              have eq : 104+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked26 j
          ·
            by_cases q28 : i < 112
            ·
              let j : Fin 4 := ⟨i-108, by omega⟩
              have eq : 108+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked27 j
            ·
              let j : Fin 4 := ⟨i-112, by omega⟩
              have eq : 112+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked28 j
  ·
    by_cases q44 : i < 176
    ·
      by_cases q36 : i < 144
      ·
        by_cases q32 : i < 128
        ·
          by_cases q30 : i < 120
          ·
            let j : Fin 4 := ⟨i-116, by omega⟩
            have eq : 116+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked29 j
          ·
            by_cases q31 : i < 124
            ·
              let j : Fin 4 := ⟨i-120, by omega⟩
              have eq : 120+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked30 j
            ·
              let j : Fin 4 := ⟨i-124, by omega⟩
              have eq : 124+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked31 j
        ·
          by_cases q34 : i < 136
          ·
            by_cases q33 : i < 132
            ·
              let j : Fin 4 := ⟨i-128, by omega⟩
              have eq : 128+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked32 j
            ·
              let j : Fin 4 := ⟨i-132, by omega⟩
              have eq : 132+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked33 j
          ·
            by_cases q35 : i < 140
            ·
              let j : Fin 4 := ⟨i-136, by omega⟩
              have eq : 136+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked34 j
            ·
              let j : Fin 4 := ⟨i-140, by omega⟩
              have eq : 140+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked35 j
      ·
        by_cases q40 : i < 160
        ·
          by_cases q38 : i < 152
          ·
            by_cases q37 : i < 148
            ·
              let j : Fin 4 := ⟨i-144, by omega⟩
              have eq : 144+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked36 j
            ·
              let j : Fin 4 := ⟨i-148, by omega⟩
              have eq : 148+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked37 j
          ·
            by_cases q39 : i < 156
            ·
              let j : Fin 4 := ⟨i-152, by omega⟩
              have eq : 152+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked38 j
            ·
              let j : Fin 4 := ⟨i-156, by omega⟩
              have eq : 156+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked39 j
        ·
          by_cases q42 : i < 168
          ·
            by_cases q41 : i < 164
            ·
              let j : Fin 4 := ⟨i-160, by omega⟩
              have eq : 160+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked40 j
            ·
              let j : Fin 4 := ⟨i-164, by omega⟩
              have eq : 164+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked41 j
          ·
            by_cases q43 : i < 172
            ·
              let j : Fin 4 := ⟨i-168, by omega⟩
              have eq : 168+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked42 j
            ·
              let j : Fin 4 := ⟨i-172, by omega⟩
              have eq : 172+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked43 j
    ·
      by_cases q51 : i < 204
      ·
        by_cases q47 : i < 188
        ·
          by_cases q45 : i < 180
          ·
            let j : Fin 4 := ⟨i-176, by omega⟩
            have eq : 176+j.val=i := by dsimp [j]; omega
            simpa only [eq] using checked44 j
          ·
            by_cases q46 : i < 184
            ·
              let j : Fin 4 := ⟨i-180, by omega⟩
              have eq : 180+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked45 j
            ·
              let j : Fin 4 := ⟨i-184, by omega⟩
              have eq : 184+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked46 j
        ·
          by_cases q49 : i < 196
          ·
            by_cases q48 : i < 192
            ·
              let j : Fin 4 := ⟨i-188, by omega⟩
              have eq : 188+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked47 j
            ·
              let j : Fin 4 := ⟨i-192, by omega⟩
              have eq : 192+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked48 j
          ·
            by_cases q50 : i < 200
            ·
              let j : Fin 4 := ⟨i-196, by omega⟩
              have eq : 196+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked49 j
            ·
              let j : Fin 4 := ⟨i-200, by omega⟩
              have eq : 200+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked50 j
      ·
        by_cases q55 : i < 220
        ·
          by_cases q53 : i < 212
          ·
            by_cases q52 : i < 208
            ·
              let j : Fin 4 := ⟨i-204, by omega⟩
              have eq : 204+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked51 j
            ·
              let j : Fin 4 := ⟨i-208, by omega⟩
              have eq : 208+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked52 j
          ·
            by_cases q54 : i < 216
            ·
              let j : Fin 4 := ⟨i-212, by omega⟩
              have eq : 212+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked53 j
            ·
              let j : Fin 4 := ⟨i-216, by omega⟩
              have eq : 216+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked54 j
        ·
          by_cases q57 : i < 228
          ·
            by_cases q56 : i < 224
            ·
              let j : Fin 4 := ⟨i-220, by omega⟩
              have eq : 220+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked55 j
            ·
              let j : Fin 4 := ⟨i-224, by omega⟩
              have eq : 224+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked56 j
          ·
            by_cases q58 : i < 232
            ·
              let j : Fin 4 := ⟨i-228, by omega⟩
              have eq : 228+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked57 j
            ·
              let j : Fin 1 := ⟨i-232, by omega⟩
              have eq : 232+j.val=i := by dsimp [j]; omega
              simpa only [eq] using checked58 j
end SevenCover
#print axioms SevenCover.allRows
