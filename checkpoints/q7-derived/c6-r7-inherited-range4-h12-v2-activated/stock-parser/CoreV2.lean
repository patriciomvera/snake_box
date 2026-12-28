import Lean

section
variable (outRef wantedMask rootMask : Nat → Nat)
variable (oldPg58 : ∀ i : Fin 64, outRef (3712+i.val)%2=0 → outRef (3712+i.val)/2<6647 ∧ wantedMask (3712+i.val)=rootMask (outRef (3712+i.val)/2))
variable (oldPg59 : ∀ i : Fin 64, outRef (3776+i.val)%2=0 → outRef (3776+i.val)/2<6647 ∧ wantedMask (3776+i.val)=rootMask (outRef (3776+i.val)/2))
variable (oldPg60 : ∀ i : Fin 64, outRef (3840+i.val)%2=0 → outRef (3840+i.val)/2<6647 ∧ wantedMask (3840+i.val)=rootMask (outRef (3840+i.val)/2))
variable (oldPg61 : ∀ i : Fin 64, outRef (3904+i.val)%2=0 → outRef (3904+i.val)/2<6647 ∧ wantedMask (3904+i.val)=rootMask (outRef (3904+i.val)/2))
variable (oldPg62 : ∀ i : Fin 64, outRef (3968+i.val)%2=0 → outRef (3968+i.val)/2<6647 ∧ wantedMask (3968+i.val)=rootMask (outRef (3968+i.val)/2))
variable (oldPg63 : ∀ i : Fin 64, outRef (4032+i.val)%2=0 → outRef (4032+i.val)/2<6647 ∧ wantedMask (4032+i.val)=rootMask (outRef (4032+i.val)/2))
variable (oldPg64 : ∀ i : Fin 64, outRef (4096+i.val)%2=0 → outRef (4096+i.val)/2<6647 ∧ wantedMask (4096+i.val)=rootMask (outRef (4096+i.val)/2))
variable (oldPg65 : ∀ i : Fin 64, outRef (4160+i.val)%2=0 → outRef (4160+i.val)/2<6647 ∧ wantedMask (4160+i.val)=rootMask (outRef (4160+i.val)/2))
variable (oldPg66 : ∀ i : Fin 64, outRef (4224+i.val)%2=0 → outRef (4224+i.val)/2<6647 ∧ wantedMask (4224+i.val)=rootMask (outRef (4224+i.val)/2))
variable (oldPg67 : ∀ i : Fin 64, outRef (4288+i.val)%2=0 → outRef (4288+i.val)/2<6647 ∧ wantedMask (4288+i.val)=rootMask (outRef (4288+i.val)/2))
variable (oldPg68 : ∀ i : Fin 64, outRef (4352+i.val)%2=0 → outRef (4352+i.val)/2<6647 ∧ wantedMask (4352+i.val)=rootMask (outRef (4352+i.val)/2))
variable (oldPg69 : ∀ i : Fin 64, outRef (4416+i.val)%2=0 → outRef (4416+i.val)/2<6647 ∧ wantedMask (4416+i.val)=rootMask (outRef (4416+i.val)/2))
variable (oldPg70 : ∀ i : Fin 64, outRef (4480+i.val)%2=0 → outRef (4480+i.val)/2<6647 ∧ wantedMask (4480+i.val)=rootMask (outRef (4480+i.val)/2))
variable (oldPg71 : ∀ i : Fin 64, outRef (4544+i.val)%2=0 → outRef (4544+i.val)/2<6647 ∧ wantedMask (4544+i.val)=rootMask (outRef (4544+i.val)/2))
variable (oldPg72 : ∀ i : Fin 64, outRef (4608+i.val)%2=0 → outRef (4608+i.val)/2<6647 ∧ wantedMask (4608+i.val)=rootMask (outRef (4608+i.val)/2))
variable (oldPg73 : ∀ i : Fin 64, outRef (4672+i.val)%2=0 → outRef (4672+i.val)/2<6647 ∧ wantedMask (4672+i.val)=rootMask (outRef (4672+i.val)/2))
variable (oldPg74 : ∀ i : Fin 64, outRef (4736+i.val)%2=0 → outRef (4736+i.val)/2<6647 ∧ wantedMask (4736+i.val)=rootMask (outRef (4736+i.val)/2))
variable (oldPg75 : ∀ i : Fin 64, outRef (4800+i.val)%2=0 → outRef (4800+i.val)/2<6647 ∧ wantedMask (4800+i.val)=rootMask (outRef (4800+i.val)/2))
variable (oldPg76 : ∀ i : Fin 64, outRef (4864+i.val)%2=0 → outRef (4864+i.val)/2<6647 ∧ wantedMask (4864+i.val)=rootMask (outRef (4864+i.val)/2))
variable (oldPg77 : ∀ i : Fin 64, outRef (4928+i.val)%2=0 → outRef (4928+i.val)/2<6647 ∧ wantedMask (4928+i.val)=rootMask (outRef (4928+i.val)/2))
variable (oldPg78 : ∀ i : Fin 64, outRef (4992+i.val)%2=0 → outRef (4992+i.val)/2<6647 ∧ wantedMask (4992+i.val)=rootMask (outRef (4992+i.val)/2))
variable (oldPg79 : ∀ i : Fin 64, outRef (5056+i.val)%2=0 → outRef (5056+i.val)/2<6647 ∧ wantedMask (5056+i.val)=rootMask (outRef (5056+i.val)/2))
variable (oldPg80 : ∀ i : Fin 64, outRef (5120+i.val)%2=0 → outRef (5120+i.val)/2<6647 ∧ wantedMask (5120+i.val)=rootMask (outRef (5120+i.val)/2))
variable (oldPg81 : ∀ i : Fin 64, outRef (5184+i.val)%2=0 → outRef (5184+i.val)/2<6647 ∧ wantedMask (5184+i.val)=rootMask (outRef (5184+i.val)/2))
variable (oldPg82 : ∀ i : Fin 64, outRef (5248+i.val)%2=0 → outRef (5248+i.val)/2<6647 ∧ wantedMask (5248+i.val)=rootMask (outRef (5248+i.val)/2))
variable (oldPg83 : ∀ i : Fin 64, outRef (5312+i.val)%2=0 → outRef (5312+i.val)/2<6647 ∧ wantedMask (5312+i.val)=rootMask (outRef (5312+i.val)/2))
variable (oldPg84 : ∀ i : Fin 64, outRef (5376+i.val)%2=0 → outRef (5376+i.val)/2<6647 ∧ wantedMask (5376+i.val)=rootMask (outRef (5376+i.val)/2))
variable (oldPg85 : ∀ i : Fin 64, outRef (5440+i.val)%2=0 → outRef (5440+i.val)/2<6647 ∧ wantedMask (5440+i.val)=rootMask (outRef (5440+i.val)/2))
variable (oldPg86 : ∀ i : Fin 64, outRef (5504+i.val)%2=0 → outRef (5504+i.val)/2<6647 ∧ wantedMask (5504+i.val)=rootMask (outRef (5504+i.val)/2))

include oldPg58 oldPg59 oldPg60 oldPg61 oldPg62 oldPg63 oldPg64 oldPg65 oldPg66 oldPg67 oldPg68 oldPg69 oldPg70 oldPg71 oldPg72 oldPg73 oldPg74 oldPg75 oldPg76 oldPg77 oldPg78 oldPg79 oldPg80 oldPg81 oldPg82 oldPg83 oldPg84 oldPg85 oldPg86

set_option maxHeartbeats 10000000 in
theorem oldRoute (i : Nat) (hl : 3712 ≤ i) (hi : i<5568) : outRef i%2=0 → outRef i/2<6647 ∧ wantedMask i=rootMask (outRef i/2) := by
  by_cases hs58_87 : i<4608
  · by_cases hs58_72 : i<4160
    · by_cases hs58_65 : i<3904
      · by_cases hs58_61 : i<3776
        · have h := oldPg58 ⟨i-3712,by omega⟩
          rw [show 3712+(i-3712)=i by omega] at h
          exact h
        · by_cases hs59_61 : i<3840
          · have h := oldPg59 ⟨i-3776,by omega⟩
            rw [show 3776+(i-3776)=i by omega] at h
            exact h
          · have h := oldPg60 ⟨i-3840,by omega⟩
            rw [show 3840+(i-3840)=i by omega] at h
            exact h
      · by_cases hs61_65 : i<4032
        · by_cases hs61_63 : i<3968
          · have h := oldPg61 ⟨i-3904,by omega⟩
            rw [show 3904+(i-3904)=i by omega] at h
            exact h
          · have h := oldPg62 ⟨i-3968,by omega⟩
            rw [show 3968+(i-3968)=i by omega] at h
            exact h
        · by_cases hs63_65 : i<4096
          · have h := oldPg63 ⟨i-4032,by omega⟩
            rw [show 4032+(i-4032)=i by omega] at h
            exact h
          · have h := oldPg64 ⟨i-4096,by omega⟩
            rw [show 4096+(i-4096)=i by omega] at h
            exact h
    · by_cases hs65_72 : i<4352
      · by_cases hs65_68 : i<4224
        · have h := oldPg65 ⟨i-4160,by omega⟩
          rw [show 4160+(i-4160)=i by omega] at h
          exact h
        · by_cases hs66_68 : i<4288
          · have h := oldPg66 ⟨i-4224,by omega⟩
            rw [show 4224+(i-4224)=i by omega] at h
            exact h
          · have h := oldPg67 ⟨i-4288,by omega⟩
            rw [show 4288+(i-4288)=i by omega] at h
            exact h
      · by_cases hs68_72 : i<4480
        · by_cases hs68_70 : i<4416
          · have h := oldPg68 ⟨i-4352,by omega⟩
            rw [show 4352+(i-4352)=i by omega] at h
            exact h
          · have h := oldPg69 ⟨i-4416,by omega⟩
            rw [show 4416+(i-4416)=i by omega] at h
            exact h
        · by_cases hs70_72 : i<4544
          · have h := oldPg70 ⟨i-4480,by omega⟩
            rw [show 4480+(i-4480)=i by omega] at h
            exact h
          · have h := oldPg71 ⟨i-4544,by omega⟩
            rw [show 4544+(i-4544)=i by omega] at h
            exact h
  · by_cases hs72_87 : i<5056
    · by_cases hs72_79 : i<4800
      · by_cases hs72_75 : i<4672
        · have h := oldPg72 ⟨i-4608,by omega⟩
          rw [show 4608+(i-4608)=i by omega] at h
          exact h
        · by_cases hs73_75 : i<4736
          · have h := oldPg73 ⟨i-4672,by omega⟩
            rw [show 4672+(i-4672)=i by omega] at h
            exact h
          · have h := oldPg74 ⟨i-4736,by omega⟩
            rw [show 4736+(i-4736)=i by omega] at h
            exact h
      · by_cases hs75_79 : i<4928
        · by_cases hs75_77 : i<4864
          · have h := oldPg75 ⟨i-4800,by omega⟩
            rw [show 4800+(i-4800)=i by omega] at h
            exact h
          · have h := oldPg76 ⟨i-4864,by omega⟩
            rw [show 4864+(i-4864)=i by omega] at h
            exact h
        · by_cases hs77_79 : i<4992
          · have h := oldPg77 ⟨i-4928,by omega⟩
            rw [show 4928+(i-4928)=i by omega] at h
            exact h
          · have h := oldPg78 ⟨i-4992,by omega⟩
            rw [show 4992+(i-4992)=i by omega] at h
            exact h
    · by_cases hs79_87 : i<5312
      · by_cases hs79_83 : i<5184
        · by_cases hs79_81 : i<5120
          · have h := oldPg79 ⟨i-5056,by omega⟩
            rw [show 5056+(i-5056)=i by omega] at h
            exact h
          · have h := oldPg80 ⟨i-5120,by omega⟩
            rw [show 5120+(i-5120)=i by omega] at h
            exact h
        · by_cases hs81_83 : i<5248
          · have h := oldPg81 ⟨i-5184,by omega⟩
            rw [show 5184+(i-5184)=i by omega] at h
            exact h
          · have h := oldPg82 ⟨i-5248,by omega⟩
            rw [show 5248+(i-5248)=i by omega] at h
            exact h
      · by_cases hs83_87 : i<5440
        · by_cases hs83_85 : i<5376
          · have h := oldPg83 ⟨i-5312,by omega⟩
            rw [show 5312+(i-5312)=i by omega] at h
            exact h
          · have h := oldPg84 ⟨i-5376,by omega⟩
            rw [show 5376+(i-5376)=i by omega] at h
            exact h
        · by_cases hs85_87 : i<5504
          · have h := oldPg85 ⟨i-5440,by omega⟩
            rw [show 5440+(i-5440)=i by omega] at h
            exact h
          · have h := oldPg86 ⟨i-5504,by omega⟩
            rw [show 5504+(i-5504)=i by omega] at h
            exact h

end
#print axioms oldRoute
