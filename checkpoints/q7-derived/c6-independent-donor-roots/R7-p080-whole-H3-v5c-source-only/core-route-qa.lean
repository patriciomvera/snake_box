import Lean
namespace P080RouteQA
open Classical
theorem cs.{u} {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : p (Classical.choose h) := Classical.choose_spec h
theorem mapRel : ∃ P : Nat → Prop, P=(fun i=>i<23598) := ⟨_,rfl⟩
theorem idPg0 : ∀ k : Fin 64, (choose mapRel) (0+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg1 : ∀ k : Fin 64, (choose mapRel) (64+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg2 : ∀ k : Fin 64, (choose mapRel) (128+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg3 : ∀ k : Fin 64, (choose mapRel) (192+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg4 : ∀ k : Fin 64, (choose mapRel) (256+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg5 : ∀ k : Fin 64, (choose mapRel) (320+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg6 : ∀ k : Fin 64, (choose mapRel) (384+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg7 : ∀ k : Fin 64, (choose mapRel) (448+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg8 : ∀ k : Fin 64, (choose mapRel) (512+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg9 : ∀ k : Fin 64, (choose mapRel) (576+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg10 : ∀ k : Fin 64, (choose mapRel) (640+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg11 : ∀ k : Fin 64, (choose mapRel) (704+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg12 : ∀ k : Fin 64, (choose mapRel) (768+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg13 : ∀ k : Fin 64, (choose mapRel) (832+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg14 : ∀ k : Fin 64, (choose mapRel) (896+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg15 : ∀ k : Fin 64, (choose mapRel) (960+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg16 : ∀ k : Fin 64, (choose mapRel) (1024+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg17 : ∀ k : Fin 64, (choose mapRel) (1088+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg18 : ∀ k : Fin 64, (choose mapRel) (1152+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg19 : ∀ k : Fin 64, (choose mapRel) (1216+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg20 : ∀ k : Fin 64, (choose mapRel) (1280+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg21 : ∀ k : Fin 64, (choose mapRel) (1344+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg22 : ∀ k : Fin 64, (choose mapRel) (1408+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg23 : ∀ k : Fin 64, (choose mapRel) (1472+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg24 : ∀ k : Fin 64, (choose mapRel) (1536+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg25 : ∀ k : Fin 64, (choose mapRel) (1600+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg26 : ∀ k : Fin 64, (choose mapRel) (1664+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg27 : ∀ k : Fin 64, (choose mapRel) (1728+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg28 : ∀ k : Fin 64, (choose mapRel) (1792+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg29 : ∀ k : Fin 64, (choose mapRel) (1856+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg30 : ∀ k : Fin 64, (choose mapRel) (1920+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg31 : ∀ k : Fin 64, (choose mapRel) (1984+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg32 : ∀ k : Fin 64, (choose mapRel) (2048+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg33 : ∀ k : Fin 64, (choose mapRel) (2112+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg34 : ∀ k : Fin 64, (choose mapRel) (2176+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg35 : ∀ k : Fin 64, (choose mapRel) (2240+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg36 : ∀ k : Fin 64, (choose mapRel) (2304+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg37 : ∀ k : Fin 64, (choose mapRel) (2368+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg38 : ∀ k : Fin 64, (choose mapRel) (2432+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg39 : ∀ k : Fin 64, (choose mapRel) (2496+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg40 : ∀ k : Fin 64, (choose mapRel) (2560+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg41 : ∀ k : Fin 64, (choose mapRel) (2624+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg42 : ∀ k : Fin 64, (choose mapRel) (2688+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg43 : ∀ k : Fin 64, (choose mapRel) (2752+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg44 : ∀ k : Fin 64, (choose mapRel) (2816+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg45 : ∀ k : Fin 64, (choose mapRel) (2880+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg46 : ∀ k : Fin 64, (choose mapRel) (2944+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg47 : ∀ k : Fin 64, (choose mapRel) (3008+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg48 : ∀ k : Fin 64, (choose mapRel) (3072+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg49 : ∀ k : Fin 64, (choose mapRel) (3136+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg50 : ∀ k : Fin 64, (choose mapRel) (3200+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg51 : ∀ k : Fin 64, (choose mapRel) (3264+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg52 : ∀ k : Fin 64, (choose mapRel) (3328+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg53 : ∀ k : Fin 64, (choose mapRel) (3392+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg54 : ∀ k : Fin 64, (choose mapRel) (3456+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg55 : ∀ k : Fin 64, (choose mapRel) (3520+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg56 : ∀ k : Fin 64, (choose mapRel) (3584+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg57 : ∀ k : Fin 64, (choose mapRel) (3648+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg58 : ∀ k : Fin 64, (choose mapRel) (3712+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg59 : ∀ k : Fin 64, (choose mapRel) (3776+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg60 : ∀ k : Fin 64, (choose mapRel) (3840+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg61 : ∀ k : Fin 64, (choose mapRel) (3904+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg62 : ∀ k : Fin 64, (choose mapRel) (3968+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg63 : ∀ k : Fin 64, (choose mapRel) (4032+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg64 : ∀ k : Fin 64, (choose mapRel) (4096+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg65 : ∀ k : Fin 64, (choose mapRel) (4160+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg66 : ∀ k : Fin 64, (choose mapRel) (4224+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg67 : ∀ k : Fin 64, (choose mapRel) (4288+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg68 : ∀ k : Fin 64, (choose mapRel) (4352+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg69 : ∀ k : Fin 64, (choose mapRel) (4416+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg70 : ∀ k : Fin 64, (choose mapRel) (4480+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg71 : ∀ k : Fin 64, (choose mapRel) (4544+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg72 : ∀ k : Fin 64, (choose mapRel) (4608+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg73 : ∀ k : Fin 64, (choose mapRel) (4672+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg74 : ∀ k : Fin 64, (choose mapRel) (4736+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg75 : ∀ k : Fin 64, (choose mapRel) (4800+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg76 : ∀ k : Fin 64, (choose mapRel) (4864+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg77 : ∀ k : Fin 64, (choose mapRel) (4928+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg78 : ∀ k : Fin 64, (choose mapRel) (4992+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg79 : ∀ k : Fin 64, (choose mapRel) (5056+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg80 : ∀ k : Fin 64, (choose mapRel) (5120+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg81 : ∀ k : Fin 64, (choose mapRel) (5184+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg82 : ∀ k : Fin 64, (choose mapRel) (5248+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg83 : ∀ k : Fin 64, (choose mapRel) (5312+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg84 : ∀ k : Fin 64, (choose mapRel) (5376+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg85 : ∀ k : Fin 64, (choose mapRel) (5440+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg86 : ∀ k : Fin 64, (choose mapRel) (5504+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg87 : ∀ k : Fin 64, (choose mapRel) (5568+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg88 : ∀ k : Fin 64, (choose mapRel) (5632+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg89 : ∀ k : Fin 64, (choose mapRel) (5696+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg90 : ∀ k : Fin 64, (choose mapRel) (5760+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg91 : ∀ k : Fin 64, (choose mapRel) (5824+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg92 : ∀ k : Fin 64, (choose mapRel) (5888+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg93 : ∀ k : Fin 64, (choose mapRel) (5952+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg94 : ∀ k : Fin 64, (choose mapRel) (6016+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg95 : ∀ k : Fin 64, (choose mapRel) (6080+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg96 : ∀ k : Fin 64, (choose mapRel) (6144+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg97 : ∀ k : Fin 64, (choose mapRel) (6208+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg98 : ∀ k : Fin 64, (choose mapRel) (6272+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg99 : ∀ k : Fin 64, (choose mapRel) (6336+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg100 : ∀ k : Fin 64, (choose mapRel) (6400+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg101 : ∀ k : Fin 64, (choose mapRel) (6464+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg102 : ∀ k : Fin 64, (choose mapRel) (6528+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg103 : ∀ k : Fin 64, (choose mapRel) (6592+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg104 : ∀ k : Fin 64, (choose mapRel) (6656+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg105 : ∀ k : Fin 64, (choose mapRel) (6720+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg106 : ∀ k : Fin 64, (choose mapRel) (6784+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg107 : ∀ k : Fin 64, (choose mapRel) (6848+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg108 : ∀ k : Fin 64, (choose mapRel) (6912+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg109 : ∀ k : Fin 64, (choose mapRel) (6976+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg110 : ∀ k : Fin 64, (choose mapRel) (7040+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg111 : ∀ k : Fin 64, (choose mapRel) (7104+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg112 : ∀ k : Fin 64, (choose mapRel) (7168+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg113 : ∀ k : Fin 64, (choose mapRel) (7232+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg114 : ∀ k : Fin 64, (choose mapRel) (7296+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg115 : ∀ k : Fin 64, (choose mapRel) (7360+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg116 : ∀ k : Fin 64, (choose mapRel) (7424+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg117 : ∀ k : Fin 64, (choose mapRel) (7488+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg118 : ∀ k : Fin 64, (choose mapRel) (7552+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg119 : ∀ k : Fin 64, (choose mapRel) (7616+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg120 : ∀ k : Fin 64, (choose mapRel) (7680+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg121 : ∀ k : Fin 64, (choose mapRel) (7744+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg122 : ∀ k : Fin 64, (choose mapRel) (7808+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg123 : ∀ k : Fin 64, (choose mapRel) (7872+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg124 : ∀ k : Fin 64, (choose mapRel) (7936+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg125 : ∀ k : Fin 64, (choose mapRel) (8000+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg126 : ∀ k : Fin 64, (choose mapRel) (8064+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg127 : ∀ k : Fin 64, (choose mapRel) (8128+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg128 : ∀ k : Fin 64, (choose mapRel) (8192+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg129 : ∀ k : Fin 64, (choose mapRel) (8256+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg130 : ∀ k : Fin 64, (choose mapRel) (8320+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg131 : ∀ k : Fin 64, (choose mapRel) (8384+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg132 : ∀ k : Fin 64, (choose mapRel) (8448+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg133 : ∀ k : Fin 64, (choose mapRel) (8512+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg134 : ∀ k : Fin 64, (choose mapRel) (8576+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg135 : ∀ k : Fin 64, (choose mapRel) (8640+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg136 : ∀ k : Fin 64, (choose mapRel) (8704+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg137 : ∀ k : Fin 64, (choose mapRel) (8768+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg138 : ∀ k : Fin 64, (choose mapRel) (8832+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg139 : ∀ k : Fin 64, (choose mapRel) (8896+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg140 : ∀ k : Fin 64, (choose mapRel) (8960+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg141 : ∀ k : Fin 64, (choose mapRel) (9024+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg142 : ∀ k : Fin 64, (choose mapRel) (9088+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg143 : ∀ k : Fin 64, (choose mapRel) (9152+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg144 : ∀ k : Fin 64, (choose mapRel) (9216+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg145 : ∀ k : Fin 64, (choose mapRel) (9280+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg146 : ∀ k : Fin 64, (choose mapRel) (9344+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg147 : ∀ k : Fin 64, (choose mapRel) (9408+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg148 : ∀ k : Fin 64, (choose mapRel) (9472+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg149 : ∀ k : Fin 64, (choose mapRel) (9536+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg150 : ∀ k : Fin 64, (choose mapRel) (9600+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg151 : ∀ k : Fin 64, (choose mapRel) (9664+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg152 : ∀ k : Fin 64, (choose mapRel) (9728+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg153 : ∀ k : Fin 64, (choose mapRel) (9792+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg154 : ∀ k : Fin 64, (choose mapRel) (9856+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg155 : ∀ k : Fin 64, (choose mapRel) (9920+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg156 : ∀ k : Fin 64, (choose mapRel) (9984+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg157 : ∀ k : Fin 64, (choose mapRel) (10048+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg158 : ∀ k : Fin 64, (choose mapRel) (10112+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg159 : ∀ k : Fin 64, (choose mapRel) (10176+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg160 : ∀ k : Fin 64, (choose mapRel) (10240+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg161 : ∀ k : Fin 64, (choose mapRel) (10304+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg162 : ∀ k : Fin 64, (choose mapRel) (10368+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg163 : ∀ k : Fin 64, (choose mapRel) (10432+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg164 : ∀ k : Fin 64, (choose mapRel) (10496+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg165 : ∀ k : Fin 64, (choose mapRel) (10560+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg166 : ∀ k : Fin 64, (choose mapRel) (10624+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg167 : ∀ k : Fin 64, (choose mapRel) (10688+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg168 : ∀ k : Fin 64, (choose mapRel) (10752+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg169 : ∀ k : Fin 64, (choose mapRel) (10816+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg170 : ∀ k : Fin 64, (choose mapRel) (10880+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg171 : ∀ k : Fin 64, (choose mapRel) (10944+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg172 : ∀ k : Fin 64, (choose mapRel) (11008+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg173 : ∀ k : Fin 64, (choose mapRel) (11072+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg174 : ∀ k : Fin 64, (choose mapRel) (11136+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg175 : ∀ k : Fin 64, (choose mapRel) (11200+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg176 : ∀ k : Fin 64, (choose mapRel) (11264+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg177 : ∀ k : Fin 64, (choose mapRel) (11328+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg178 : ∀ k : Fin 64, (choose mapRel) (11392+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg179 : ∀ k : Fin 64, (choose mapRel) (11456+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg180 : ∀ k : Fin 64, (choose mapRel) (11520+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg181 : ∀ k : Fin 64, (choose mapRel) (11584+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg182 : ∀ k : Fin 64, (choose mapRel) (11648+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg183 : ∀ k : Fin 64, (choose mapRel) (11712+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg184 : ∀ k : Fin 64, (choose mapRel) (11776+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg185 : ∀ k : Fin 64, (choose mapRel) (11840+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg186 : ∀ k : Fin 64, (choose mapRel) (11904+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg187 : ∀ k : Fin 64, (choose mapRel) (11968+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg188 : ∀ k : Fin 64, (choose mapRel) (12032+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg189 : ∀ k : Fin 64, (choose mapRel) (12096+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg190 : ∀ k : Fin 64, (choose mapRel) (12160+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg191 : ∀ k : Fin 64, (choose mapRel) (12224+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg192 : ∀ k : Fin 64, (choose mapRel) (12288+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg193 : ∀ k : Fin 64, (choose mapRel) (12352+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg194 : ∀ k : Fin 64, (choose mapRel) (12416+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg195 : ∀ k : Fin 64, (choose mapRel) (12480+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg196 : ∀ k : Fin 64, (choose mapRel) (12544+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg197 : ∀ k : Fin 64, (choose mapRel) (12608+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg198 : ∀ k : Fin 64, (choose mapRel) (12672+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg199 : ∀ k : Fin 64, (choose mapRel) (12736+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg200 : ∀ k : Fin 64, (choose mapRel) (12800+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg201 : ∀ k : Fin 64, (choose mapRel) (12864+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg202 : ∀ k : Fin 64, (choose mapRel) (12928+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg203 : ∀ k : Fin 64, (choose mapRel) (12992+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg204 : ∀ k : Fin 64, (choose mapRel) (13056+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg205 : ∀ k : Fin 64, (choose mapRel) (13120+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg206 : ∀ k : Fin 64, (choose mapRel) (13184+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg207 : ∀ k : Fin 64, (choose mapRel) (13248+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg208 : ∀ k : Fin 64, (choose mapRel) (13312+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg209 : ∀ k : Fin 64, (choose mapRel) (13376+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg210 : ∀ k : Fin 64, (choose mapRel) (13440+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg211 : ∀ k : Fin 64, (choose mapRel) (13504+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg212 : ∀ k : Fin 64, (choose mapRel) (13568+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg213 : ∀ k : Fin 64, (choose mapRel) (13632+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg214 : ∀ k : Fin 64, (choose mapRel) (13696+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg215 : ∀ k : Fin 64, (choose mapRel) (13760+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg216 : ∀ k : Fin 64, (choose mapRel) (13824+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg217 : ∀ k : Fin 64, (choose mapRel) (13888+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg218 : ∀ k : Fin 64, (choose mapRel) (13952+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg219 : ∀ k : Fin 64, (choose mapRel) (14016+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg220 : ∀ k : Fin 64, (choose mapRel) (14080+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg221 : ∀ k : Fin 64, (choose mapRel) (14144+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg222 : ∀ k : Fin 64, (choose mapRel) (14208+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg223 : ∀ k : Fin 64, (choose mapRel) (14272+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg224 : ∀ k : Fin 64, (choose mapRel) (14336+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg225 : ∀ k : Fin 64, (choose mapRel) (14400+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg226 : ∀ k : Fin 64, (choose mapRel) (14464+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg227 : ∀ k : Fin 64, (choose mapRel) (14528+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg228 : ∀ k : Fin 64, (choose mapRel) (14592+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg229 : ∀ k : Fin 64, (choose mapRel) (14656+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg230 : ∀ k : Fin 64, (choose mapRel) (14720+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg231 : ∀ k : Fin 64, (choose mapRel) (14784+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg232 : ∀ k : Fin 64, (choose mapRel) (14848+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg233 : ∀ k : Fin 64, (choose mapRel) (14912+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg234 : ∀ k : Fin 64, (choose mapRel) (14976+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg235 : ∀ k : Fin 64, (choose mapRel) (15040+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg236 : ∀ k : Fin 64, (choose mapRel) (15104+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg237 : ∀ k : Fin 64, (choose mapRel) (15168+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg238 : ∀ k : Fin 64, (choose mapRel) (15232+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg239 : ∀ k : Fin 64, (choose mapRel) (15296+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg240 : ∀ k : Fin 64, (choose mapRel) (15360+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg241 : ∀ k : Fin 64, (choose mapRel) (15424+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg242 : ∀ k : Fin 64, (choose mapRel) (15488+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg243 : ∀ k : Fin 64, (choose mapRel) (15552+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg244 : ∀ k : Fin 64, (choose mapRel) (15616+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg245 : ∀ k : Fin 64, (choose mapRel) (15680+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg246 : ∀ k : Fin 64, (choose mapRel) (15744+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg247 : ∀ k : Fin 64, (choose mapRel) (15808+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg248 : ∀ k : Fin 64, (choose mapRel) (15872+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg249 : ∀ k : Fin 64, (choose mapRel) (15936+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg250 : ∀ k : Fin 64, (choose mapRel) (16000+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg251 : ∀ k : Fin 64, (choose mapRel) (16064+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg252 : ∀ k : Fin 64, (choose mapRel) (16128+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg253 : ∀ k : Fin 64, (choose mapRel) (16192+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg254 : ∀ k : Fin 64, (choose mapRel) (16256+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg255 : ∀ k : Fin 64, (choose mapRel) (16320+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg256 : ∀ k : Fin 64, (choose mapRel) (16384+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg257 : ∀ k : Fin 64, (choose mapRel) (16448+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg258 : ∀ k : Fin 64, (choose mapRel) (16512+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg259 : ∀ k : Fin 64, (choose mapRel) (16576+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg260 : ∀ k : Fin 64, (choose mapRel) (16640+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg261 : ∀ k : Fin 64, (choose mapRel) (16704+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg262 : ∀ k : Fin 64, (choose mapRel) (16768+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg263 : ∀ k : Fin 64, (choose mapRel) (16832+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg264 : ∀ k : Fin 64, (choose mapRel) (16896+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg265 : ∀ k : Fin 64, (choose mapRel) (16960+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg266 : ∀ k : Fin 64, (choose mapRel) (17024+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg267 : ∀ k : Fin 64, (choose mapRel) (17088+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg268 : ∀ k : Fin 64, (choose mapRel) (17152+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg269 : ∀ k : Fin 64, (choose mapRel) (17216+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg270 : ∀ k : Fin 64, (choose mapRel) (17280+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg271 : ∀ k : Fin 64, (choose mapRel) (17344+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg272 : ∀ k : Fin 64, (choose mapRel) (17408+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg273 : ∀ k : Fin 64, (choose mapRel) (17472+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg274 : ∀ k : Fin 64, (choose mapRel) (17536+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg275 : ∀ k : Fin 64, (choose mapRel) (17600+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg276 : ∀ k : Fin 64, (choose mapRel) (17664+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg277 : ∀ k : Fin 64, (choose mapRel) (17728+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg278 : ∀ k : Fin 64, (choose mapRel) (17792+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg279 : ∀ k : Fin 64, (choose mapRel) (17856+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg280 : ∀ k : Fin 64, (choose mapRel) (17920+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg281 : ∀ k : Fin 64, (choose mapRel) (17984+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg282 : ∀ k : Fin 64, (choose mapRel) (18048+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg283 : ∀ k : Fin 64, (choose mapRel) (18112+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg284 : ∀ k : Fin 64, (choose mapRel) (18176+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg285 : ∀ k : Fin 64, (choose mapRel) (18240+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg286 : ∀ k : Fin 64, (choose mapRel) (18304+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg287 : ∀ k : Fin 64, (choose mapRel) (18368+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg288 : ∀ k : Fin 64, (choose mapRel) (18432+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg289 : ∀ k : Fin 64, (choose mapRel) (18496+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg290 : ∀ k : Fin 64, (choose mapRel) (18560+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg291 : ∀ k : Fin 64, (choose mapRel) (18624+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg292 : ∀ k : Fin 64, (choose mapRel) (18688+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg293 : ∀ k : Fin 64, (choose mapRel) (18752+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg294 : ∀ k : Fin 64, (choose mapRel) (18816+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg295 : ∀ k : Fin 64, (choose mapRel) (18880+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg296 : ∀ k : Fin 64, (choose mapRel) (18944+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg297 : ∀ k : Fin 64, (choose mapRel) (19008+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg298 : ∀ k : Fin 64, (choose mapRel) (19072+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg299 : ∀ k : Fin 64, (choose mapRel) (19136+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg300 : ∀ k : Fin 64, (choose mapRel) (19200+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg301 : ∀ k : Fin 64, (choose mapRel) (19264+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg302 : ∀ k : Fin 64, (choose mapRel) (19328+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg303 : ∀ k : Fin 64, (choose mapRel) (19392+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg304 : ∀ k : Fin 64, (choose mapRel) (19456+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg305 : ∀ k : Fin 64, (choose mapRel) (19520+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg306 : ∀ k : Fin 64, (choose mapRel) (19584+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg307 : ∀ k : Fin 64, (choose mapRel) (19648+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg308 : ∀ k : Fin 64, (choose mapRel) (19712+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg309 : ∀ k : Fin 64, (choose mapRel) (19776+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg310 : ∀ k : Fin 64, (choose mapRel) (19840+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg311 : ∀ k : Fin 64, (choose mapRel) (19904+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg312 : ∀ k : Fin 64, (choose mapRel) (19968+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg313 : ∀ k : Fin 64, (choose mapRel) (20032+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg314 : ∀ k : Fin 64, (choose mapRel) (20096+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg315 : ∀ k : Fin 64, (choose mapRel) (20160+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg316 : ∀ k : Fin 64, (choose mapRel) (20224+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg317 : ∀ k : Fin 64, (choose mapRel) (20288+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg318 : ∀ k : Fin 64, (choose mapRel) (20352+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg319 : ∀ k : Fin 64, (choose mapRel) (20416+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg320 : ∀ k : Fin 64, (choose mapRel) (20480+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg321 : ∀ k : Fin 64, (choose mapRel) (20544+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg322 : ∀ k : Fin 64, (choose mapRel) (20608+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg323 : ∀ k : Fin 64, (choose mapRel) (20672+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg324 : ∀ k : Fin 64, (choose mapRel) (20736+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg325 : ∀ k : Fin 64, (choose mapRel) (20800+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg326 : ∀ k : Fin 64, (choose mapRel) (20864+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg327 : ∀ k : Fin 64, (choose mapRel) (20928+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg328 : ∀ k : Fin 64, (choose mapRel) (20992+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg329 : ∀ k : Fin 64, (choose mapRel) (21056+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg330 : ∀ k : Fin 64, (choose mapRel) (21120+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg331 : ∀ k : Fin 64, (choose mapRel) (21184+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg332 : ∀ k : Fin 64, (choose mapRel) (21248+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg333 : ∀ k : Fin 64, (choose mapRel) (21312+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg334 : ∀ k : Fin 64, (choose mapRel) (21376+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg335 : ∀ k : Fin 64, (choose mapRel) (21440+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg336 : ∀ k : Fin 64, (choose mapRel) (21504+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg337 : ∀ k : Fin 64, (choose mapRel) (21568+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg338 : ∀ k : Fin 64, (choose mapRel) (21632+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg339 : ∀ k : Fin 64, (choose mapRel) (21696+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg340 : ∀ k : Fin 64, (choose mapRel) (21760+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg341 : ∀ k : Fin 64, (choose mapRel) (21824+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg342 : ∀ k : Fin 64, (choose mapRel) (21888+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg343 : ∀ k : Fin 64, (choose mapRel) (21952+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg344 : ∀ k : Fin 64, (choose mapRel) (22016+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg345 : ∀ k : Fin 64, (choose mapRel) (22080+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg346 : ∀ k : Fin 64, (choose mapRel) (22144+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg347 : ∀ k : Fin 64, (choose mapRel) (22208+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg348 : ∀ k : Fin 64, (choose mapRel) (22272+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg349 : ∀ k : Fin 64, (choose mapRel) (22336+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg350 : ∀ k : Fin 64, (choose mapRel) (22400+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg351 : ∀ k : Fin 64, (choose mapRel) (22464+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg352 : ∀ k : Fin 64, (choose mapRel) (22528+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg353 : ∀ k : Fin 64, (choose mapRel) (22592+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg354 : ∀ k : Fin 64, (choose mapRel) (22656+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg355 : ∀ k : Fin 64, (choose mapRel) (22720+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg356 : ∀ k : Fin 64, (choose mapRel) (22784+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg357 : ∀ k : Fin 64, (choose mapRel) (22848+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg358 : ∀ k : Fin 64, (choose mapRel) (22912+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg359 : ∀ k : Fin 64, (choose mapRel) (22976+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg360 : ∀ k : Fin 64, (choose mapRel) (23040+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg361 : ∀ k : Fin 64, (choose mapRel) (23104+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg362 : ∀ k : Fin 64, (choose mapRel) (23168+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg363 : ∀ k : Fin 64, (choose mapRel) (23232+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg364 : ∀ k : Fin 64, (choose mapRel) (23296+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg365 : ∀ k : Fin 64, (choose mapRel) (23360+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg366 : ∀ k : Fin 64, (choose mapRel) (23424+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg367 : ∀ k : Fin 64, (choose mapRel) (23488+k.val) := by
  intro k
  rw [cs mapRel]
  omega
theorem idPg368 : ∀ k : Fin 46, (choose mapRel) (23552+k.val) := by
  intro k
  rw [cs mapRel]
  omega
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem idAtPage (p : Nat) (k : Fin 64) (hp : p ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367]) : (choose mapRel) (64*p+k.val) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p; exact idPg0 k
  · subst p; exact idPg1 k
  · subst p; exact idPg2 k
  · subst p; exact idPg3 k
  · subst p; exact idPg4 k
  · subst p; exact idPg5 k
  · subst p; exact idPg6 k
  · subst p; exact idPg7 k
  · subst p; exact idPg8 k
  · subst p; exact idPg9 k
  · subst p; exact idPg10 k
  · subst p; exact idPg11 k
  · subst p; exact idPg12 k
  · subst p; exact idPg13 k
  · subst p; exact idPg14 k
  · subst p; exact idPg15 k
  · subst p; exact idPg16 k
  · subst p; exact idPg17 k
  · subst p; exact idPg18 k
  · subst p; exact idPg19 k
  · subst p; exact idPg20 k
  · subst p; exact idPg21 k
  · subst p; exact idPg22 k
  · subst p; exact idPg23 k
  · subst p; exact idPg24 k
  · subst p; exact idPg25 k
  · subst p; exact idPg26 k
  · subst p; exact idPg27 k
  · subst p; exact idPg28 k
  · subst p; exact idPg29 k
  · subst p; exact idPg30 k
  · subst p; exact idPg31 k
  · subst p; exact idPg32 k
  · subst p; exact idPg33 k
  · subst p; exact idPg34 k
  · subst p; exact idPg35 k
  · subst p; exact idPg36 k
  · subst p; exact idPg37 k
  · subst p; exact idPg38 k
  · subst p; exact idPg39 k
  · subst p; exact idPg40 k
  · subst p; exact idPg41 k
  · subst p; exact idPg42 k
  · subst p; exact idPg43 k
  · subst p; exact idPg44 k
  · subst p; exact idPg45 k
  · subst p; exact idPg46 k
  · subst p; exact idPg47 k
  · subst p; exact idPg48 k
  · subst p; exact idPg49 k
  · subst p; exact idPg50 k
  · subst p; exact idPg51 k
  · subst p; exact idPg52 k
  · subst p; exact idPg53 k
  · subst p; exact idPg54 k
  · subst p; exact idPg55 k
  · subst p; exact idPg56 k
  · subst p; exact idPg57 k
  · subst p; exact idPg58 k
  · subst p; exact idPg59 k
  · subst p; exact idPg60 k
  · subst p; exact idPg61 k
  · subst p; exact idPg62 k
  · subst p; exact idPg63 k
  · subst p; exact idPg64 k
  · subst p; exact idPg65 k
  · subst p; exact idPg66 k
  · subst p; exact idPg67 k
  · subst p; exact idPg68 k
  · subst p; exact idPg69 k
  · subst p; exact idPg70 k
  · subst p; exact idPg71 k
  · subst p; exact idPg72 k
  · subst p; exact idPg73 k
  · subst p; exact idPg74 k
  · subst p; exact idPg75 k
  · subst p; exact idPg76 k
  · subst p; exact idPg77 k
  · subst p; exact idPg78 k
  · subst p; exact idPg79 k
  · subst p; exact idPg80 k
  · subst p; exact idPg81 k
  · subst p; exact idPg82 k
  · subst p; exact idPg83 k
  · subst p; exact idPg84 k
  · subst p; exact idPg85 k
  · subst p; exact idPg86 k
  · subst p; exact idPg87 k
  · subst p; exact idPg88 k
  · subst p; exact idPg89 k
  · subst p; exact idPg90 k
  · subst p; exact idPg91 k
  · subst p; exact idPg92 k
  · subst p; exact idPg93 k
  · subst p; exact idPg94 k
  · subst p; exact idPg95 k
  · subst p; exact idPg96 k
  · subst p; exact idPg97 k
  · subst p; exact idPg98 k
  · subst p; exact idPg99 k
  · subst p; exact idPg100 k
  · subst p; exact idPg101 k
  · subst p; exact idPg102 k
  · subst p; exact idPg103 k
  · subst p; exact idPg104 k
  · subst p; exact idPg105 k
  · subst p; exact idPg106 k
  · subst p; exact idPg107 k
  · subst p; exact idPg108 k
  · subst p; exact idPg109 k
  · subst p; exact idPg110 k
  · subst p; exact idPg111 k
  · subst p; exact idPg112 k
  · subst p; exact idPg113 k
  · subst p; exact idPg114 k
  · subst p; exact idPg115 k
  · subst p; exact idPg116 k
  · subst p; exact idPg117 k
  · subst p; exact idPg118 k
  · subst p; exact idPg119 k
  · subst p; exact idPg120 k
  · subst p; exact idPg121 k
  · subst p; exact idPg122 k
  · subst p; exact idPg123 k
  · subst p; exact idPg124 k
  · subst p; exact idPg125 k
  · subst p; exact idPg126 k
  · subst p; exact idPg127 k
  · subst p; exact idPg128 k
  · subst p; exact idPg129 k
  · subst p; exact idPg130 k
  · subst p; exact idPg131 k
  · subst p; exact idPg132 k
  · subst p; exact idPg133 k
  · subst p; exact idPg134 k
  · subst p; exact idPg135 k
  · subst p; exact idPg136 k
  · subst p; exact idPg137 k
  · subst p; exact idPg138 k
  · subst p; exact idPg139 k
  · subst p; exact idPg140 k
  · subst p; exact idPg141 k
  · subst p; exact idPg142 k
  · subst p; exact idPg143 k
  · subst p; exact idPg144 k
  · subst p; exact idPg145 k
  · subst p; exact idPg146 k
  · subst p; exact idPg147 k
  · subst p; exact idPg148 k
  · subst p; exact idPg149 k
  · subst p; exact idPg150 k
  · subst p; exact idPg151 k
  · subst p; exact idPg152 k
  · subst p; exact idPg153 k
  · subst p; exact idPg154 k
  · subst p; exact idPg155 k
  · subst p; exact idPg156 k
  · subst p; exact idPg157 k
  · subst p; exact idPg158 k
  · subst p; exact idPg159 k
  · subst p; exact idPg160 k
  · subst p; exact idPg161 k
  · subst p; exact idPg162 k
  · subst p; exact idPg163 k
  · subst p; exact idPg164 k
  · subst p; exact idPg165 k
  · subst p; exact idPg166 k
  · subst p; exact idPg167 k
  · subst p; exact idPg168 k
  · subst p; exact idPg169 k
  · subst p; exact idPg170 k
  · subst p; exact idPg171 k
  · subst p; exact idPg172 k
  · subst p; exact idPg173 k
  · subst p; exact idPg174 k
  · subst p; exact idPg175 k
  · subst p; exact idPg176 k
  · subst p; exact idPg177 k
  · subst p; exact idPg178 k
  · subst p; exact idPg179 k
  · subst p; exact idPg180 k
  · subst p; exact idPg181 k
  · subst p; exact idPg182 k
  · subst p; exact idPg183 k
  · subst p; exact idPg184 k
  · subst p; exact idPg185 k
  · subst p; exact idPg186 k
  · subst p; exact idPg187 k
  · subst p; exact idPg188 k
  · subst p; exact idPg189 k
  · subst p; exact idPg190 k
  · subst p; exact idPg191 k
  · subst p; exact idPg192 k
  · subst p; exact idPg193 k
  · subst p; exact idPg194 k
  · subst p; exact idPg195 k
  · subst p; exact idPg196 k
  · subst p; exact idPg197 k
  · subst p; exact idPg198 k
  · subst p; exact idPg199 k
  · subst p; exact idPg200 k
  · subst p; exact idPg201 k
  · subst p; exact idPg202 k
  · subst p; exact idPg203 k
  · subst p; exact idPg204 k
  · subst p; exact idPg205 k
  · subst p; exact idPg206 k
  · subst p; exact idPg207 k
  · subst p; exact idPg208 k
  · subst p; exact idPg209 k
  · subst p; exact idPg210 k
  · subst p; exact idPg211 k
  · subst p; exact idPg212 k
  · subst p; exact idPg213 k
  · subst p; exact idPg214 k
  · subst p; exact idPg215 k
  · subst p; exact idPg216 k
  · subst p; exact idPg217 k
  · subst p; exact idPg218 k
  · subst p; exact idPg219 k
  · subst p; exact idPg220 k
  · subst p; exact idPg221 k
  · subst p; exact idPg222 k
  · subst p; exact idPg223 k
  · subst p; exact idPg224 k
  · subst p; exact idPg225 k
  · subst p; exact idPg226 k
  · subst p; exact idPg227 k
  · subst p; exact idPg228 k
  · subst p; exact idPg229 k
  · subst p; exact idPg230 k
  · subst p; exact idPg231 k
  · subst p; exact idPg232 k
  · subst p; exact idPg233 k
  · subst p; exact idPg234 k
  · subst p; exact idPg235 k
  · subst p; exact idPg236 k
  · subst p; exact idPg237 k
  · subst p; exact idPg238 k
  · subst p; exact idPg239 k
  · subst p; exact idPg240 k
  · subst p; exact idPg241 k
  · subst p; exact idPg242 k
  · subst p; exact idPg243 k
  · subst p; exact idPg244 k
  · subst p; exact idPg245 k
  · subst p; exact idPg246 k
  · subst p; exact idPg247 k
  · subst p; exact idPg248 k
  · subst p; exact idPg249 k
  · subst p; exact idPg250 k
  · subst p; exact idPg251 k
  · subst p; exact idPg252 k
  · subst p; exact idPg253 k
  · subst p; exact idPg254 k
  · subst p; exact idPg255 k
  · subst p; exact idPg256 k
  · subst p; exact idPg257 k
  · subst p; exact idPg258 k
  · subst p; exact idPg259 k
  · subst p; exact idPg260 k
  · subst p; exact idPg261 k
  · subst p; exact idPg262 k
  · subst p; exact idPg263 k
  · subst p; exact idPg264 k
  · subst p; exact idPg265 k
  · subst p; exact idPg266 k
  · subst p; exact idPg267 k
  · subst p; exact idPg268 k
  · subst p; exact idPg269 k
  · subst p; exact idPg270 k
  · subst p; exact idPg271 k
  · subst p; exact idPg272 k
  · subst p; exact idPg273 k
  · subst p; exact idPg274 k
  · subst p; exact idPg275 k
  · subst p; exact idPg276 k
  · subst p; exact idPg277 k
  · subst p; exact idPg278 k
  · subst p; exact idPg279 k
  · subst p; exact idPg280 k
  · subst p; exact idPg281 k
  · subst p; exact idPg282 k
  · subst p; exact idPg283 k
  · subst p; exact idPg284 k
  · subst p; exact idPg285 k
  · subst p; exact idPg286 k
  · subst p; exact idPg287 k
  · subst p; exact idPg288 k
  · subst p; exact idPg289 k
  · subst p; exact idPg290 k
  · subst p; exact idPg291 k
  · subst p; exact idPg292 k
  · subst p; exact idPg293 k
  · subst p; exact idPg294 k
  · subst p; exact idPg295 k
  · subst p; exact idPg296 k
  · subst p; exact idPg297 k
  · subst p; exact idPg298 k
  · subst p; exact idPg299 k
  · subst p; exact idPg300 k
  · subst p; exact idPg301 k
  · subst p; exact idPg302 k
  · subst p; exact idPg303 k
  · subst p; exact idPg304 k
  · subst p; exact idPg305 k
  · subst p; exact idPg306 k
  · subst p; exact idPg307 k
  · subst p; exact idPg308 k
  · subst p; exact idPg309 k
  · subst p; exact idPg310 k
  · subst p; exact idPg311 k
  · subst p; exact idPg312 k
  · subst p; exact idPg313 k
  · subst p; exact idPg314 k
  · subst p; exact idPg315 k
  · subst p; exact idPg316 k
  · subst p; exact idPg317 k
  · subst p; exact idPg318 k
  · subst p; exact idPg319 k
  · subst p; exact idPg320 k
  · subst p; exact idPg321 k
  · subst p; exact idPg322 k
  · subst p; exact idPg323 k
  · subst p; exact idPg324 k
  · subst p; exact idPg325 k
  · subst p; exact idPg326 k
  · subst p; exact idPg327 k
  · subst p; exact idPg328 k
  · subst p; exact idPg329 k
  · subst p; exact idPg330 k
  · subst p; exact idPg331 k
  · subst p; exact idPg332 k
  · subst p; exact idPg333 k
  · subst p; exact idPg334 k
  · subst p; exact idPg335 k
  · subst p; exact idPg336 k
  · subst p; exact idPg337 k
  · subst p; exact idPg338 k
  · subst p; exact idPg339 k
  · subst p; exact idPg340 k
  · subst p; exact idPg341 k
  · subst p; exact idPg342 k
  · subst p; exact idPg343 k
  · subst p; exact idPg344 k
  · subst p; exact idPg345 k
  · subst p; exact idPg346 k
  · subst p; exact idPg347 k
  · subst p; exact idPg348 k
  · subst p; exact idPg349 k
  · subst p; exact idPg350 k
  · subst p; exact idPg351 k
  · subst p; exact idPg352 k
  · subst p; exact idPg353 k
  · subst p; exact idPg354 k
  · subst p; exact idPg355 k
  · subst p; exact idPg356 k
  · subst p; exact idPg357 k
  · subst p; exact idPg358 k
  · subst p; exact idPg359 k
  · subst p; exact idPg360 k
  · subst p; exact idPg361 k
  · subst p; exact idPg362 k
  · subst p; exact idPg363 k
  · subst p; exact idPg364 k
  · subst p; exact idPg365 k
  · subst p; exact idPg366 k
  · subst p; exact idPg367 k
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem idEq (i : Nat) (hi : i<23598) : (choose mapRel) i := by
  by_cases h : i<23552
  · have hp : i/64 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    have e := idAtPage (i/64) ⟨i%64,by omega⟩ hp
    rw [show 64*(i/64)+i%64=i by omega] at e
    exact e
  · have e := idPg368 ⟨i-23552,by omega⟩
    rw [show 23552+(i-23552)=i by omega] at e
    exact e

end P080RouteQA
