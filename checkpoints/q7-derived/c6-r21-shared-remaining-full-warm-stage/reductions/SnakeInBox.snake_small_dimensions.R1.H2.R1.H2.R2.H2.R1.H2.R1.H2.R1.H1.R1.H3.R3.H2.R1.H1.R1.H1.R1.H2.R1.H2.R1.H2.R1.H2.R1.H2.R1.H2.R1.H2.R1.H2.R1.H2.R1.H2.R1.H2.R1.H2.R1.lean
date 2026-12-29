import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem c6OutRefBank : ∃ b : Nat → Nat, b=(fun i : Nat => let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x5fe3dc485f801f02ca00bc1578443030e016c08380f105620c6c06882f3056a082c202809f048601641ce813b0406042408a82cd00de063410c817705c6000c10d80cf08c60414234848101da1e340df801900a600ec04c80dd0386119c0478071066602e40d8813f02ae039c13b83fd030a182c0168005 else 0xd203640368111006a26b410b83e908660324106830b02d200f4093803f00ea03ec0a580e3013a0c2405282f70682095c0f98041019614643048017099643440e981ed02de433c2fa813109e600ac0d183831206062c1dd81d100a2008403084f9000e003486990d503ea125c20780a9039a120c13084c3) else (if page < 3 then 0xc2a0c4c18783ff028a06a415982670c0e02ec70e85330a4609040af81f1002a0004009800b005200441f6800904de09e41cb8265057a043408783250382015c007808b03d601fc0b6802705f602541bb82e50086025c0d082e107a6097c02a801d027a096403980f3046e113411d8083058e018c0438135 else (if page < 4 then 0x3ae072c01990b70606094406a802303de00c403282c900d6081417a839506f242ec0b08139026e042c02e819502520df40ff83e508d607ec0a38113158a08a4050805f02aa006c07c8431067208540f4820f152e0a3c1d2819b004a2b642fb822b086e05041098223059603bc139817d01c2046c160849b else 0x33814902a608e4023814d039e07e4174842104f611641ba8121063203dc216815901260d5c126817300720fc402482d10bf60adc21e832b06d203fc01b80d3017a013c1fb83210122012c07580c502ea011415c823503ee0d14057831501820464026815d0942065c2278079)))
  (v >>> (15*(i%64))) &&& 32767) := ⟨_,rfl⟩
def H1 : Prop := ∀ f : Nat → Bool, (∀ i<6831, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<314, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (6831+i) : Nat).testBit k ∧ f (k/2)=(k%2==0)
def H2 : Prop := ∀ f : Nat → Bool, (∀ i<14943, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6ProjectedBank) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → (∀ i<7145, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i : Nat).testBit k ∧ f (k/2)=(k%2==0)) → ∀ i<16337, ∃ k, ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1.c6MidBank) i : Nat).testBit k ∧ f (k/2) = (k%2 == 0)
theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 f ho hp
  have hn := h1 f hp
  apply h2 f ho
  intro i hi
  by_cases e : i < 6831
  · exact hp i e
  · have hh := hn (i-6831) (by omega)
    rw [show 6831+(i-6831)=i by omega] at hh
    exact hh
end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
