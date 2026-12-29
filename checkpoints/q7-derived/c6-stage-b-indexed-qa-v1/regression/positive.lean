-- Generated exact-application parser QA only; no Mathlib, no certified target or checker credit.
import Lean

example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaBank) ((qaIndex) (i)) = qaBank (qaIndex i) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaBank) ((qaFinal) (i)/2) = qaBank ((qaFinal i) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaBank) i = qaBank i := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaCat) ((qaFinal) (i)/2) = qaCat ((qaFinal i) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaCat) (i) = qaCat i := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaIndex) (i) = qaIndex i := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaFinal) (i)%2 = (qaFinal i) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (i : Nat) : (qaFinal) (i)/2 = (qaFinal i) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 3) : (qaBank) ((qaFinal) (18112+j.val)/2) = qaBank ((qaFinal (18112 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 3) : (qaBank) (18112+j.val) = qaBank (18112 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 3) : (qaCat) ((qaFinal) (18112+j.val)/2) = qaCat ((qaFinal (18112 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 3) : (qaFinal) (18112+j.val)%2 = (qaFinal (18112 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 3) : (qaFinal) (18112+j.val)/2 = (qaFinal (18112 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 30) : (qaBank) ((qaFinal) (17472+j.val)/2) = qaBank ((qaFinal (17472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 30) : (qaBank) (17472+j.val) = qaBank (17472 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 30) : (qaCat) ((qaFinal) (17472+j.val)/2) = qaCat ((qaFinal (17472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 30) : (qaFinal) (17472+j.val)%2 = (qaFinal (17472 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 30) : (qaFinal) (17472+j.val)/2 = (qaFinal (17472 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 47) : (qaBank) ((qaIndex) (7552+j.val)) = qaBank (qaIndex (7552 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 47) : (qaCat) (7552+j.val) = qaCat (7552 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 47) : (qaIndex) (7552+j.val) = qaIndex (7552 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 53) : (qaBank) ((qaIndex) (8640+j.val)) = qaBank (qaIndex (8640 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 53) : (qaCat) (8640+j.val) = qaCat (8640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 53) : (qaIndex) (8640+j.val) = qaIndex (8640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 58) : (qaBank) ((qaIndex) (7808+j.val)) = qaBank (qaIndex (7808 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 58) : (qaCat) (7808+j.val) = qaCat (7808 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 58) : (qaIndex) (7808+j.val) = qaIndex (7808 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 60) : (qaBank) ((qaIndex) (7872+j.val)) = qaBank (qaIndex (7872 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 60) : (qaCat) (7872+j.val) = qaCat (7872 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 60) : (qaIndex) (7872+j.val) = qaIndex (7872 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (0+j.val)) = qaBank (qaIndex (0 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1024+j.val)) = qaBank (qaIndex (1024 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1088+j.val)) = qaBank (qaIndex (1088 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1152+j.val)) = qaBank (qaIndex (1152 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1216+j.val)) = qaBank (qaIndex (1216 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (128+j.val)) = qaBank (qaIndex (128 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1280+j.val)) = qaBank (qaIndex (1280 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1344+j.val)) = qaBank (qaIndex (1344 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1408+j.val)) = qaBank (qaIndex (1408 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1472+j.val)) = qaBank (qaIndex (1472 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1536+j.val)) = qaBank (qaIndex (1536 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1600+j.val)) = qaBank (qaIndex (1600 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1664+j.val)) = qaBank (qaIndex (1664 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1728+j.val)) = qaBank (qaIndex (1728 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1792+j.val)) = qaBank (qaIndex (1792 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1856+j.val)) = qaBank (qaIndex (1856 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (192+j.val)) = qaBank (qaIndex (192 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1920+j.val)) = qaBank (qaIndex (1920 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (1984+j.val)) = qaBank (qaIndex (1984 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2048+j.val)) = qaBank (qaIndex (2048 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2112+j.val)) = qaBank (qaIndex (2112 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2176+j.val)) = qaBank (qaIndex (2176 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2240+j.val)) = qaBank (qaIndex (2240 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2304+j.val)) = qaBank (qaIndex (2304 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2368+j.val)) = qaBank (qaIndex (2368 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2432+j.val)) = qaBank (qaIndex (2432 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2496+j.val)) = qaBank (qaIndex (2496 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (256+j.val)) = qaBank (qaIndex (256 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2560+j.val)) = qaBank (qaIndex (2560 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2624+j.val)) = qaBank (qaIndex (2624 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2688+j.val)) = qaBank (qaIndex (2688 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2752+j.val)) = qaBank (qaIndex (2752 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2816+j.val)) = qaBank (qaIndex (2816 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2880+j.val)) = qaBank (qaIndex (2880 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (2944+j.val)) = qaBank (qaIndex (2944 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3008+j.val)) = qaBank (qaIndex (3008 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3072+j.val)) = qaBank (qaIndex (3072 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3136+j.val)) = qaBank (qaIndex (3136 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (320+j.val)) = qaBank (qaIndex (320 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3200+j.val)) = qaBank (qaIndex (3200 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3264+j.val)) = qaBank (qaIndex (3264 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3328+j.val)) = qaBank (qaIndex (3328 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3392+j.val)) = qaBank (qaIndex (3392 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3456+j.val)) = qaBank (qaIndex (3456 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3520+j.val)) = qaBank (qaIndex (3520 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3584+j.val)) = qaBank (qaIndex (3584 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3648+j.val)) = qaBank (qaIndex (3648 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3712+j.val)) = qaBank (qaIndex (3712 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3776+j.val)) = qaBank (qaIndex (3776 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (384+j.val)) = qaBank (qaIndex (384 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3840+j.val)) = qaBank (qaIndex (3840 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3904+j.val)) = qaBank (qaIndex (3904 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (3968+j.val)) = qaBank (qaIndex (3968 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4032+j.val)) = qaBank (qaIndex (4032 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4096+j.val)) = qaBank (qaIndex (4096 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4160+j.val)) = qaBank (qaIndex (4160 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4224+j.val)) = qaBank (qaIndex (4224 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4288+j.val)) = qaBank (qaIndex (4288 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4352+j.val)) = qaBank (qaIndex (4352 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4416+j.val)) = qaBank (qaIndex (4416 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (448+j.val)) = qaBank (qaIndex (448 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4480+j.val)) = qaBank (qaIndex (4480 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4544+j.val)) = qaBank (qaIndex (4544 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4608+j.val)) = qaBank (qaIndex (4608 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4672+j.val)) = qaBank (qaIndex (4672 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4736+j.val)) = qaBank (qaIndex (4736 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4800+j.val)) = qaBank (qaIndex (4800 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4864+j.val)) = qaBank (qaIndex (4864 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4928+j.val)) = qaBank (qaIndex (4928 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (4992+j.val)) = qaBank (qaIndex (4992 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5056+j.val)) = qaBank (qaIndex (5056 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (512+j.val)) = qaBank (qaIndex (512 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5120+j.val)) = qaBank (qaIndex (5120 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5184+j.val)) = qaBank (qaIndex (5184 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5248+j.val)) = qaBank (qaIndex (5248 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5312+j.val)) = qaBank (qaIndex (5312 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5376+j.val)) = qaBank (qaIndex (5376 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5440+j.val)) = qaBank (qaIndex (5440 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5504+j.val)) = qaBank (qaIndex (5504 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5568+j.val)) = qaBank (qaIndex (5568 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5632+j.val)) = qaBank (qaIndex (5632 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5696+j.val)) = qaBank (qaIndex (5696 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (576+j.val)) = qaBank (qaIndex (576 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5760+j.val)) = qaBank (qaIndex (5760 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5824+j.val)) = qaBank (qaIndex (5824 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5888+j.val)) = qaBank (qaIndex (5888 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (5952+j.val)) = qaBank (qaIndex (5952 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6016+j.val)) = qaBank (qaIndex (6016 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6080+j.val)) = qaBank (qaIndex (6080 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6144+j.val)) = qaBank (qaIndex (6144 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6208+j.val)) = qaBank (qaIndex (6208 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6272+j.val)) = qaBank (qaIndex (6272 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6336+j.val)) = qaBank (qaIndex (6336 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (64+j.val)) = qaBank (qaIndex (64 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (640+j.val)) = qaBank (qaIndex (640 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6400+j.val)) = qaBank (qaIndex (6400 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6464+j.val)) = qaBank (qaIndex (6464 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6528+j.val)) = qaBank (qaIndex (6528 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6592+j.val)) = qaBank (qaIndex (6592 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6656+j.val)) = qaBank (qaIndex (6656 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6720+j.val)) = qaBank (qaIndex (6720 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6784+j.val)) = qaBank (qaIndex (6784 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6848+j.val)) = qaBank (qaIndex (6848 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6912+j.val)) = qaBank (qaIndex (6912 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (6976+j.val)) = qaBank (qaIndex (6976 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (704+j.val)) = qaBank (qaIndex (704 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7040+j.val)) = qaBank (qaIndex (7040 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7104+j.val)) = qaBank (qaIndex (7104 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7168+j.val)) = qaBank (qaIndex (7168 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7232+j.val)) = qaBank (qaIndex (7232 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7296+j.val)) = qaBank (qaIndex (7296 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7360+j.val)) = qaBank (qaIndex (7360 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7424+j.val)) = qaBank (qaIndex (7424 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7488+j.val)) = qaBank (qaIndex (7488 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7552+j.val)) = qaBank (qaIndex (7552 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7616+j.val)) = qaBank (qaIndex (7616 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (768+j.val)) = qaBank (qaIndex (768 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7680+j.val)) = qaBank (qaIndex (7680 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7744+j.val)) = qaBank (qaIndex (7744 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7808+j.val)) = qaBank (qaIndex (7808 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7872+j.val)) = qaBank (qaIndex (7872 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (7936+j.val)) = qaBank (qaIndex (7936 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8000+j.val)) = qaBank (qaIndex (8000 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8064+j.val)) = qaBank (qaIndex (8064 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8128+j.val)) = qaBank (qaIndex (8128 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8192+j.val)) = qaBank (qaIndex (8192 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8256+j.val)) = qaBank (qaIndex (8256 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (832+j.val)) = qaBank (qaIndex (832 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8320+j.val)) = qaBank (qaIndex (8320 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8384+j.val)) = qaBank (qaIndex (8384 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8448+j.val)) = qaBank (qaIndex (8448 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8512+j.val)) = qaBank (qaIndex (8512 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (8576+j.val)) = qaBank (qaIndex (8576 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (896+j.val)) = qaBank (qaIndex (896 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaIndex) (960+j.val)) = qaBank (qaIndex (960 + j.val)) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (0+j.val)/2) = qaBank ((qaFinal (0 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10048+j.val)/2) = qaBank ((qaFinal (10048 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10112+j.val)/2) = qaBank ((qaFinal (10112 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10176+j.val)/2) = qaBank ((qaFinal (10176 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1024+j.val)/2) = qaBank ((qaFinal (1024 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10240+j.val)/2) = qaBank ((qaFinal (10240 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10304+j.val)/2) = qaBank ((qaFinal (10304 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10368+j.val)/2) = qaBank ((qaFinal (10368 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10432+j.val)/2) = qaBank ((qaFinal (10432 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10496+j.val)/2) = qaBank ((qaFinal (10496 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10560+j.val)/2) = qaBank ((qaFinal (10560 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10624+j.val)/2) = qaBank ((qaFinal (10624 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10688+j.val)/2) = qaBank ((qaFinal (10688 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10752+j.val)/2) = qaBank ((qaFinal (10752 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10816+j.val)/2) = qaBank ((qaFinal (10816 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1088+j.val)/2) = qaBank ((qaFinal (1088 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10880+j.val)/2) = qaBank ((qaFinal (10880 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (10944+j.val)/2) = qaBank ((qaFinal (10944 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11008+j.val)/2) = qaBank ((qaFinal (11008 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11072+j.val)/2) = qaBank ((qaFinal (11072 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11136+j.val)/2) = qaBank ((qaFinal (11136 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11200+j.val)/2) = qaBank ((qaFinal (11200 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11264+j.val)/2) = qaBank ((qaFinal (11264 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11328+j.val)/2) = qaBank ((qaFinal (11328 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11392+j.val)/2) = qaBank ((qaFinal (11392 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11456+j.val)/2) = qaBank ((qaFinal (11456 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1152+j.val)/2) = qaBank ((qaFinal (1152 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11520+j.val)/2) = qaBank ((qaFinal (11520 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11584+j.val)/2) = qaBank ((qaFinal (11584 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11648+j.val)/2) = qaBank ((qaFinal (11648 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11712+j.val)/2) = qaBank ((qaFinal (11712 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11776+j.val)/2) = qaBank ((qaFinal (11776 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11840+j.val)/2) = qaBank ((qaFinal (11840 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11904+j.val)/2) = qaBank ((qaFinal (11904 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (11968+j.val)/2) = qaBank ((qaFinal (11968 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12032+j.val)/2) = qaBank ((qaFinal (12032 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12096+j.val)/2) = qaBank ((qaFinal (12096 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1216+j.val)/2) = qaBank ((qaFinal (1216 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12160+j.val)/2) = qaBank ((qaFinal (12160 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12224+j.val)/2) = qaBank ((qaFinal (12224 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12288+j.val)/2) = qaBank ((qaFinal (12288 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12352+j.val)/2) = qaBank ((qaFinal (12352 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12416+j.val)/2) = qaBank ((qaFinal (12416 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12480+j.val)/2) = qaBank ((qaFinal (12480 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12544+j.val)/2) = qaBank ((qaFinal (12544 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12608+j.val)/2) = qaBank ((qaFinal (12608 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12672+j.val)/2) = qaBank ((qaFinal (12672 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12736+j.val)/2) = qaBank ((qaFinal (12736 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (128+j.val)/2) = qaBank ((qaFinal (128 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1280+j.val)/2) = qaBank ((qaFinal (1280 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12800+j.val)/2) = qaBank ((qaFinal (12800 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12864+j.val)/2) = qaBank ((qaFinal (12864 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12928+j.val)/2) = qaBank ((qaFinal (12928 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (12992+j.val)/2) = qaBank ((qaFinal (12992 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13056+j.val)/2) = qaBank ((qaFinal (13056 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13120+j.val)/2) = qaBank ((qaFinal (13120 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13184+j.val)/2) = qaBank ((qaFinal (13184 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13248+j.val)/2) = qaBank ((qaFinal (13248 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13312+j.val)/2) = qaBank ((qaFinal (13312 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13376+j.val)/2) = qaBank ((qaFinal (13376 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1344+j.val)/2) = qaBank ((qaFinal (1344 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13440+j.val)/2) = qaBank ((qaFinal (13440 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13504+j.val)/2) = qaBank ((qaFinal (13504 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13568+j.val)/2) = qaBank ((qaFinal (13568 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13632+j.val)/2) = qaBank ((qaFinal (13632 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13696+j.val)/2) = qaBank ((qaFinal (13696 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13760+j.val)/2) = qaBank ((qaFinal (13760 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13824+j.val)/2) = qaBank ((qaFinal (13824 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13888+j.val)/2) = qaBank ((qaFinal (13888 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (13952+j.val)/2) = qaBank ((qaFinal (13952 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14016+j.val)/2) = qaBank ((qaFinal (14016 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1408+j.val)/2) = qaBank ((qaFinal (1408 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14080+j.val)/2) = qaBank ((qaFinal (14080 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14144+j.val)/2) = qaBank ((qaFinal (14144 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14208+j.val)/2) = qaBank ((qaFinal (14208 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14272+j.val)/2) = qaBank ((qaFinal (14272 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14336+j.val)/2) = qaBank ((qaFinal (14336 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14400+j.val)/2) = qaBank ((qaFinal (14400 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14464+j.val)/2) = qaBank ((qaFinal (14464 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14528+j.val)/2) = qaBank ((qaFinal (14528 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14592+j.val)/2) = qaBank ((qaFinal (14592 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14656+j.val)/2) = qaBank ((qaFinal (14656 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1472+j.val)/2) = qaBank ((qaFinal (1472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14720+j.val)/2) = qaBank ((qaFinal (14720 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14784+j.val)/2) = qaBank ((qaFinal (14784 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14848+j.val)/2) = qaBank ((qaFinal (14848 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14912+j.val)/2) = qaBank ((qaFinal (14912 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (14976+j.val)/2) = qaBank ((qaFinal (14976 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15040+j.val)/2) = qaBank ((qaFinal (15040 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15104+j.val)/2) = qaBank ((qaFinal (15104 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15168+j.val)/2) = qaBank ((qaFinal (15168 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15232+j.val)/2) = qaBank ((qaFinal (15232 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15296+j.val)/2) = qaBank ((qaFinal (15296 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1536+j.val)/2) = qaBank ((qaFinal (1536 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15360+j.val)/2) = qaBank ((qaFinal (15360 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15424+j.val)/2) = qaBank ((qaFinal (15424 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15488+j.val)/2) = qaBank ((qaFinal (15488 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15552+j.val)/2) = qaBank ((qaFinal (15552 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15616+j.val)/2) = qaBank ((qaFinal (15616 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15680+j.val)/2) = qaBank ((qaFinal (15680 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15744+j.val)/2) = qaBank ((qaFinal (15744 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15808+j.val)/2) = qaBank ((qaFinal (15808 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15872+j.val)/2) = qaBank ((qaFinal (15872 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (15936+j.val)/2) = qaBank ((qaFinal (15936 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1600+j.val)/2) = qaBank ((qaFinal (1600 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16000+j.val)/2) = qaBank ((qaFinal (16000 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16064+j.val)/2) = qaBank ((qaFinal (16064 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16128+j.val)/2) = qaBank ((qaFinal (16128 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16192+j.val)/2) = qaBank ((qaFinal (16192 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16256+j.val)/2) = qaBank ((qaFinal (16256 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16320+j.val)/2) = qaBank ((qaFinal (16320 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16384+j.val)/2) = qaBank ((qaFinal (16384 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16448+j.val)/2) = qaBank ((qaFinal (16448 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16512+j.val)/2) = qaBank ((qaFinal (16512 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16576+j.val)/2) = qaBank ((qaFinal (16576 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1664+j.val)/2) = qaBank ((qaFinal (1664 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16640+j.val)/2) = qaBank ((qaFinal (16640 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16704+j.val)/2) = qaBank ((qaFinal (16704 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16768+j.val)/2) = qaBank ((qaFinal (16768 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16832+j.val)/2) = qaBank ((qaFinal (16832 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16896+j.val)/2) = qaBank ((qaFinal (16896 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (16960+j.val)/2) = qaBank ((qaFinal (16960 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17024+j.val)/2) = qaBank ((qaFinal (17024 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17088+j.val)/2) = qaBank ((qaFinal (17088 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17152+j.val)/2) = qaBank ((qaFinal (17152 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17216+j.val)/2) = qaBank ((qaFinal (17216 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1728+j.val)/2) = qaBank ((qaFinal (1728 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17280+j.val)/2) = qaBank ((qaFinal (17280 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17344+j.val)/2) = qaBank ((qaFinal (17344 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17408+j.val)/2) = qaBank ((qaFinal (17408 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17472+j.val)/2) = qaBank ((qaFinal (17472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17536+j.val)/2) = qaBank ((qaFinal (17536 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17600+j.val)/2) = qaBank ((qaFinal (17600 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17664+j.val)/2) = qaBank ((qaFinal (17664 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17728+j.val)/2) = qaBank ((qaFinal (17728 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17792+j.val)/2) = qaBank ((qaFinal (17792 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17856+j.val)/2) = qaBank ((qaFinal (17856 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1792+j.val)/2) = qaBank ((qaFinal (1792 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17920+j.val)/2) = qaBank ((qaFinal (17920 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (17984+j.val)/2) = qaBank ((qaFinal (17984 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (18048+j.val)/2) = qaBank ((qaFinal (18048 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1856+j.val)/2) = qaBank ((qaFinal (1856 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (192+j.val)/2) = qaBank ((qaFinal (192 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1920+j.val)/2) = qaBank ((qaFinal (1920 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (1984+j.val)/2) = qaBank ((qaFinal (1984 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2048+j.val)/2) = qaBank ((qaFinal (2048 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2112+j.val)/2) = qaBank ((qaFinal (2112 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2176+j.val)/2) = qaBank ((qaFinal (2176 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2240+j.val)/2) = qaBank ((qaFinal (2240 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2304+j.val)/2) = qaBank ((qaFinal (2304 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2368+j.val)/2) = qaBank ((qaFinal (2368 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2432+j.val)/2) = qaBank ((qaFinal (2432 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2496+j.val)/2) = qaBank ((qaFinal (2496 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (256+j.val)/2) = qaBank ((qaFinal (256 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2560+j.val)/2) = qaBank ((qaFinal (2560 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2624+j.val)/2) = qaBank ((qaFinal (2624 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2688+j.val)/2) = qaBank ((qaFinal (2688 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2752+j.val)/2) = qaBank ((qaFinal (2752 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2816+j.val)/2) = qaBank ((qaFinal (2816 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2880+j.val)/2) = qaBank ((qaFinal (2880 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (2944+j.val)/2) = qaBank ((qaFinal (2944 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3008+j.val)/2) = qaBank ((qaFinal (3008 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3072+j.val)/2) = qaBank ((qaFinal (3072 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3136+j.val)/2) = qaBank ((qaFinal (3136 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (320+j.val)/2) = qaBank ((qaFinal (320 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3200+j.val)/2) = qaBank ((qaFinal (3200 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3264+j.val)/2) = qaBank ((qaFinal (3264 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3328+j.val)/2) = qaBank ((qaFinal (3328 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3392+j.val)/2) = qaBank ((qaFinal (3392 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3456+j.val)/2) = qaBank ((qaFinal (3456 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3520+j.val)/2) = qaBank ((qaFinal (3520 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3584+j.val)/2) = qaBank ((qaFinal (3584 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3648+j.val)/2) = qaBank ((qaFinal (3648 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3712+j.val)/2) = qaBank ((qaFinal (3712 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3776+j.val)/2) = qaBank ((qaFinal (3776 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (384+j.val)/2) = qaBank ((qaFinal (384 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3840+j.val)/2) = qaBank ((qaFinal (3840 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3904+j.val)/2) = qaBank ((qaFinal (3904 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (3968+j.val)/2) = qaBank ((qaFinal (3968 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4032+j.val)/2) = qaBank ((qaFinal (4032 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4096+j.val)/2) = qaBank ((qaFinal (4096 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4160+j.val)/2) = qaBank ((qaFinal (4160 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4224+j.val)/2) = qaBank ((qaFinal (4224 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4288+j.val)/2) = qaBank ((qaFinal (4288 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4352+j.val)/2) = qaBank ((qaFinal (4352 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4416+j.val)/2) = qaBank ((qaFinal (4416 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (448+j.val)/2) = qaBank ((qaFinal (448 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4480+j.val)/2) = qaBank ((qaFinal (4480 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4544+j.val)/2) = qaBank ((qaFinal (4544 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4608+j.val)/2) = qaBank ((qaFinal (4608 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4672+j.val)/2) = qaBank ((qaFinal (4672 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4736+j.val)/2) = qaBank ((qaFinal (4736 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4800+j.val)/2) = qaBank ((qaFinal (4800 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4864+j.val)/2) = qaBank ((qaFinal (4864 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4928+j.val)/2) = qaBank ((qaFinal (4928 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (4992+j.val)/2) = qaBank ((qaFinal (4992 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5056+j.val)/2) = qaBank ((qaFinal (5056 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (512+j.val)/2) = qaBank ((qaFinal (512 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5120+j.val)/2) = qaBank ((qaFinal (5120 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5184+j.val)/2) = qaBank ((qaFinal (5184 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5248+j.val)/2) = qaBank ((qaFinal (5248 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5312+j.val)/2) = qaBank ((qaFinal (5312 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5376+j.val)/2) = qaBank ((qaFinal (5376 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5440+j.val)/2) = qaBank ((qaFinal (5440 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5504+j.val)/2) = qaBank ((qaFinal (5504 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5568+j.val)/2) = qaBank ((qaFinal (5568 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5632+j.val)/2) = qaBank ((qaFinal (5632 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5696+j.val)/2) = qaBank ((qaFinal (5696 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (576+j.val)/2) = qaBank ((qaFinal (576 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5760+j.val)/2) = qaBank ((qaFinal (5760 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5824+j.val)/2) = qaBank ((qaFinal (5824 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5888+j.val)/2) = qaBank ((qaFinal (5888 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (5952+j.val)/2) = qaBank ((qaFinal (5952 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6016+j.val)/2) = qaBank ((qaFinal (6016 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6080+j.val)/2) = qaBank ((qaFinal (6080 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6144+j.val)/2) = qaBank ((qaFinal (6144 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6208+j.val)/2) = qaBank ((qaFinal (6208 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6272+j.val)/2) = qaBank ((qaFinal (6272 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6336+j.val)/2) = qaBank ((qaFinal (6336 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (64+j.val)/2) = qaBank ((qaFinal (64 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (640+j.val)/2) = qaBank ((qaFinal (640 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6400+j.val)/2) = qaBank ((qaFinal (6400 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6464+j.val)/2) = qaBank ((qaFinal (6464 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6528+j.val)/2) = qaBank ((qaFinal (6528 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6592+j.val)/2) = qaBank ((qaFinal (6592 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6656+j.val)/2) = qaBank ((qaFinal (6656 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6720+j.val)/2) = qaBank ((qaFinal (6720 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6784+j.val)/2) = qaBank ((qaFinal (6784 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6848+j.val)/2) = qaBank ((qaFinal (6848 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6912+j.val)/2) = qaBank ((qaFinal (6912 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (6976+j.val)/2) = qaBank ((qaFinal (6976 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (704+j.val)/2) = qaBank ((qaFinal (704 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7040+j.val)/2) = qaBank ((qaFinal (7040 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7104+j.val)/2) = qaBank ((qaFinal (7104 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7168+j.val)/2) = qaBank ((qaFinal (7168 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7232+j.val)/2) = qaBank ((qaFinal (7232 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7296+j.val)/2) = qaBank ((qaFinal (7296 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7360+j.val)/2) = qaBank ((qaFinal (7360 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7424+j.val)/2) = qaBank ((qaFinal (7424 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7488+j.val)/2) = qaBank ((qaFinal (7488 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7552+j.val)/2) = qaBank ((qaFinal (7552 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7616+j.val)/2) = qaBank ((qaFinal (7616 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (768+j.val)/2) = qaBank ((qaFinal (768 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7680+j.val)/2) = qaBank ((qaFinal (7680 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7744+j.val)/2) = qaBank ((qaFinal (7744 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7808+j.val)/2) = qaBank ((qaFinal (7808 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7872+j.val)/2) = qaBank ((qaFinal (7872 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (7936+j.val)/2) = qaBank ((qaFinal (7936 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8000+j.val)/2) = qaBank ((qaFinal (8000 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8064+j.val)/2) = qaBank ((qaFinal (8064 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8128+j.val)/2) = qaBank ((qaFinal (8128 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8192+j.val)/2) = qaBank ((qaFinal (8192 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8256+j.val)/2) = qaBank ((qaFinal (8256 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (832+j.val)/2) = qaBank ((qaFinal (832 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8320+j.val)/2) = qaBank ((qaFinal (8320 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8384+j.val)/2) = qaBank ((qaFinal (8384 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8448+j.val)/2) = qaBank ((qaFinal (8448 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8512+j.val)/2) = qaBank ((qaFinal (8512 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8576+j.val)/2) = qaBank ((qaFinal (8576 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8640+j.val)/2) = qaBank ((qaFinal (8640 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8704+j.val)/2) = qaBank ((qaFinal (8704 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8768+j.val)/2) = qaBank ((qaFinal (8768 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8832+j.val)/2) = qaBank ((qaFinal (8832 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8896+j.val)/2) = qaBank ((qaFinal (8896 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (896+j.val)/2) = qaBank ((qaFinal (896 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (8960+j.val)/2) = qaBank ((qaFinal (8960 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9024+j.val)/2) = qaBank ((qaFinal (9024 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9088+j.val)/2) = qaBank ((qaFinal (9088 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9152+j.val)/2) = qaBank ((qaFinal (9152 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9216+j.val)/2) = qaBank ((qaFinal (9216 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9280+j.val)/2) = qaBank ((qaFinal (9280 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9344+j.val)/2) = qaBank ((qaFinal (9344 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9408+j.val)/2) = qaBank ((qaFinal (9408 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9472+j.val)/2) = qaBank ((qaFinal (9472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9536+j.val)/2) = qaBank ((qaFinal (9536 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (960+j.val)/2) = qaBank ((qaFinal (960 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9600+j.val)/2) = qaBank ((qaFinal (9600 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9664+j.val)/2) = qaBank ((qaFinal (9664 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9728+j.val)/2) = qaBank ((qaFinal (9728 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9792+j.val)/2) = qaBank ((qaFinal (9792 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9856+j.val)/2) = qaBank ((qaFinal (9856 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9920+j.val)/2) = qaBank ((qaFinal (9920 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) ((qaFinal) (9984+j.val)/2) = qaBank ((qaFinal (9984 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (0+j.val) = qaBank (0 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10048+j.val) = qaBank (10048 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10112+j.val) = qaBank (10112 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10176+j.val) = qaBank (10176 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1024+j.val) = qaBank (1024 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10240+j.val) = qaBank (10240 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10304+j.val) = qaBank (10304 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10368+j.val) = qaBank (10368 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10432+j.val) = qaBank (10432 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10496+j.val) = qaBank (10496 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10560+j.val) = qaBank (10560 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10624+j.val) = qaBank (10624 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10688+j.val) = qaBank (10688 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10752+j.val) = qaBank (10752 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10816+j.val) = qaBank (10816 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1088+j.val) = qaBank (1088 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10880+j.val) = qaBank (10880 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (10944+j.val) = qaBank (10944 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11008+j.val) = qaBank (11008 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11072+j.val) = qaBank (11072 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11136+j.val) = qaBank (11136 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11200+j.val) = qaBank (11200 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11264+j.val) = qaBank (11264 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11328+j.val) = qaBank (11328 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11392+j.val) = qaBank (11392 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11456+j.val) = qaBank (11456 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1152+j.val) = qaBank (1152 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11520+j.val) = qaBank (11520 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11584+j.val) = qaBank (11584 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11648+j.val) = qaBank (11648 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11712+j.val) = qaBank (11712 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11776+j.val) = qaBank (11776 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11840+j.val) = qaBank (11840 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11904+j.val) = qaBank (11904 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (11968+j.val) = qaBank (11968 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12032+j.val) = qaBank (12032 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12096+j.val) = qaBank (12096 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1216+j.val) = qaBank (1216 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12160+j.val) = qaBank (12160 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12224+j.val) = qaBank (12224 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12288+j.val) = qaBank (12288 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12352+j.val) = qaBank (12352 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12416+j.val) = qaBank (12416 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12480+j.val) = qaBank (12480 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12544+j.val) = qaBank (12544 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12608+j.val) = qaBank (12608 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12672+j.val) = qaBank (12672 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12736+j.val) = qaBank (12736 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (128+j.val) = qaBank (128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1280+j.val) = qaBank (1280 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12800+j.val) = qaBank (12800 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12864+j.val) = qaBank (12864 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12928+j.val) = qaBank (12928 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (12992+j.val) = qaBank (12992 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13056+j.val) = qaBank (13056 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13120+j.val) = qaBank (13120 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13184+j.val) = qaBank (13184 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13248+j.val) = qaBank (13248 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13312+j.val) = qaBank (13312 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13376+j.val) = qaBank (13376 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1344+j.val) = qaBank (1344 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13440+j.val) = qaBank (13440 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13504+j.val) = qaBank (13504 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13568+j.val) = qaBank (13568 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13632+j.val) = qaBank (13632 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13696+j.val) = qaBank (13696 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13760+j.val) = qaBank (13760 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13824+j.val) = qaBank (13824 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13888+j.val) = qaBank (13888 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (13952+j.val) = qaBank (13952 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14016+j.val) = qaBank (14016 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1408+j.val) = qaBank (1408 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14080+j.val) = qaBank (14080 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14144+j.val) = qaBank (14144 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14208+j.val) = qaBank (14208 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14272+j.val) = qaBank (14272 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14336+j.val) = qaBank (14336 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14400+j.val) = qaBank (14400 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14464+j.val) = qaBank (14464 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14528+j.val) = qaBank (14528 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14592+j.val) = qaBank (14592 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14656+j.val) = qaBank (14656 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1472+j.val) = qaBank (1472 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14720+j.val) = qaBank (14720 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14784+j.val) = qaBank (14784 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14848+j.val) = qaBank (14848 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14912+j.val) = qaBank (14912 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (14976+j.val) = qaBank (14976 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15040+j.val) = qaBank (15040 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15104+j.val) = qaBank (15104 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15168+j.val) = qaBank (15168 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15232+j.val) = qaBank (15232 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15296+j.val) = qaBank (15296 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1536+j.val) = qaBank (1536 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15360+j.val) = qaBank (15360 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15424+j.val) = qaBank (15424 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15488+j.val) = qaBank (15488 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15552+j.val) = qaBank (15552 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15616+j.val) = qaBank (15616 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15680+j.val) = qaBank (15680 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15744+j.val) = qaBank (15744 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15808+j.val) = qaBank (15808 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15872+j.val) = qaBank (15872 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (15936+j.val) = qaBank (15936 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1600+j.val) = qaBank (1600 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16000+j.val) = qaBank (16000 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16064+j.val) = qaBank (16064 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16128+j.val) = qaBank (16128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16192+j.val) = qaBank (16192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16256+j.val) = qaBank (16256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16320+j.val) = qaBank (16320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16384+j.val) = qaBank (16384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16448+j.val) = qaBank (16448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16512+j.val) = qaBank (16512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16576+j.val) = qaBank (16576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1664+j.val) = qaBank (1664 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16640+j.val) = qaBank (16640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16704+j.val) = qaBank (16704 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16768+j.val) = qaBank (16768 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16832+j.val) = qaBank (16832 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16896+j.val) = qaBank (16896 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (16960+j.val) = qaBank (16960 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17024+j.val) = qaBank (17024 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17088+j.val) = qaBank (17088 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17152+j.val) = qaBank (17152 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17216+j.val) = qaBank (17216 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1728+j.val) = qaBank (1728 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17280+j.val) = qaBank (17280 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17344+j.val) = qaBank (17344 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17408+j.val) = qaBank (17408 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17472+j.val) = qaBank (17472 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17536+j.val) = qaBank (17536 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17600+j.val) = qaBank (17600 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17664+j.val) = qaBank (17664 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17728+j.val) = qaBank (17728 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17792+j.val) = qaBank (17792 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17856+j.val) = qaBank (17856 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1792+j.val) = qaBank (1792 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17920+j.val) = qaBank (17920 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (17984+j.val) = qaBank (17984 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (18048+j.val) = qaBank (18048 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1856+j.val) = qaBank (1856 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (192+j.val) = qaBank (192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1920+j.val) = qaBank (1920 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (1984+j.val) = qaBank (1984 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2048+j.val) = qaBank (2048 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2112+j.val) = qaBank (2112 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2176+j.val) = qaBank (2176 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2240+j.val) = qaBank (2240 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2304+j.val) = qaBank (2304 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2368+j.val) = qaBank (2368 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2432+j.val) = qaBank (2432 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2496+j.val) = qaBank (2496 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (256+j.val) = qaBank (256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2560+j.val) = qaBank (2560 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2624+j.val) = qaBank (2624 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2688+j.val) = qaBank (2688 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2752+j.val) = qaBank (2752 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2816+j.val) = qaBank (2816 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2880+j.val) = qaBank (2880 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (2944+j.val) = qaBank (2944 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3008+j.val) = qaBank (3008 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3072+j.val) = qaBank (3072 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3136+j.val) = qaBank (3136 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (320+j.val) = qaBank (320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3200+j.val) = qaBank (3200 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3264+j.val) = qaBank (3264 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3328+j.val) = qaBank (3328 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3392+j.val) = qaBank (3392 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3456+j.val) = qaBank (3456 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3520+j.val) = qaBank (3520 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3584+j.val) = qaBank (3584 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3648+j.val) = qaBank (3648 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3712+j.val) = qaBank (3712 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3776+j.val) = qaBank (3776 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (384+j.val) = qaBank (384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3840+j.val) = qaBank (3840 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3904+j.val) = qaBank (3904 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (3968+j.val) = qaBank (3968 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4032+j.val) = qaBank (4032 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4096+j.val) = qaBank (4096 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4160+j.val) = qaBank (4160 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4224+j.val) = qaBank (4224 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4288+j.val) = qaBank (4288 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4352+j.val) = qaBank (4352 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4416+j.val) = qaBank (4416 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (448+j.val) = qaBank (448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4480+j.val) = qaBank (4480 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4544+j.val) = qaBank (4544 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4608+j.val) = qaBank (4608 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4672+j.val) = qaBank (4672 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4736+j.val) = qaBank (4736 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4800+j.val) = qaBank (4800 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4864+j.val) = qaBank (4864 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4928+j.val) = qaBank (4928 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (4992+j.val) = qaBank (4992 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5056+j.val) = qaBank (5056 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (512+j.val) = qaBank (512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5120+j.val) = qaBank (5120 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5184+j.val) = qaBank (5184 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5248+j.val) = qaBank (5248 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5312+j.val) = qaBank (5312 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5376+j.val) = qaBank (5376 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5440+j.val) = qaBank (5440 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5504+j.val) = qaBank (5504 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5568+j.val) = qaBank (5568 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5632+j.val) = qaBank (5632 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5696+j.val) = qaBank (5696 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (576+j.val) = qaBank (576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5760+j.val) = qaBank (5760 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5824+j.val) = qaBank (5824 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5888+j.val) = qaBank (5888 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (5952+j.val) = qaBank (5952 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6016+j.val) = qaBank (6016 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6080+j.val) = qaBank (6080 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6144+j.val) = qaBank (6144 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6208+j.val) = qaBank (6208 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6272+j.val) = qaBank (6272 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6336+j.val) = qaBank (6336 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (64+j.val) = qaBank (64 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (640+j.val) = qaBank (640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6400+j.val) = qaBank (6400 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6464+j.val) = qaBank (6464 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6528+j.val) = qaBank (6528 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6592+j.val) = qaBank (6592 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6656+j.val) = qaBank (6656 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6720+j.val) = qaBank (6720 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6784+j.val) = qaBank (6784 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6848+j.val) = qaBank (6848 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6912+j.val) = qaBank (6912 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (6976+j.val) = qaBank (6976 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (704+j.val) = qaBank (704 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7040+j.val) = qaBank (7040 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7104+j.val) = qaBank (7104 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7168+j.val) = qaBank (7168 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7232+j.val) = qaBank (7232 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7296+j.val) = qaBank (7296 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7360+j.val) = qaBank (7360 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7424+j.val) = qaBank (7424 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7488+j.val) = qaBank (7488 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7552+j.val) = qaBank (7552 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7616+j.val) = qaBank (7616 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (768+j.val) = qaBank (768 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7680+j.val) = qaBank (7680 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7744+j.val) = qaBank (7744 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7808+j.val) = qaBank (7808 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7872+j.val) = qaBank (7872 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (7936+j.val) = qaBank (7936 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8000+j.val) = qaBank (8000 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8064+j.val) = qaBank (8064 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8128+j.val) = qaBank (8128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8192+j.val) = qaBank (8192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8256+j.val) = qaBank (8256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (832+j.val) = qaBank (832 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8320+j.val) = qaBank (8320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8384+j.val) = qaBank (8384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8448+j.val) = qaBank (8448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8512+j.val) = qaBank (8512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8576+j.val) = qaBank (8576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8640+j.val) = qaBank (8640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8704+j.val) = qaBank (8704 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8768+j.val) = qaBank (8768 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8832+j.val) = qaBank (8832 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8896+j.val) = qaBank (8896 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (896+j.val) = qaBank (896 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (8960+j.val) = qaBank (8960 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9024+j.val) = qaBank (9024 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9088+j.val) = qaBank (9088 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9152+j.val) = qaBank (9152 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9216+j.val) = qaBank (9216 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9280+j.val) = qaBank (9280 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9344+j.val) = qaBank (9344 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9408+j.val) = qaBank (9408 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9472+j.val) = qaBank (9472 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9536+j.val) = qaBank (9536 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (960+j.val) = qaBank (960 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9600+j.val) = qaBank (9600 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9664+j.val) = qaBank (9664 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9728+j.val) = qaBank (9728 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9792+j.val) = qaBank (9792 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9856+j.val) = qaBank (9856 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9920+j.val) = qaBank (9920 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaBank) (9984+j.val) = qaBank (9984 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (0+j.val)/2) = qaCat ((qaFinal (0 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10048+j.val)/2) = qaCat ((qaFinal (10048 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10112+j.val)/2) = qaCat ((qaFinal (10112 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10176+j.val)/2) = qaCat ((qaFinal (10176 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1024+j.val)/2) = qaCat ((qaFinal (1024 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10240+j.val)/2) = qaCat ((qaFinal (10240 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10304+j.val)/2) = qaCat ((qaFinal (10304 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10368+j.val)/2) = qaCat ((qaFinal (10368 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10432+j.val)/2) = qaCat ((qaFinal (10432 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10496+j.val)/2) = qaCat ((qaFinal (10496 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10560+j.val)/2) = qaCat ((qaFinal (10560 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10624+j.val)/2) = qaCat ((qaFinal (10624 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10688+j.val)/2) = qaCat ((qaFinal (10688 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10752+j.val)/2) = qaCat ((qaFinal (10752 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10816+j.val)/2) = qaCat ((qaFinal (10816 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1088+j.val)/2) = qaCat ((qaFinal (1088 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10880+j.val)/2) = qaCat ((qaFinal (10880 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (10944+j.val)/2) = qaCat ((qaFinal (10944 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11008+j.val)/2) = qaCat ((qaFinal (11008 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11072+j.val)/2) = qaCat ((qaFinal (11072 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11136+j.val)/2) = qaCat ((qaFinal (11136 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11200+j.val)/2) = qaCat ((qaFinal (11200 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11264+j.val)/2) = qaCat ((qaFinal (11264 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11328+j.val)/2) = qaCat ((qaFinal (11328 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11392+j.val)/2) = qaCat ((qaFinal (11392 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11456+j.val)/2) = qaCat ((qaFinal (11456 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1152+j.val)/2) = qaCat ((qaFinal (1152 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11520+j.val)/2) = qaCat ((qaFinal (11520 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11584+j.val)/2) = qaCat ((qaFinal (11584 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11648+j.val)/2) = qaCat ((qaFinal (11648 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11712+j.val)/2) = qaCat ((qaFinal (11712 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11776+j.val)/2) = qaCat ((qaFinal (11776 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11840+j.val)/2) = qaCat ((qaFinal (11840 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11904+j.val)/2) = qaCat ((qaFinal (11904 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (11968+j.val)/2) = qaCat ((qaFinal (11968 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12032+j.val)/2) = qaCat ((qaFinal (12032 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12096+j.val)/2) = qaCat ((qaFinal (12096 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1216+j.val)/2) = qaCat ((qaFinal (1216 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12160+j.val)/2) = qaCat ((qaFinal (12160 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12224+j.val)/2) = qaCat ((qaFinal (12224 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12288+j.val)/2) = qaCat ((qaFinal (12288 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12352+j.val)/2) = qaCat ((qaFinal (12352 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12416+j.val)/2) = qaCat ((qaFinal (12416 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12480+j.val)/2) = qaCat ((qaFinal (12480 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12544+j.val)/2) = qaCat ((qaFinal (12544 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12608+j.val)/2) = qaCat ((qaFinal (12608 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12672+j.val)/2) = qaCat ((qaFinal (12672 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12736+j.val)/2) = qaCat ((qaFinal (12736 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (128+j.val)/2) = qaCat ((qaFinal (128 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1280+j.val)/2) = qaCat ((qaFinal (1280 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12800+j.val)/2) = qaCat ((qaFinal (12800 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12864+j.val)/2) = qaCat ((qaFinal (12864 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12928+j.val)/2) = qaCat ((qaFinal (12928 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (12992+j.val)/2) = qaCat ((qaFinal (12992 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13056+j.val)/2) = qaCat ((qaFinal (13056 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13120+j.val)/2) = qaCat ((qaFinal (13120 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13184+j.val)/2) = qaCat ((qaFinal (13184 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13248+j.val)/2) = qaCat ((qaFinal (13248 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13312+j.val)/2) = qaCat ((qaFinal (13312 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13376+j.val)/2) = qaCat ((qaFinal (13376 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1344+j.val)/2) = qaCat ((qaFinal (1344 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13440+j.val)/2) = qaCat ((qaFinal (13440 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13504+j.val)/2) = qaCat ((qaFinal (13504 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13568+j.val)/2) = qaCat ((qaFinal (13568 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13632+j.val)/2) = qaCat ((qaFinal (13632 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13696+j.val)/2) = qaCat ((qaFinal (13696 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13760+j.val)/2) = qaCat ((qaFinal (13760 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13824+j.val)/2) = qaCat ((qaFinal (13824 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13888+j.val)/2) = qaCat ((qaFinal (13888 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (13952+j.val)/2) = qaCat ((qaFinal (13952 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14016+j.val)/2) = qaCat ((qaFinal (14016 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1408+j.val)/2) = qaCat ((qaFinal (1408 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14080+j.val)/2) = qaCat ((qaFinal (14080 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14144+j.val)/2) = qaCat ((qaFinal (14144 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14208+j.val)/2) = qaCat ((qaFinal (14208 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14272+j.val)/2) = qaCat ((qaFinal (14272 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14336+j.val)/2) = qaCat ((qaFinal (14336 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14400+j.val)/2) = qaCat ((qaFinal (14400 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14464+j.val)/2) = qaCat ((qaFinal (14464 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14528+j.val)/2) = qaCat ((qaFinal (14528 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14592+j.val)/2) = qaCat ((qaFinal (14592 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14656+j.val)/2) = qaCat ((qaFinal (14656 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1472+j.val)/2) = qaCat ((qaFinal (1472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14720+j.val)/2) = qaCat ((qaFinal (14720 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14784+j.val)/2) = qaCat ((qaFinal (14784 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14848+j.val)/2) = qaCat ((qaFinal (14848 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14912+j.val)/2) = qaCat ((qaFinal (14912 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (14976+j.val)/2) = qaCat ((qaFinal (14976 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15040+j.val)/2) = qaCat ((qaFinal (15040 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15104+j.val)/2) = qaCat ((qaFinal (15104 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15168+j.val)/2) = qaCat ((qaFinal (15168 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15232+j.val)/2) = qaCat ((qaFinal (15232 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15296+j.val)/2) = qaCat ((qaFinal (15296 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1536+j.val)/2) = qaCat ((qaFinal (1536 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15360+j.val)/2) = qaCat ((qaFinal (15360 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15424+j.val)/2) = qaCat ((qaFinal (15424 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15488+j.val)/2) = qaCat ((qaFinal (15488 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15552+j.val)/2) = qaCat ((qaFinal (15552 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15616+j.val)/2) = qaCat ((qaFinal (15616 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15680+j.val)/2) = qaCat ((qaFinal (15680 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15744+j.val)/2) = qaCat ((qaFinal (15744 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15808+j.val)/2) = qaCat ((qaFinal (15808 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15872+j.val)/2) = qaCat ((qaFinal (15872 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (15936+j.val)/2) = qaCat ((qaFinal (15936 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1600+j.val)/2) = qaCat ((qaFinal (1600 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16000+j.val)/2) = qaCat ((qaFinal (16000 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16064+j.val)/2) = qaCat ((qaFinal (16064 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16128+j.val)/2) = qaCat ((qaFinal (16128 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16192+j.val)/2) = qaCat ((qaFinal (16192 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16256+j.val)/2) = qaCat ((qaFinal (16256 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16320+j.val)/2) = qaCat ((qaFinal (16320 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16384+j.val)/2) = qaCat ((qaFinal (16384 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16448+j.val)/2) = qaCat ((qaFinal (16448 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16512+j.val)/2) = qaCat ((qaFinal (16512 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16576+j.val)/2) = qaCat ((qaFinal (16576 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1664+j.val)/2) = qaCat ((qaFinal (1664 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16640+j.val)/2) = qaCat ((qaFinal (16640 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16704+j.val)/2) = qaCat ((qaFinal (16704 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16768+j.val)/2) = qaCat ((qaFinal (16768 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16832+j.val)/2) = qaCat ((qaFinal (16832 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16896+j.val)/2) = qaCat ((qaFinal (16896 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (16960+j.val)/2) = qaCat ((qaFinal (16960 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17024+j.val)/2) = qaCat ((qaFinal (17024 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17088+j.val)/2) = qaCat ((qaFinal (17088 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17152+j.val)/2) = qaCat ((qaFinal (17152 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17216+j.val)/2) = qaCat ((qaFinal (17216 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1728+j.val)/2) = qaCat ((qaFinal (1728 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17280+j.val)/2) = qaCat ((qaFinal (17280 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17344+j.val)/2) = qaCat ((qaFinal (17344 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17408+j.val)/2) = qaCat ((qaFinal (17408 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17472+j.val)/2) = qaCat ((qaFinal (17472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17536+j.val)/2) = qaCat ((qaFinal (17536 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17600+j.val)/2) = qaCat ((qaFinal (17600 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17664+j.val)/2) = qaCat ((qaFinal (17664 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17728+j.val)/2) = qaCat ((qaFinal (17728 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17792+j.val)/2) = qaCat ((qaFinal (17792 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17856+j.val)/2) = qaCat ((qaFinal (17856 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1792+j.val)/2) = qaCat ((qaFinal (1792 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17920+j.val)/2) = qaCat ((qaFinal (17920 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (17984+j.val)/2) = qaCat ((qaFinal (17984 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (18048+j.val)/2) = qaCat ((qaFinal (18048 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1856+j.val)/2) = qaCat ((qaFinal (1856 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (192+j.val)/2) = qaCat ((qaFinal (192 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1920+j.val)/2) = qaCat ((qaFinal (1920 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (1984+j.val)/2) = qaCat ((qaFinal (1984 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2048+j.val)/2) = qaCat ((qaFinal (2048 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2112+j.val)/2) = qaCat ((qaFinal (2112 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2176+j.val)/2) = qaCat ((qaFinal (2176 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2240+j.val)/2) = qaCat ((qaFinal (2240 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2304+j.val)/2) = qaCat ((qaFinal (2304 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2368+j.val)/2) = qaCat ((qaFinal (2368 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2432+j.val)/2) = qaCat ((qaFinal (2432 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2496+j.val)/2) = qaCat ((qaFinal (2496 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (256+j.val)/2) = qaCat ((qaFinal (256 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2560+j.val)/2) = qaCat ((qaFinal (2560 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2624+j.val)/2) = qaCat ((qaFinal (2624 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2688+j.val)/2) = qaCat ((qaFinal (2688 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2752+j.val)/2) = qaCat ((qaFinal (2752 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2816+j.val)/2) = qaCat ((qaFinal (2816 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2880+j.val)/2) = qaCat ((qaFinal (2880 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (2944+j.val)/2) = qaCat ((qaFinal (2944 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3008+j.val)/2) = qaCat ((qaFinal (3008 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3072+j.val)/2) = qaCat ((qaFinal (3072 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3136+j.val)/2) = qaCat ((qaFinal (3136 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (320+j.val)/2) = qaCat ((qaFinal (320 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3200+j.val)/2) = qaCat ((qaFinal (3200 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3264+j.val)/2) = qaCat ((qaFinal (3264 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3328+j.val)/2) = qaCat ((qaFinal (3328 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3392+j.val)/2) = qaCat ((qaFinal (3392 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3456+j.val)/2) = qaCat ((qaFinal (3456 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3520+j.val)/2) = qaCat ((qaFinal (3520 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3584+j.val)/2) = qaCat ((qaFinal (3584 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3648+j.val)/2) = qaCat ((qaFinal (3648 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3712+j.val)/2) = qaCat ((qaFinal (3712 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3776+j.val)/2) = qaCat ((qaFinal (3776 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (384+j.val)/2) = qaCat ((qaFinal (384 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3840+j.val)/2) = qaCat ((qaFinal (3840 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3904+j.val)/2) = qaCat ((qaFinal (3904 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (3968+j.val)/2) = qaCat ((qaFinal (3968 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4032+j.val)/2) = qaCat ((qaFinal (4032 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4096+j.val)/2) = qaCat ((qaFinal (4096 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4160+j.val)/2) = qaCat ((qaFinal (4160 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4224+j.val)/2) = qaCat ((qaFinal (4224 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4288+j.val)/2) = qaCat ((qaFinal (4288 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4352+j.val)/2) = qaCat ((qaFinal (4352 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4416+j.val)/2) = qaCat ((qaFinal (4416 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (448+j.val)/2) = qaCat ((qaFinal (448 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4480+j.val)/2) = qaCat ((qaFinal (4480 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4544+j.val)/2) = qaCat ((qaFinal (4544 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4608+j.val)/2) = qaCat ((qaFinal (4608 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4672+j.val)/2) = qaCat ((qaFinal (4672 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4736+j.val)/2) = qaCat ((qaFinal (4736 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4800+j.val)/2) = qaCat ((qaFinal (4800 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4864+j.val)/2) = qaCat ((qaFinal (4864 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4928+j.val)/2) = qaCat ((qaFinal (4928 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (4992+j.val)/2) = qaCat ((qaFinal (4992 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5056+j.val)/2) = qaCat ((qaFinal (5056 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (512+j.val)/2) = qaCat ((qaFinal (512 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5120+j.val)/2) = qaCat ((qaFinal (5120 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5184+j.val)/2) = qaCat ((qaFinal (5184 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5248+j.val)/2) = qaCat ((qaFinal (5248 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5312+j.val)/2) = qaCat ((qaFinal (5312 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5376+j.val)/2) = qaCat ((qaFinal (5376 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5440+j.val)/2) = qaCat ((qaFinal (5440 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5504+j.val)/2) = qaCat ((qaFinal (5504 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5568+j.val)/2) = qaCat ((qaFinal (5568 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5632+j.val)/2) = qaCat ((qaFinal (5632 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5696+j.val)/2) = qaCat ((qaFinal (5696 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (576+j.val)/2) = qaCat ((qaFinal (576 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5760+j.val)/2) = qaCat ((qaFinal (5760 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5824+j.val)/2) = qaCat ((qaFinal (5824 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5888+j.val)/2) = qaCat ((qaFinal (5888 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (5952+j.val)/2) = qaCat ((qaFinal (5952 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6016+j.val)/2) = qaCat ((qaFinal (6016 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6080+j.val)/2) = qaCat ((qaFinal (6080 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6144+j.val)/2) = qaCat ((qaFinal (6144 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6208+j.val)/2) = qaCat ((qaFinal (6208 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6272+j.val)/2) = qaCat ((qaFinal (6272 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6336+j.val)/2) = qaCat ((qaFinal (6336 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (64+j.val)/2) = qaCat ((qaFinal (64 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (640+j.val)/2) = qaCat ((qaFinal (640 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6400+j.val)/2) = qaCat ((qaFinal (6400 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6464+j.val)/2) = qaCat ((qaFinal (6464 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6528+j.val)/2) = qaCat ((qaFinal (6528 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6592+j.val)/2) = qaCat ((qaFinal (6592 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6656+j.val)/2) = qaCat ((qaFinal (6656 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6720+j.val)/2) = qaCat ((qaFinal (6720 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6784+j.val)/2) = qaCat ((qaFinal (6784 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6848+j.val)/2) = qaCat ((qaFinal (6848 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6912+j.val)/2) = qaCat ((qaFinal (6912 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (6976+j.val)/2) = qaCat ((qaFinal (6976 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (704+j.val)/2) = qaCat ((qaFinal (704 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7040+j.val)/2) = qaCat ((qaFinal (7040 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7104+j.val)/2) = qaCat ((qaFinal (7104 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7168+j.val)/2) = qaCat ((qaFinal (7168 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7232+j.val)/2) = qaCat ((qaFinal (7232 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7296+j.val)/2) = qaCat ((qaFinal (7296 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7360+j.val)/2) = qaCat ((qaFinal (7360 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7424+j.val)/2) = qaCat ((qaFinal (7424 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7488+j.val)/2) = qaCat ((qaFinal (7488 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7552+j.val)/2) = qaCat ((qaFinal (7552 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7616+j.val)/2) = qaCat ((qaFinal (7616 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (768+j.val)/2) = qaCat ((qaFinal (768 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7680+j.val)/2) = qaCat ((qaFinal (7680 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7744+j.val)/2) = qaCat ((qaFinal (7744 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7808+j.val)/2) = qaCat ((qaFinal (7808 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7872+j.val)/2) = qaCat ((qaFinal (7872 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (7936+j.val)/2) = qaCat ((qaFinal (7936 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8000+j.val)/2) = qaCat ((qaFinal (8000 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8064+j.val)/2) = qaCat ((qaFinal (8064 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8128+j.val)/2) = qaCat ((qaFinal (8128 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8192+j.val)/2) = qaCat ((qaFinal (8192 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8256+j.val)/2) = qaCat ((qaFinal (8256 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (832+j.val)/2) = qaCat ((qaFinal (832 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8320+j.val)/2) = qaCat ((qaFinal (8320 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8384+j.val)/2) = qaCat ((qaFinal (8384 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8448+j.val)/2) = qaCat ((qaFinal (8448 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8512+j.val)/2) = qaCat ((qaFinal (8512 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8576+j.val)/2) = qaCat ((qaFinal (8576 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8640+j.val)/2) = qaCat ((qaFinal (8640 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8704+j.val)/2) = qaCat ((qaFinal (8704 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8768+j.val)/2) = qaCat ((qaFinal (8768 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8832+j.val)/2) = qaCat ((qaFinal (8832 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8896+j.val)/2) = qaCat ((qaFinal (8896 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (896+j.val)/2) = qaCat ((qaFinal (896 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (8960+j.val)/2) = qaCat ((qaFinal (8960 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9024+j.val)/2) = qaCat ((qaFinal (9024 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9088+j.val)/2) = qaCat ((qaFinal (9088 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9152+j.val)/2) = qaCat ((qaFinal (9152 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9216+j.val)/2) = qaCat ((qaFinal (9216 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9280+j.val)/2) = qaCat ((qaFinal (9280 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9344+j.val)/2) = qaCat ((qaFinal (9344 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9408+j.val)/2) = qaCat ((qaFinal (9408 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9472+j.val)/2) = qaCat ((qaFinal (9472 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9536+j.val)/2) = qaCat ((qaFinal (9536 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (960+j.val)/2) = qaCat ((qaFinal (960 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9600+j.val)/2) = qaCat ((qaFinal (9600 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9664+j.val)/2) = qaCat ((qaFinal (9664 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9728+j.val)/2) = qaCat ((qaFinal (9728 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9792+j.val)/2) = qaCat ((qaFinal (9792 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9856+j.val)/2) = qaCat ((qaFinal (9856 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9920+j.val)/2) = qaCat ((qaFinal (9920 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) ((qaFinal) (9984+j.val)/2) = qaCat ((qaFinal (9984 + j.val)) / 2) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (0+j.val) = qaCat (0 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1024+j.val) = qaCat (1024 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1088+j.val) = qaCat (1088 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1152+j.val) = qaCat (1152 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1216+j.val) = qaCat (1216 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (128+j.val) = qaCat (128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1280+j.val) = qaCat (1280 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1344+j.val) = qaCat (1344 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1408+j.val) = qaCat (1408 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1472+j.val) = qaCat (1472 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1536+j.val) = qaCat (1536 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1600+j.val) = qaCat (1600 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1664+j.val) = qaCat (1664 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1728+j.val) = qaCat (1728 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1792+j.val) = qaCat (1792 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1856+j.val) = qaCat (1856 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (192+j.val) = qaCat (192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1920+j.val) = qaCat (1920 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (1984+j.val) = qaCat (1984 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2048+j.val) = qaCat (2048 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2112+j.val) = qaCat (2112 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2176+j.val) = qaCat (2176 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2240+j.val) = qaCat (2240 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2304+j.val) = qaCat (2304 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2368+j.val) = qaCat (2368 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2432+j.val) = qaCat (2432 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2496+j.val) = qaCat (2496 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (256+j.val) = qaCat (256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2560+j.val) = qaCat (2560 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2624+j.val) = qaCat (2624 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2688+j.val) = qaCat (2688 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2752+j.val) = qaCat (2752 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2816+j.val) = qaCat (2816 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2880+j.val) = qaCat (2880 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (2944+j.val) = qaCat (2944 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3008+j.val) = qaCat (3008 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3072+j.val) = qaCat (3072 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3136+j.val) = qaCat (3136 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (320+j.val) = qaCat (320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3200+j.val) = qaCat (3200 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3264+j.val) = qaCat (3264 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3328+j.val) = qaCat (3328 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3392+j.val) = qaCat (3392 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3456+j.val) = qaCat (3456 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3520+j.val) = qaCat (3520 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3584+j.val) = qaCat (3584 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3648+j.val) = qaCat (3648 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3712+j.val) = qaCat (3712 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3776+j.val) = qaCat (3776 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (384+j.val) = qaCat (384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3840+j.val) = qaCat (3840 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3904+j.val) = qaCat (3904 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (3968+j.val) = qaCat (3968 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4032+j.val) = qaCat (4032 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4096+j.val) = qaCat (4096 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4160+j.val) = qaCat (4160 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4224+j.val) = qaCat (4224 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4288+j.val) = qaCat (4288 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4352+j.val) = qaCat (4352 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4416+j.val) = qaCat (4416 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (448+j.val) = qaCat (448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4480+j.val) = qaCat (4480 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4544+j.val) = qaCat (4544 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4608+j.val) = qaCat (4608 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4672+j.val) = qaCat (4672 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4736+j.val) = qaCat (4736 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4800+j.val) = qaCat (4800 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4864+j.val) = qaCat (4864 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4928+j.val) = qaCat (4928 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (4992+j.val) = qaCat (4992 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5056+j.val) = qaCat (5056 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (512+j.val) = qaCat (512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5120+j.val) = qaCat (5120 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5184+j.val) = qaCat (5184 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5248+j.val) = qaCat (5248 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5312+j.val) = qaCat (5312 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5376+j.val) = qaCat (5376 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5440+j.val) = qaCat (5440 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5504+j.val) = qaCat (5504 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5568+j.val) = qaCat (5568 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5632+j.val) = qaCat (5632 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5696+j.val) = qaCat (5696 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (576+j.val) = qaCat (576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5760+j.val) = qaCat (5760 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5824+j.val) = qaCat (5824 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5888+j.val) = qaCat (5888 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (5952+j.val) = qaCat (5952 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6016+j.val) = qaCat (6016 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6080+j.val) = qaCat (6080 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6144+j.val) = qaCat (6144 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6208+j.val) = qaCat (6208 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6272+j.val) = qaCat (6272 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6336+j.val) = qaCat (6336 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (64+j.val) = qaCat (64 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (640+j.val) = qaCat (640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6400+j.val) = qaCat (6400 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6464+j.val) = qaCat (6464 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6528+j.val) = qaCat (6528 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6592+j.val) = qaCat (6592 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6656+j.val) = qaCat (6656 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6720+j.val) = qaCat (6720 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6784+j.val) = qaCat (6784 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6848+j.val) = qaCat (6848 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6912+j.val) = qaCat (6912 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (6976+j.val) = qaCat (6976 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (704+j.val) = qaCat (704 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7040+j.val) = qaCat (7040 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7104+j.val) = qaCat (7104 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7168+j.val) = qaCat (7168 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7232+j.val) = qaCat (7232 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7296+j.val) = qaCat (7296 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7360+j.val) = qaCat (7360 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7424+j.val) = qaCat (7424 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7488+j.val) = qaCat (7488 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7552+j.val) = qaCat (7552 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7616+j.val) = qaCat (7616 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (768+j.val) = qaCat (768 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7680+j.val) = qaCat (7680 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7744+j.val) = qaCat (7744 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7808+j.val) = qaCat (7808 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7872+j.val) = qaCat (7872 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (7936+j.val) = qaCat (7936 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8000+j.val) = qaCat (8000 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8064+j.val) = qaCat (8064 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8128+j.val) = qaCat (8128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8192+j.val) = qaCat (8192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8256+j.val) = qaCat (8256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (832+j.val) = qaCat (832 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8320+j.val) = qaCat (8320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8384+j.val) = qaCat (8384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8448+j.val) = qaCat (8448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8512+j.val) = qaCat (8512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (8576+j.val) = qaCat (8576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (896+j.val) = qaCat (896 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaCat) (960+j.val) = qaCat (960 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (0+j.val) = qaIndex (0 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1024+j.val) = qaIndex (1024 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1088+j.val) = qaIndex (1088 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1152+j.val) = qaIndex (1152 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1216+j.val) = qaIndex (1216 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (128+j.val) = qaIndex (128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1280+j.val) = qaIndex (1280 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1344+j.val) = qaIndex (1344 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1408+j.val) = qaIndex (1408 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1472+j.val) = qaIndex (1472 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1536+j.val) = qaIndex (1536 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1600+j.val) = qaIndex (1600 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1664+j.val) = qaIndex (1664 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1728+j.val) = qaIndex (1728 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1792+j.val) = qaIndex (1792 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1856+j.val) = qaIndex (1856 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (192+j.val) = qaIndex (192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1920+j.val) = qaIndex (1920 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (1984+j.val) = qaIndex (1984 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2048+j.val) = qaIndex (2048 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2112+j.val) = qaIndex (2112 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2176+j.val) = qaIndex (2176 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2240+j.val) = qaIndex (2240 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2304+j.val) = qaIndex (2304 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2368+j.val) = qaIndex (2368 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2432+j.val) = qaIndex (2432 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2496+j.val) = qaIndex (2496 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (256+j.val) = qaIndex (256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2560+j.val) = qaIndex (2560 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2624+j.val) = qaIndex (2624 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2688+j.val) = qaIndex (2688 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2752+j.val) = qaIndex (2752 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2816+j.val) = qaIndex (2816 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2880+j.val) = qaIndex (2880 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (2944+j.val) = qaIndex (2944 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3008+j.val) = qaIndex (3008 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3072+j.val) = qaIndex (3072 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3136+j.val) = qaIndex (3136 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (320+j.val) = qaIndex (320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3200+j.val) = qaIndex (3200 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3264+j.val) = qaIndex (3264 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3328+j.val) = qaIndex (3328 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3392+j.val) = qaIndex (3392 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3456+j.val) = qaIndex (3456 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3520+j.val) = qaIndex (3520 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3584+j.val) = qaIndex (3584 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3648+j.val) = qaIndex (3648 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3712+j.val) = qaIndex (3712 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3776+j.val) = qaIndex (3776 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (384+j.val) = qaIndex (384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3840+j.val) = qaIndex (3840 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3904+j.val) = qaIndex (3904 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (3968+j.val) = qaIndex (3968 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4032+j.val) = qaIndex (4032 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4096+j.val) = qaIndex (4096 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4160+j.val) = qaIndex (4160 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4224+j.val) = qaIndex (4224 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4288+j.val) = qaIndex (4288 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4352+j.val) = qaIndex (4352 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4416+j.val) = qaIndex (4416 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (448+j.val) = qaIndex (448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4480+j.val) = qaIndex (4480 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4544+j.val) = qaIndex (4544 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4608+j.val) = qaIndex (4608 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4672+j.val) = qaIndex (4672 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4736+j.val) = qaIndex (4736 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4800+j.val) = qaIndex (4800 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4864+j.val) = qaIndex (4864 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4928+j.val) = qaIndex (4928 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (4992+j.val) = qaIndex (4992 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5056+j.val) = qaIndex (5056 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (512+j.val) = qaIndex (512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5120+j.val) = qaIndex (5120 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5184+j.val) = qaIndex (5184 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5248+j.val) = qaIndex (5248 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5312+j.val) = qaIndex (5312 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5376+j.val) = qaIndex (5376 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5440+j.val) = qaIndex (5440 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5504+j.val) = qaIndex (5504 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5568+j.val) = qaIndex (5568 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5632+j.val) = qaIndex (5632 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5696+j.val) = qaIndex (5696 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (576+j.val) = qaIndex (576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5760+j.val) = qaIndex (5760 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5824+j.val) = qaIndex (5824 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5888+j.val) = qaIndex (5888 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (5952+j.val) = qaIndex (5952 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6016+j.val) = qaIndex (6016 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6080+j.val) = qaIndex (6080 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6144+j.val) = qaIndex (6144 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6208+j.val) = qaIndex (6208 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6272+j.val) = qaIndex (6272 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6336+j.val) = qaIndex (6336 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (64+j.val) = qaIndex (64 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (640+j.val) = qaIndex (640 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6400+j.val) = qaIndex (6400 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6464+j.val) = qaIndex (6464 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6528+j.val) = qaIndex (6528 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6592+j.val) = qaIndex (6592 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6656+j.val) = qaIndex (6656 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6720+j.val) = qaIndex (6720 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6784+j.val) = qaIndex (6784 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6848+j.val) = qaIndex (6848 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6912+j.val) = qaIndex (6912 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (6976+j.val) = qaIndex (6976 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (704+j.val) = qaIndex (704 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7040+j.val) = qaIndex (7040 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7104+j.val) = qaIndex (7104 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7168+j.val) = qaIndex (7168 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7232+j.val) = qaIndex (7232 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7296+j.val) = qaIndex (7296 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7360+j.val) = qaIndex (7360 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7424+j.val) = qaIndex (7424 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7488+j.val) = qaIndex (7488 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7552+j.val) = qaIndex (7552 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7616+j.val) = qaIndex (7616 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (768+j.val) = qaIndex (768 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7680+j.val) = qaIndex (7680 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7744+j.val) = qaIndex (7744 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7808+j.val) = qaIndex (7808 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7872+j.val) = qaIndex (7872 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (7936+j.val) = qaIndex (7936 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8000+j.val) = qaIndex (8000 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8064+j.val) = qaIndex (8064 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8128+j.val) = qaIndex (8128 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8192+j.val) = qaIndex (8192 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8256+j.val) = qaIndex (8256 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (832+j.val) = qaIndex (832 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8320+j.val) = qaIndex (8320 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8384+j.val) = qaIndex (8384 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8448+j.val) = qaIndex (8448 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8512+j.val) = qaIndex (8512 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (8576+j.val) = qaIndex (8576 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (896+j.val) = qaIndex (896 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaIndex) (960+j.val) = qaIndex (960 + j.val) := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (0+j.val)%2 = (qaFinal (0 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (0+j.val)/2 = (qaFinal (0 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10048+j.val)%2 = (qaFinal (10048 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10048+j.val)/2 = (qaFinal (10048 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10112+j.val)%2 = (qaFinal (10112 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10112+j.val)/2 = (qaFinal (10112 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10176+j.val)%2 = (qaFinal (10176 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10176+j.val)/2 = (qaFinal (10176 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1024+j.val)%2 = (qaFinal (1024 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1024+j.val)/2 = (qaFinal (1024 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10240+j.val)%2 = (qaFinal (10240 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10240+j.val)/2 = (qaFinal (10240 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10304+j.val)%2 = (qaFinal (10304 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10304+j.val)/2 = (qaFinal (10304 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10368+j.val)%2 = (qaFinal (10368 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10368+j.val)/2 = (qaFinal (10368 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10432+j.val)%2 = (qaFinal (10432 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10432+j.val)/2 = (qaFinal (10432 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10496+j.val)%2 = (qaFinal (10496 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10496+j.val)/2 = (qaFinal (10496 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10560+j.val)%2 = (qaFinal (10560 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10560+j.val)/2 = (qaFinal (10560 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10624+j.val)%2 = (qaFinal (10624 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10624+j.val)/2 = (qaFinal (10624 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10688+j.val)%2 = (qaFinal (10688 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10688+j.val)/2 = (qaFinal (10688 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10752+j.val)%2 = (qaFinal (10752 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10752+j.val)/2 = (qaFinal (10752 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10816+j.val)%2 = (qaFinal (10816 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10816+j.val)/2 = (qaFinal (10816 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1088+j.val)%2 = (qaFinal (1088 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1088+j.val)/2 = (qaFinal (1088 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10880+j.val)%2 = (qaFinal (10880 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10880+j.val)/2 = (qaFinal (10880 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10944+j.val)%2 = (qaFinal (10944 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (10944+j.val)/2 = (qaFinal (10944 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11008+j.val)%2 = (qaFinal (11008 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11008+j.val)/2 = (qaFinal (11008 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11072+j.val)%2 = (qaFinal (11072 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11072+j.val)/2 = (qaFinal (11072 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11136+j.val)%2 = (qaFinal (11136 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11136+j.val)/2 = (qaFinal (11136 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11200+j.val)%2 = (qaFinal (11200 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11200+j.val)/2 = (qaFinal (11200 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11264+j.val)%2 = (qaFinal (11264 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11264+j.val)/2 = (qaFinal (11264 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11328+j.val)%2 = (qaFinal (11328 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11328+j.val)/2 = (qaFinal (11328 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11392+j.val)%2 = (qaFinal (11392 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11392+j.val)/2 = (qaFinal (11392 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11456+j.val)%2 = (qaFinal (11456 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11456+j.val)/2 = (qaFinal (11456 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1152+j.val)%2 = (qaFinal (1152 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1152+j.val)/2 = (qaFinal (1152 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11520+j.val)%2 = (qaFinal (11520 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11520+j.val)/2 = (qaFinal (11520 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11584+j.val)%2 = (qaFinal (11584 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11584+j.val)/2 = (qaFinal (11584 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11648+j.val)%2 = (qaFinal (11648 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11648+j.val)/2 = (qaFinal (11648 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11712+j.val)%2 = (qaFinal (11712 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11712+j.val)/2 = (qaFinal (11712 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11776+j.val)%2 = (qaFinal (11776 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11776+j.val)/2 = (qaFinal (11776 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11840+j.val)%2 = (qaFinal (11840 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11840+j.val)/2 = (qaFinal (11840 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11904+j.val)%2 = (qaFinal (11904 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11904+j.val)/2 = (qaFinal (11904 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11968+j.val)%2 = (qaFinal (11968 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (11968+j.val)/2 = (qaFinal (11968 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12032+j.val)%2 = (qaFinal (12032 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12032+j.val)/2 = (qaFinal (12032 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12096+j.val)%2 = (qaFinal (12096 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12096+j.val)/2 = (qaFinal (12096 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1216+j.val)%2 = (qaFinal (1216 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1216+j.val)/2 = (qaFinal (1216 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12160+j.val)%2 = (qaFinal (12160 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12160+j.val)/2 = (qaFinal (12160 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12224+j.val)%2 = (qaFinal (12224 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12224+j.val)/2 = (qaFinal (12224 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12288+j.val)%2 = (qaFinal (12288 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12288+j.val)/2 = (qaFinal (12288 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12352+j.val)%2 = (qaFinal (12352 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12352+j.val)/2 = (qaFinal (12352 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12416+j.val)%2 = (qaFinal (12416 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12416+j.val)/2 = (qaFinal (12416 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12480+j.val)%2 = (qaFinal (12480 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12480+j.val)/2 = (qaFinal (12480 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12544+j.val)%2 = (qaFinal (12544 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12544+j.val)/2 = (qaFinal (12544 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12608+j.val)%2 = (qaFinal (12608 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12608+j.val)/2 = (qaFinal (12608 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12672+j.val)%2 = (qaFinal (12672 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12672+j.val)/2 = (qaFinal (12672 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12736+j.val)%2 = (qaFinal (12736 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12736+j.val)/2 = (qaFinal (12736 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (128+j.val)%2 = (qaFinal (128 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (128+j.val)/2 = (qaFinal (128 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1280+j.val)%2 = (qaFinal (1280 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1280+j.val)/2 = (qaFinal (1280 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12800+j.val)%2 = (qaFinal (12800 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12800+j.val)/2 = (qaFinal (12800 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12864+j.val)%2 = (qaFinal (12864 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12864+j.val)/2 = (qaFinal (12864 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12928+j.val)%2 = (qaFinal (12928 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12928+j.val)/2 = (qaFinal (12928 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12992+j.val)%2 = (qaFinal (12992 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (12992+j.val)/2 = (qaFinal (12992 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13056+j.val)%2 = (qaFinal (13056 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13056+j.val)/2 = (qaFinal (13056 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13120+j.val)%2 = (qaFinal (13120 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13120+j.val)/2 = (qaFinal (13120 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13184+j.val)%2 = (qaFinal (13184 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13184+j.val)/2 = (qaFinal (13184 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13248+j.val)%2 = (qaFinal (13248 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13248+j.val)/2 = (qaFinal (13248 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13312+j.val)%2 = (qaFinal (13312 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13312+j.val)/2 = (qaFinal (13312 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13376+j.val)%2 = (qaFinal (13376 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13376+j.val)/2 = (qaFinal (13376 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1344+j.val)%2 = (qaFinal (1344 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1344+j.val)/2 = (qaFinal (1344 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13440+j.val)%2 = (qaFinal (13440 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13440+j.val)/2 = (qaFinal (13440 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13504+j.val)%2 = (qaFinal (13504 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13504+j.val)/2 = (qaFinal (13504 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13568+j.val)%2 = (qaFinal (13568 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13568+j.val)/2 = (qaFinal (13568 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13632+j.val)%2 = (qaFinal (13632 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13632+j.val)/2 = (qaFinal (13632 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13696+j.val)%2 = (qaFinal (13696 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13696+j.val)/2 = (qaFinal (13696 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13760+j.val)%2 = (qaFinal (13760 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13760+j.val)/2 = (qaFinal (13760 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13824+j.val)%2 = (qaFinal (13824 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13824+j.val)/2 = (qaFinal (13824 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13888+j.val)%2 = (qaFinal (13888 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13888+j.val)/2 = (qaFinal (13888 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13952+j.val)%2 = (qaFinal (13952 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (13952+j.val)/2 = (qaFinal (13952 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14016+j.val)%2 = (qaFinal (14016 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14016+j.val)/2 = (qaFinal (14016 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1408+j.val)%2 = (qaFinal (1408 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1408+j.val)/2 = (qaFinal (1408 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14080+j.val)%2 = (qaFinal (14080 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14080+j.val)/2 = (qaFinal (14080 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14144+j.val)%2 = (qaFinal (14144 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14144+j.val)/2 = (qaFinal (14144 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14208+j.val)%2 = (qaFinal (14208 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14208+j.val)/2 = (qaFinal (14208 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14272+j.val)%2 = (qaFinal (14272 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14272+j.val)/2 = (qaFinal (14272 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14336+j.val)%2 = (qaFinal (14336 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14336+j.val)/2 = (qaFinal (14336 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14400+j.val)%2 = (qaFinal (14400 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14400+j.val)/2 = (qaFinal (14400 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14464+j.val)%2 = (qaFinal (14464 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14464+j.val)/2 = (qaFinal (14464 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14528+j.val)%2 = (qaFinal (14528 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14528+j.val)/2 = (qaFinal (14528 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14592+j.val)%2 = (qaFinal (14592 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14592+j.val)/2 = (qaFinal (14592 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14656+j.val)%2 = (qaFinal (14656 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14656+j.val)/2 = (qaFinal (14656 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1472+j.val)%2 = (qaFinal (1472 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1472+j.val)/2 = (qaFinal (1472 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14720+j.val)%2 = (qaFinal (14720 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14720+j.val)/2 = (qaFinal (14720 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14784+j.val)%2 = (qaFinal (14784 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14784+j.val)/2 = (qaFinal (14784 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14848+j.val)%2 = (qaFinal (14848 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14848+j.val)/2 = (qaFinal (14848 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14912+j.val)%2 = (qaFinal (14912 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14912+j.val)/2 = (qaFinal (14912 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14976+j.val)%2 = (qaFinal (14976 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (14976+j.val)/2 = (qaFinal (14976 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15040+j.val)%2 = (qaFinal (15040 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15040+j.val)/2 = (qaFinal (15040 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15104+j.val)%2 = (qaFinal (15104 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15104+j.val)/2 = (qaFinal (15104 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15168+j.val)%2 = (qaFinal (15168 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15168+j.val)/2 = (qaFinal (15168 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15232+j.val)%2 = (qaFinal (15232 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15232+j.val)/2 = (qaFinal (15232 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15296+j.val)%2 = (qaFinal (15296 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15296+j.val)/2 = (qaFinal (15296 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1536+j.val)%2 = (qaFinal (1536 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1536+j.val)/2 = (qaFinal (1536 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15360+j.val)%2 = (qaFinal (15360 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15360+j.val)/2 = (qaFinal (15360 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15424+j.val)%2 = (qaFinal (15424 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15424+j.val)/2 = (qaFinal (15424 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15488+j.val)%2 = (qaFinal (15488 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15488+j.val)/2 = (qaFinal (15488 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15552+j.val)%2 = (qaFinal (15552 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15552+j.val)/2 = (qaFinal (15552 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15616+j.val)%2 = (qaFinal (15616 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15616+j.val)/2 = (qaFinal (15616 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15680+j.val)%2 = (qaFinal (15680 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15680+j.val)/2 = (qaFinal (15680 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15744+j.val)%2 = (qaFinal (15744 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15744+j.val)/2 = (qaFinal (15744 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15808+j.val)%2 = (qaFinal (15808 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15808+j.val)/2 = (qaFinal (15808 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15872+j.val)%2 = (qaFinal (15872 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15872+j.val)/2 = (qaFinal (15872 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15936+j.val)%2 = (qaFinal (15936 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (15936+j.val)/2 = (qaFinal (15936 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1600+j.val)%2 = (qaFinal (1600 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1600+j.val)/2 = (qaFinal (1600 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16000+j.val)%2 = (qaFinal (16000 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16000+j.val)/2 = (qaFinal (16000 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16064+j.val)%2 = (qaFinal (16064 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16064+j.val)/2 = (qaFinal (16064 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16128+j.val)%2 = (qaFinal (16128 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16128+j.val)/2 = (qaFinal (16128 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16192+j.val)%2 = (qaFinal (16192 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16192+j.val)/2 = (qaFinal (16192 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16256+j.val)%2 = (qaFinal (16256 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16256+j.val)/2 = (qaFinal (16256 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16320+j.val)%2 = (qaFinal (16320 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16320+j.val)/2 = (qaFinal (16320 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16384+j.val)%2 = (qaFinal (16384 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16384+j.val)/2 = (qaFinal (16384 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16448+j.val)%2 = (qaFinal (16448 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16448+j.val)/2 = (qaFinal (16448 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16512+j.val)%2 = (qaFinal (16512 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16512+j.val)/2 = (qaFinal (16512 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16576+j.val)%2 = (qaFinal (16576 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16576+j.val)/2 = (qaFinal (16576 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1664+j.val)%2 = (qaFinal (1664 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1664+j.val)/2 = (qaFinal (1664 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16640+j.val)%2 = (qaFinal (16640 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16640+j.val)/2 = (qaFinal (16640 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16704+j.val)%2 = (qaFinal (16704 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16704+j.val)/2 = (qaFinal (16704 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16768+j.val)%2 = (qaFinal (16768 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16768+j.val)/2 = (qaFinal (16768 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16832+j.val)%2 = (qaFinal (16832 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16832+j.val)/2 = (qaFinal (16832 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16896+j.val)%2 = (qaFinal (16896 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16896+j.val)/2 = (qaFinal (16896 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16960+j.val)%2 = (qaFinal (16960 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (16960+j.val)/2 = (qaFinal (16960 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17024+j.val)%2 = (qaFinal (17024 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17024+j.val)/2 = (qaFinal (17024 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17088+j.val)%2 = (qaFinal (17088 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17088+j.val)/2 = (qaFinal (17088 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17152+j.val)%2 = (qaFinal (17152 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17152+j.val)/2 = (qaFinal (17152 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17216+j.val)%2 = (qaFinal (17216 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17216+j.val)/2 = (qaFinal (17216 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1728+j.val)%2 = (qaFinal (1728 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1728+j.val)/2 = (qaFinal (1728 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17280+j.val)%2 = (qaFinal (17280 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17280+j.val)/2 = (qaFinal (17280 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17344+j.val)%2 = (qaFinal (17344 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17344+j.val)/2 = (qaFinal (17344 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17408+j.val)%2 = (qaFinal (17408 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17408+j.val)/2 = (qaFinal (17408 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17472+j.val)%2 = (qaFinal (17472 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17472+j.val)/2 = (qaFinal (17472 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17536+j.val)%2 = (qaFinal (17536 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17536+j.val)/2 = (qaFinal (17536 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17600+j.val)%2 = (qaFinal (17600 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17600+j.val)/2 = (qaFinal (17600 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17664+j.val)%2 = (qaFinal (17664 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17664+j.val)/2 = (qaFinal (17664 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17728+j.val)%2 = (qaFinal (17728 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17728+j.val)/2 = (qaFinal (17728 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17792+j.val)%2 = (qaFinal (17792 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17792+j.val)/2 = (qaFinal (17792 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17856+j.val)%2 = (qaFinal (17856 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17856+j.val)/2 = (qaFinal (17856 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1792+j.val)%2 = (qaFinal (1792 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1792+j.val)/2 = (qaFinal (1792 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17920+j.val)%2 = (qaFinal (17920 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17920+j.val)/2 = (qaFinal (17920 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17984+j.val)%2 = (qaFinal (17984 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (17984+j.val)/2 = (qaFinal (17984 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (18048+j.val)%2 = (qaFinal (18048 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (18048+j.val)/2 = (qaFinal (18048 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1856+j.val)%2 = (qaFinal (1856 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1856+j.val)/2 = (qaFinal (1856 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (192+j.val)%2 = (qaFinal (192 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (192+j.val)/2 = (qaFinal (192 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1920+j.val)%2 = (qaFinal (1920 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1920+j.val)/2 = (qaFinal (1920 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1984+j.val)%2 = (qaFinal (1984 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (1984+j.val)/2 = (qaFinal (1984 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2048+j.val)%2 = (qaFinal (2048 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2048+j.val)/2 = (qaFinal (2048 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2112+j.val)%2 = (qaFinal (2112 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2112+j.val)/2 = (qaFinal (2112 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2176+j.val)%2 = (qaFinal (2176 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2176+j.val)/2 = (qaFinal (2176 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2240+j.val)%2 = (qaFinal (2240 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2240+j.val)/2 = (qaFinal (2240 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2304+j.val)%2 = (qaFinal (2304 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2304+j.val)/2 = (qaFinal (2304 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2368+j.val)%2 = (qaFinal (2368 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2368+j.val)/2 = (qaFinal (2368 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2432+j.val)%2 = (qaFinal (2432 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2432+j.val)/2 = (qaFinal (2432 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2496+j.val)%2 = (qaFinal (2496 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2496+j.val)/2 = (qaFinal (2496 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (256+j.val)%2 = (qaFinal (256 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (256+j.val)/2 = (qaFinal (256 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2560+j.val)%2 = (qaFinal (2560 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2560+j.val)/2 = (qaFinal (2560 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2624+j.val)%2 = (qaFinal (2624 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2624+j.val)/2 = (qaFinal (2624 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2688+j.val)%2 = (qaFinal (2688 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2688+j.val)/2 = (qaFinal (2688 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2752+j.val)%2 = (qaFinal (2752 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2752+j.val)/2 = (qaFinal (2752 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2816+j.val)%2 = (qaFinal (2816 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2816+j.val)/2 = (qaFinal (2816 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2880+j.val)%2 = (qaFinal (2880 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2880+j.val)/2 = (qaFinal (2880 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2944+j.val)%2 = (qaFinal (2944 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (2944+j.val)/2 = (qaFinal (2944 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3008+j.val)%2 = (qaFinal (3008 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3008+j.val)/2 = (qaFinal (3008 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3072+j.val)%2 = (qaFinal (3072 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3072+j.val)/2 = (qaFinal (3072 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3136+j.val)%2 = (qaFinal (3136 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3136+j.val)/2 = (qaFinal (3136 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (320+j.val)%2 = (qaFinal (320 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (320+j.val)/2 = (qaFinal (320 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3200+j.val)%2 = (qaFinal (3200 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3200+j.val)/2 = (qaFinal (3200 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3264+j.val)%2 = (qaFinal (3264 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3264+j.val)/2 = (qaFinal (3264 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3328+j.val)%2 = (qaFinal (3328 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3328+j.val)/2 = (qaFinal (3328 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3392+j.val)%2 = (qaFinal (3392 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3392+j.val)/2 = (qaFinal (3392 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3456+j.val)%2 = (qaFinal (3456 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3456+j.val)/2 = (qaFinal (3456 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3520+j.val)%2 = (qaFinal (3520 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3520+j.val)/2 = (qaFinal (3520 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3584+j.val)%2 = (qaFinal (3584 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3584+j.val)/2 = (qaFinal (3584 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3648+j.val)%2 = (qaFinal (3648 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3648+j.val)/2 = (qaFinal (3648 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3712+j.val)%2 = (qaFinal (3712 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3712+j.val)/2 = (qaFinal (3712 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3776+j.val)%2 = (qaFinal (3776 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3776+j.val)/2 = (qaFinal (3776 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (384+j.val)%2 = (qaFinal (384 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (384+j.val)/2 = (qaFinal (384 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3840+j.val)%2 = (qaFinal (3840 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3840+j.val)/2 = (qaFinal (3840 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3904+j.val)%2 = (qaFinal (3904 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3904+j.val)/2 = (qaFinal (3904 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3968+j.val)%2 = (qaFinal (3968 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (3968+j.val)/2 = (qaFinal (3968 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4032+j.val)%2 = (qaFinal (4032 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4032+j.val)/2 = (qaFinal (4032 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4096+j.val)%2 = (qaFinal (4096 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4096+j.val)/2 = (qaFinal (4096 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4160+j.val)%2 = (qaFinal (4160 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4160+j.val)/2 = (qaFinal (4160 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4224+j.val)%2 = (qaFinal (4224 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4224+j.val)/2 = (qaFinal (4224 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4288+j.val)%2 = (qaFinal (4288 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4288+j.val)/2 = (qaFinal (4288 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4352+j.val)%2 = (qaFinal (4352 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4352+j.val)/2 = (qaFinal (4352 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4416+j.val)%2 = (qaFinal (4416 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4416+j.val)/2 = (qaFinal (4416 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (448+j.val)%2 = (qaFinal (448 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (448+j.val)/2 = (qaFinal (448 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4480+j.val)%2 = (qaFinal (4480 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4480+j.val)/2 = (qaFinal (4480 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4544+j.val)%2 = (qaFinal (4544 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4544+j.val)/2 = (qaFinal (4544 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4608+j.val)%2 = (qaFinal (4608 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4608+j.val)/2 = (qaFinal (4608 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4672+j.val)%2 = (qaFinal (4672 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4672+j.val)/2 = (qaFinal (4672 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4736+j.val)%2 = (qaFinal (4736 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4736+j.val)/2 = (qaFinal (4736 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4800+j.val)%2 = (qaFinal (4800 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4800+j.val)/2 = (qaFinal (4800 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4864+j.val)%2 = (qaFinal (4864 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4864+j.val)/2 = (qaFinal (4864 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4928+j.val)%2 = (qaFinal (4928 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4928+j.val)/2 = (qaFinal (4928 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4992+j.val)%2 = (qaFinal (4992 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (4992+j.val)/2 = (qaFinal (4992 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5056+j.val)%2 = (qaFinal (5056 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5056+j.val)/2 = (qaFinal (5056 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (512+j.val)%2 = (qaFinal (512 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (512+j.val)/2 = (qaFinal (512 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5120+j.val)%2 = (qaFinal (5120 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5120+j.val)/2 = (qaFinal (5120 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5184+j.val)%2 = (qaFinal (5184 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5184+j.val)/2 = (qaFinal (5184 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5248+j.val)%2 = (qaFinal (5248 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5248+j.val)/2 = (qaFinal (5248 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5312+j.val)%2 = (qaFinal (5312 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5312+j.val)/2 = (qaFinal (5312 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5376+j.val)%2 = (qaFinal (5376 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5376+j.val)/2 = (qaFinal (5376 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5440+j.val)%2 = (qaFinal (5440 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5440+j.val)/2 = (qaFinal (5440 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5504+j.val)%2 = (qaFinal (5504 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5504+j.val)/2 = (qaFinal (5504 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5568+j.val)%2 = (qaFinal (5568 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5568+j.val)/2 = (qaFinal (5568 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5632+j.val)%2 = (qaFinal (5632 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5632+j.val)/2 = (qaFinal (5632 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5696+j.val)%2 = (qaFinal (5696 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5696+j.val)/2 = (qaFinal (5696 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (576+j.val)%2 = (qaFinal (576 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (576+j.val)/2 = (qaFinal (576 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5760+j.val)%2 = (qaFinal (5760 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5760+j.val)/2 = (qaFinal (5760 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5824+j.val)%2 = (qaFinal (5824 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5824+j.val)/2 = (qaFinal (5824 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5888+j.val)%2 = (qaFinal (5888 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5888+j.val)/2 = (qaFinal (5888 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5952+j.val)%2 = (qaFinal (5952 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (5952+j.val)/2 = (qaFinal (5952 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6016+j.val)%2 = (qaFinal (6016 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6016+j.val)/2 = (qaFinal (6016 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6080+j.val)%2 = (qaFinal (6080 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6080+j.val)/2 = (qaFinal (6080 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6144+j.val)%2 = (qaFinal (6144 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6144+j.val)/2 = (qaFinal (6144 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6208+j.val)%2 = (qaFinal (6208 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6208+j.val)/2 = (qaFinal (6208 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6272+j.val)%2 = (qaFinal (6272 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6272+j.val)/2 = (qaFinal (6272 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6336+j.val)%2 = (qaFinal (6336 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6336+j.val)/2 = (qaFinal (6336 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (64+j.val)%2 = (qaFinal (64 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (64+j.val)/2 = (qaFinal (64 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (640+j.val)%2 = (qaFinal (640 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (640+j.val)/2 = (qaFinal (640 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6400+j.val)%2 = (qaFinal (6400 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6400+j.val)/2 = (qaFinal (6400 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6464+j.val)%2 = (qaFinal (6464 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6464+j.val)/2 = (qaFinal (6464 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6528+j.val)%2 = (qaFinal (6528 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6528+j.val)/2 = (qaFinal (6528 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6592+j.val)%2 = (qaFinal (6592 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6592+j.val)/2 = (qaFinal (6592 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6656+j.val)%2 = (qaFinal (6656 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6656+j.val)/2 = (qaFinal (6656 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6720+j.val)%2 = (qaFinal (6720 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6720+j.val)/2 = (qaFinal (6720 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6784+j.val)%2 = (qaFinal (6784 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6784+j.val)/2 = (qaFinal (6784 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6848+j.val)%2 = (qaFinal (6848 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6848+j.val)/2 = (qaFinal (6848 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6912+j.val)%2 = (qaFinal (6912 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6912+j.val)/2 = (qaFinal (6912 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6976+j.val)%2 = (qaFinal (6976 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (6976+j.val)/2 = (qaFinal (6976 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (704+j.val)%2 = (qaFinal (704 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (704+j.val)/2 = (qaFinal (704 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7040+j.val)%2 = (qaFinal (7040 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7040+j.val)/2 = (qaFinal (7040 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7104+j.val)%2 = (qaFinal (7104 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7104+j.val)/2 = (qaFinal (7104 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7168+j.val)%2 = (qaFinal (7168 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7168+j.val)/2 = (qaFinal (7168 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7232+j.val)%2 = (qaFinal (7232 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7232+j.val)/2 = (qaFinal (7232 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7296+j.val)%2 = (qaFinal (7296 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7296+j.val)/2 = (qaFinal (7296 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7360+j.val)%2 = (qaFinal (7360 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7360+j.val)/2 = (qaFinal (7360 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7424+j.val)%2 = (qaFinal (7424 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7424+j.val)/2 = (qaFinal (7424 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7488+j.val)%2 = (qaFinal (7488 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7488+j.val)/2 = (qaFinal (7488 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7552+j.val)%2 = (qaFinal (7552 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7552+j.val)/2 = (qaFinal (7552 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7616+j.val)%2 = (qaFinal (7616 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7616+j.val)/2 = (qaFinal (7616 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (768+j.val)%2 = (qaFinal (768 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (768+j.val)/2 = (qaFinal (768 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7680+j.val)%2 = (qaFinal (7680 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7680+j.val)/2 = (qaFinal (7680 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7744+j.val)%2 = (qaFinal (7744 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7744+j.val)/2 = (qaFinal (7744 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7808+j.val)%2 = (qaFinal (7808 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7808+j.val)/2 = (qaFinal (7808 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7872+j.val)%2 = (qaFinal (7872 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7872+j.val)/2 = (qaFinal (7872 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7936+j.val)%2 = (qaFinal (7936 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (7936+j.val)/2 = (qaFinal (7936 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8000+j.val)%2 = (qaFinal (8000 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8000+j.val)/2 = (qaFinal (8000 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8064+j.val)%2 = (qaFinal (8064 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8064+j.val)/2 = (qaFinal (8064 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8128+j.val)%2 = (qaFinal (8128 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8128+j.val)/2 = (qaFinal (8128 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8192+j.val)%2 = (qaFinal (8192 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8192+j.val)/2 = (qaFinal (8192 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8256+j.val)%2 = (qaFinal (8256 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8256+j.val)/2 = (qaFinal (8256 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (832+j.val)%2 = (qaFinal (832 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (832+j.val)/2 = (qaFinal (832 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8320+j.val)%2 = (qaFinal (8320 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8320+j.val)/2 = (qaFinal (8320 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8384+j.val)%2 = (qaFinal (8384 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8384+j.val)/2 = (qaFinal (8384 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8448+j.val)%2 = (qaFinal (8448 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8448+j.val)/2 = (qaFinal (8448 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8512+j.val)%2 = (qaFinal (8512 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8512+j.val)/2 = (qaFinal (8512 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8576+j.val)%2 = (qaFinal (8576 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8576+j.val)/2 = (qaFinal (8576 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8640+j.val)%2 = (qaFinal (8640 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8640+j.val)/2 = (qaFinal (8640 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8704+j.val)%2 = (qaFinal (8704 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8704+j.val)/2 = (qaFinal (8704 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8768+j.val)%2 = (qaFinal (8768 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8768+j.val)/2 = (qaFinal (8768 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8832+j.val)%2 = (qaFinal (8832 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8832+j.val)/2 = (qaFinal (8832 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8896+j.val)%2 = (qaFinal (8896 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8896+j.val)/2 = (qaFinal (8896 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (896+j.val)%2 = (qaFinal (896 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (896+j.val)/2 = (qaFinal (896 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8960+j.val)%2 = (qaFinal (8960 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (8960+j.val)/2 = (qaFinal (8960 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9024+j.val)%2 = (qaFinal (9024 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9024+j.val)/2 = (qaFinal (9024 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9088+j.val)%2 = (qaFinal (9088 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9088+j.val)/2 = (qaFinal (9088 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9152+j.val)%2 = (qaFinal (9152 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9152+j.val)/2 = (qaFinal (9152 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9216+j.val)%2 = (qaFinal (9216 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9216+j.val)/2 = (qaFinal (9216 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9280+j.val)%2 = (qaFinal (9280 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9280+j.val)/2 = (qaFinal (9280 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9344+j.val)%2 = (qaFinal (9344 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9344+j.val)/2 = (qaFinal (9344 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9408+j.val)%2 = (qaFinal (9408 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9408+j.val)/2 = (qaFinal (9408 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9472+j.val)%2 = (qaFinal (9472 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9472+j.val)/2 = (qaFinal (9472 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9536+j.val)%2 = (qaFinal (9536 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9536+j.val)/2 = (qaFinal (9536 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (960+j.val)%2 = (qaFinal (960 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (960+j.val)/2 = (qaFinal (960 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9600+j.val)%2 = (qaFinal (9600 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9600+j.val)/2 = (qaFinal (9600 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9664+j.val)%2 = (qaFinal (9664 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9664+j.val)/2 = (qaFinal (9664 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9728+j.val)%2 = (qaFinal (9728 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9728+j.val)/2 = (qaFinal (9728 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9792+j.val)%2 = (qaFinal (9792 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9792+j.val)/2 = (qaFinal (9792 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9856+j.val)%2 = (qaFinal (9856 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9856+j.val)/2 = (qaFinal (9856 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9920+j.val)%2 = (qaFinal (9920 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9920+j.val)/2 = (qaFinal (9920 + j.val)) / 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9984+j.val)%2 = (qaFinal (9984 + j.val)) % 2 := rfl
example (qaBank qaIndex qaFinal qaCat : Nat → Nat) (j : Fin 64) : (qaFinal) (9984+j.val)/2 = (qaFinal (9984 + j.val)) / 2 := rfl
