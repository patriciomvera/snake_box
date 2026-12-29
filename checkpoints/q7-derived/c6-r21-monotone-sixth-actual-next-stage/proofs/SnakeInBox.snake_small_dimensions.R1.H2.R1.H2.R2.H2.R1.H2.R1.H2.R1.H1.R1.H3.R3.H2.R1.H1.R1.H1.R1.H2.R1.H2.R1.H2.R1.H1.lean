import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
end Replay

namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x185d3c0185862a18571f9c71c2ee0bd130a0be030d54d03d14ebc3cb4ea93b44e913be4ea53a84e8139f4e7927e49fc88c2208f523d2882cc718f4d0a482940a68c620a70ff30f083bd3d24f480ee03b6071447007a4522146c5f7043463517ac3b90f503c00eec3ba0e943a40e68399 else (if page < 2 then 0xc7f5157462d17a45bdc0949cd84970017426ced7235c89d245cf5b356cb8f763fc4ff054c0f753ee14fe3dc19fb3edd4fd3f6151b3dc8fd754699d53ed14f9675324ac88f1fcc729b1335b8d8735c0d714f71b196c5722fc88b1fbc724c7131d4c7867fd35267e71c815c05a015c8632 else 0xc8d7201c73ccc33368cc63331f427d05f408daa36c26ae0bb25aa0ba262a21e826899e8b8e0ac88385c119b0651194065c196f273c96324dc7fc50213a4447c9cb24cc8971fe82ddee10da035c0fa43df0f8df9b7e25f867e15f807df40487cc5f307c89f1f7c75f187c5df16c95b24b)) else (if page < 5 then (if page < 4 then 0x57215cacb1b2c1caa7296c9df25bc94722ac80f1d18d11220490523448b522794e529694da5ec43a65ee8c062ff93ea4f98bbe5ae891a44388ad06d94f5069836d02e836a437416e436831506493c20d290ab2c0ca57276c96b250c80b1d093b8d9636a0d98366dfacca9f275c96724f else 0x950dc239cc288dca8daa16d71b729445b5b6d96504a189b6b942db6eca163ce6939a649149a4d69d246069c645bcb7b2c7cb0b2b1caab297c9e325cc94b238c8af204c74981960e981f60c582a8dca72b9e417988c5d7729e397968c5578c8c3e6fd9d3d78f8c4674e55ed579573a0f3) else (if page < 6 then 0xb572b48ad1ebdb1df87831ec878927b09e2b3f85d71a0c682b3baceaaec2bae10083fa7965e5e9a626b0798669b9a8de639a7a6aecba72cac97f255975dd0773f9cfa74e9d3b97c5d3c97ca5f7cba32e0cab327ac9532067259cb57299ca096ee89196e72dda63698cc94dbc97065c1e else 0xb5259ba6632d6e61d987861eaf4b5ae56ed5af56d0b3f6cf8bb1d48952e949257c93925031411af3140a503ebcabb0124e49592a44a9d2a3b436d11b6ead0ab44edbdb42edd8af90eea3c04ef3424509ab055095424ed58b03ac11b548daf36d2bc1b676bbdaef0ce7339ab4cad2ab49))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x7ef5fc2af4b025af47021c081ef77d59f5cad79f5aad72b5bbfb2e1f7715de97741dca7725e897a22e30b8b2fb67435d56bc91d5fb835d58bc9ee08756ef82b82af23bea6f25bdfdc2fb745c3bb75eee5b752ee1bd82dd6bb92f7dbd79ae56b4dade6dd6da7b6aeed0b696f54b6aaecf else 0xc3370759592553b772ddfc112de1c11f0c7c3924e1930a4ceb6cadb5b6c3031c32e422900a4049032d7d8e470b6c2d635a8dfe383b492385b49e37db48b03db497070c0e7090b40ad01b416cff87221e0874effac197061c17b05dc126057816205b819e0618432c2cb0ab023c07dfc4) else (if page < 10 then 0xbe1af88c3a68d1be330edc4ea8cfbe2b0ebc5aef6bc342f71c353132bdbb0d2c5a6857bcea826a06a821a07684dc29f0a69de27a79eae7a5bcaf09b9eaaf2cbccb09cbcbb098c4def30c26b156c4feeecbbaeef1c13aeeec12f12bbbc304dc4d2607982a604c256598b7f6dffb7ef079 else 0x33aed091efece91772bf80dff2f1cbcb302ab72aedbf4efd4bf5b165bf5f166c5f6ac8ab0aabeaaf6abcbf22fc9c586fb5a916a41a902a3fa682fafa686fb3c56716dbe3a95ba54e952a536950a53e96ea5c6974be6b0f6a5caf98c3d2976c506973be670f5c50af9bc50317aa31e8cb)) else (if page < 13 then (if page < 12 then 0x251494124348c022d08ac22a084720ec835c66eae1c66aacbc636a55c62a984a577179a2d316fa1ef164c57e5e7c4125a1c3be535c3824eb90a63988d8308c8b4706e882f038823301ebf9efce77bafc27462f8f6ffaf7a6bf6f5c6739886bc696fbbb66ebf4e6ae274972db93cb0dbd else 0x2d40a0828045481490c5106180c7cdacc4b311cc3930acc1d300cbf92f98bdf2f04c5a2edcba42d78b562ca8ae6315cab028c06bf3140451a0f683a79e9e7179bde6e799de547889df274d9b4a69f9a5b68f9a1c555155154093ec4054ffd3f44fc53ef4fbb3e20f793dc49d62520947) else (if page < 14 then 0xaed2bb1ae9aba4ae86b9dacd6b33acc2af6ac3a861a16e25f897a7609b9e74b58ee1629d414037ece6f87d328679d5a7049bada097301a0723e984e23e14ea22854e85c408cc532676b735454773345374d7c5324d5c535612934c14cd34958f962d4d853544d193423054b91299cbf4 else 0xc1f3130c1fb15bc4bb07dc557153bc5b157bb52ed5c4d712aba2f158c4e70bfc3eadfabd9afb7b7e2f65bea2fa6bd5ef0fbeaaf56b31ace1bef2cd9baf6cd5bae6cd6bc4eeb3bc36eb8ad52eb2ad4eeb0b83acf5b3d2da3b3c6e04b3cada1b7d6d65b1b6faeb832cd0acfabcfaf0abc0)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xa01a2d421a886c873402c484e847658995609095d3477d95eafed195478d6a9ac068171deab691e5196dafe8d6711fee963b76e64aaa1d1baab6e5b65396c9ac022f41db51f147cd99cafe44f67f6abfda3c24ab9284f193b6cf4132b6c7f60b121807627ef21e1ddfbd6316cc5a307f else 0xa4f4f438f621dd8de285a77659c45278edfa3d4950b2ae7f73c694761e3424ea00eb25aff947a21a2a539b682d33bf6bf5526916246eae1c5de5dcda4c5cc55c22d4b588270fa852b7e7791863a4f8357546695155b25866039c895a320b6aff112c5a9919459041eb619187f869241d) else (if page < 18 then 0xa6fab61ba52e8e5f1ee90b9e0ef21b92e923c4edc3520ea3e9d194deb9cee8aad5e066a7129c876f24627761c2910cd86b61b586c587138912c44ba9b266d06015b60229730382d2218258e800adc1daa1dca079489804d8005dbf5ad54a181c10021e2ab06091c23c52f68081dbdcaa else 0x9298ede80e1a05ba5daed8fcc5966564f111b567a10cdd33fae4e0513c42bf21c65f533c0ced0136ab84728ab1f66e0ac46cc9d94b212b28acf201d1c7120e3abeac7b9c195b9f62e71ba71493ac786f0ae329c13c169c647dae9d47eab4480ba4dd16ed23ea7ad1e7929456aac70779)) else (if page < 21 then (if page < 20 then 0x1dcc7773a3dddb7685a59a55cf1da9348c854c4ec8574921107e204ba35af38047525109691ef47c1281aad5dbba4d54af223630e9f5a819b946e508b562b8691d814778ceb38d38f4f9b12945a8e4887b6f020d48a641c58386c77799de71b35ca8a4ba7e3b960c8369e07a3ad89c4a else 0xae66b3aa3ce9f90970c6c5190e5652aac47ac86f0aba66e98aa62bec3aa0951a7e0e6b448512a3a384f01b960433d1549f095d4976b06baa8fa23e4ac1492b15321a807ea3f4beae4255a6afb873857e776ae07c777280b3c91da79bcda663a20e71768dda0b271da97696b91ac6529d) else (if page < 22 then 0x550c1e50b79a48a49595f3b3dd9eace02653b5a914908dd828dac2a4a6d8534a4f01e13d0a021761119b3b4aa24515576e31e8ef945fd49924b41d9a8b51e451c6936091518181029561db28eb0c0e9eaa5529219302924931e1a5a6ee9c2a70087f665e923b7c117d4580f003baea4e else 0x31e4b45afa0ae230a4a882a0cc322a08b343120aa31ab4adf6b6cb1a2dd039529f0c012bcc6922d20b6d600ca891a7cc542eb15d43044bd92fbcc0f74a8c3a2d54c002a5468b2bc8a3e312a0412904bfa0e4069130fcb0a0e4c79f2ac86971a3cab66034a341a4068e28f46a704a1500))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x1f0480b28b8b9e2e206b03060b7c2834a153098c17ace4b325384ae128d57e53034b3d2f3d18f2de825f00acbf21a75dc409ec2786030a8d2d74bd1288cbca3084a92ad8c7c912347c514aca5d28e0b4c8028f6e2a183741f104892a058002a14a845df4c4f3634b441ff4c4132c0a78 else 0x1dd8b8d27eca3630086b21abca572b9ca3aa45a8f729865b22d38bc72eb8c10464cbad2934a3b2990c4429e4a732d88b2e2ef0a3c2da0b9a2b5ca692b159ad2f2486d45a8b571a28bc42e59c922c08b1d2af0abf2e7587d3c8cc0c22ac28c3148a4a3180af72e7c7f01af8a262ad69b9) else (if page < 26 then 0x2b1cc093114c062fb8b422d8cbdb2d18c1f30f08002c4c8761f468ea290ca4409f83ab3038bb12b90ba62ea0b012c34b0e2b946b51acca9f4494ade3064ad22f48a632b44b302940c5c31743aa4ecca582908bd696a4c4e29258612914c994d04f3a294468d2b74a5a2b40a6b2938a59 else 0x1fbca2f3a402f0c114a772c6cc3629ea6cf1a60bfd2fecaae2f90a7529c99633050aab2aa0a743090a762aa521a29eca122c48b6f6994b0c6a426f2317cb6e2ca0b522e18bb62d9cbce2fa8c1eb440ae329fdac430b0b492f34c9a2bea7072fb511966ad9af454cb9cb0f4b4f2ee4acb)) else (if page < 29 then (if page < 28 then 0x2c7cb8b2e254a029f82281f38a6a1fccb2b282caaf2dd4c5927f4aa4953022723c0abb2af8a682af4af42b00b383d50b941f8c5dd3160a4fa4a0a8c2a4cb662bd4b712879816177c8062b04bec2f40bc62f302890850b192f15a93148cb002be0a482d0cbb80cc6c892280b3e2824bbb else 0xd19b4d8d05b43bd0a345dd15b453d19f464d10f455d1b741ed183463d1a347ad333457d0a74ead1ef45cd13f459d1f3486d2db41cd247493d1df450d10b451d1ab46ed083444d1c34a5d0eb439d20b476d163452d1ff465d1aca322ce46efad90a2dad94f162ba85e02ce825e2290ab4) else (if page < 30 then 0xd5a3557d7bf5eed5ef564d5a7565d5175fbd527556d51b5b3d4b3529d537570d8075fed46b534d5d3538d5af5bfd4db54fd48b55ed4df54ad5d755dd6eb53fd703542d5ab540d5b3555d58f523d4f3551d50f553d507552d543561d4b756fd09f46cd213483d0ab4f4d17b480d16f45a else 0x3612d57355bd59f566d56b54ed4ef535d55354bd53356ed4af544d51f5ffd4eb559d6fb558d4e7607d5db52ad52356dd583562)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3c04e00ec07d004c0a7027c02f01040a20300083018c0c001b4017008008b00e80bb00b00160300061016c033030009000940c0012c09e01d009901440c002fc09d02ac07e02dc00401a000500b406c02100500004062006004a000800600a0007009c03502c404900a402a011003e else (if page < 2 then 0x2c07903000a902540c003000c0030009a021c0c00300019030006f01080c0025c08903000c003000c0030009203000c002e40c003000c003000c003000c003000c00280058030008100dc05d01180c0026c030023808d030008c03000b400fc0c002c80bc01500c002f80960000047 else 0x3000c003000c003000c002a8076019408501200c003000c003000c00084052030009302b00c001e80a10034015004008a019003c03000c003000b500440660030098008c05c030006003000c00300012023c07c02500c003000c002cc08600d805501ec07503000c003000400130071)) else (if page < 5 then (if page < 4 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0008801403000c002b406e030002603000c002940c0030003d03000c003000c003000af02440c003000c001e00c003000c003000ae else 0x780c003000c003000c003000c003000c003000c003000c001580c003000c003000c003000a803000c003000c003000c003000c003000c003000c003000c003000c003000c0019c0c003000c003000c001c80c003000c003000c003000c000740c003000c003000c000c80c003000c0) else (if page < 6 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0030002e03000c0000c0c003000c003000c003000c001cc0c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c0029808000ac0c001ac0c003000c003000c002c001f03000c003000c003000c0030004f03000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c001fc0c003000c003000c0030004d0300077))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x3000c003000c00300038030008803000c003000c003000c003000c003000c0030000a03000c003000c003000c001140c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c002080a401780c003000c0027001c03000c003000c003000c003000c003000c003000c003000c003000c000900c001a806903000c000680c002d80c003000c003000c003000c003000c003000c003000c003000c003000c0) else (if page < 10 then 0x3000c0030003403000c0030004303000c003000c003000c003000c003000c003000c003000c003000c003000c0006c0c003000c003000b803000c003000c003000c003000c003000c003000c003000c000380c003000c003000c003000c003000c003000c003000c003000c00300057 else 0x3000c003000c003000c003000c003000c003000c0030005303000c003000c003000c003000c003000c003000c003000c003000c003000c003000ba03000c003000c003000c003000c003000c003000c001c00c003000c003000c0030003103000c001680c003000c003000c003000c0)) else (if page < 13 then (if page < 12 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c0030005f03000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c001640c003000c002f40c003000c003000c0030003903000c003000c003000c003000c003000c0) else (if page < 14 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000a303000c003000c003000c0030000803000c003000c003000c0)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c000240c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0) else (if page < 18 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0)) else (if page < 21 then (if page < 20 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0) else (if page < 22 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0) else (if page < 26 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0)) else (if page < 29 then (if page < 28 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0) else (if page < 30 then 0x3000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0 else 0xc003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c003000c0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1bc05e027007ef01f80bc04ff80bc04e00fde02f015803ef015809c01f2908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480900115206901c80a7480e4052009a903480a404fa4052027004e901c80a404f520a7014809f901b80a404f9c06e02f013d380dc052027ce037014809e9c05e029013e701780a404fb80bc052027810308104043420610208086840c2021008e1020808402342061010806708104042019c202100c804632111c205901080663005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e003201600a0022640b203900ccc81640320099901c8064013320390108066c80e4042019990108064013c808403200988014006002000880380180088802400a0030010004401c00c8802400a0030010004401800891010804401b0804401e00d91047804401f0e047013805c01e007802800d1e04f017803e780bc02200fe4052019004c481240520098902480640131202900c8026480a403200989014804401324052011004c900c804401348064022009,0xe390e0b0ddd0db00d820d550d3f0d290cc50c610bfd0b990b350b060ad80aa90a7b0a4d0a1e09f109c3099409660937090908dc08ad087e084f082107f207c407960780075206ee068a062605c2055e052f050004d104a204740445041803b4035002ec02bd0290026101fd01ce01a001730144011500e600b80089005b002d0000) else (if page < 2 then (0x282119a0020008203e01e00e0060020a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c104081040738204101c808704082039018e0810407a039bf03f80fc05f7e07f01f80defc07e037017ff01f80dc05f7e07f02080fff810407e02fbf02080fc06ffc08203f01bf901c80a40337204101c8067c8104072019f204101c80a6080e4052019f203901a8067c80e406a029e406a02900cf902080e406b0407203500cc101c80d4053e407203700cf901c80dc053c80dc0520198203901b8066080e406e029f203901b80d7901b80d4033c80dc06a0298203901b80d66e1359b84a66e1199b8446080fc0720379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01b80c804c016ee03f01b809edc0ee03901bdb80fc0720379a84be6a1299a84666a1119a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01a80c8048014b503a80e406bd4072035012da80f40720359784465c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f805e02a013003b780fc05e00f,0xd8e0d780d140cb00c4c0be80bb90b8a0b5b0b2c0afd0ace0a9f0a710a420a1409e509b70989095a092c08fe08d008a208740847081907eb07bd078f07610734070606d806aa067d06500622060c05f605e005ca059c053804d40470040c03de03af0380036a0354033e032802c4026001fc01cd019f0170015a00f60092002e0000) else (0xaa84beaa119aa8446a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700aa0520220053a81740aa045d502c815408bd40b2055022c081c40c2051d103881840a3c40c2051008e881840a2049c20510248047881840a2049c20510268047881840a204dc205102681270814409e011e2061028813f0814409e049c205102781369c0ce03701780a004f023003b7817c09e00fde04f023803ef813c08e00fde04f025803ef813c09600fa685069a137a684d69a119a603300d805c028013409400ca603300d805c028013408800ca503280b404e026012c08400aa4850692135a484a692119c20590288126900c803401600a00490230112900c803401600a00490230022900c803401600a0049022002348164092009b20490228026c812408e009c702b813c08f8e067024811f1c0ae049023e702b812408f8e04f024811eb813c092047a203100c80540240114084004c502a813408b940aa04d022e28194092045c502a812408b940aa049022e28134092045ca04d0248116a8134092045a084de82135,0xcdc0cc60cb00c9a0c360bd20b6e0b0a0adc0aad0a7f0a500a2109f309c409960968093a090c08de08b008820854082607c2079407660738070a06dc06c606b0069a0684062005bc05580542052c0516050004d2046e040a03a60378034a031c02ed02be028f02610232020401a001710143011400e500b70088005a002c00160000))) else (if page < 5 then (if page < 4 then (0x1c40d2065014f1034819c053610abd842ab610a6d84293610a0d8426f6109ad842536108cd842236007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c01400410206102f81670817c0ba021c205f02e8166040fe06102fd781bc07e02f81680ac04e00f6f81fc0c205fdf030817c09ffc0c205f027ef81840be057fe06102f815f0817c0ae04fdd03e81840bbf40c205d026fd03081740ab840ba055026ec81840b2019d903c81840b3e40c205900cec81840b2049c20590248067c81840b2049d903081640ab840b205500cf903081640ab840b2055024e102c815c033e40c205902be102c815c093840b205702ad5c2ab570a4d5c2835709bd5c26b5708cd5c223840be05902bd581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f015c0a404600b6b81dc0ae047aa8536aa141aa84deaa135,0xbe50bb70b890b730b5d0b470b310b1b0b050aef0ad90ac30aad0a4909e50981091d08b90855082607f807ca079b0737070806d906ab067c064e062005f105c3059505670538050904db04ac047e0450042103f303c503970369033b030d02df02c902b3029d02870271025b0245021701b3014f00eb008700580042002c00160000) else (0x1f20790348167e40f207501cfc81e40ea069f904081e40eb770a5dd81ec07803b81c80cc05601b7b81dc0ae037f703f81dc06fee07f03b815ff81dc0ae037fe07703380dff81dc0ce057f703f81dc0e7fc0ee07301bff03b81cc0affc0f207701bdd428b7407a01f00f007503901900a9f40ea05501afd03a819406bf40ea06502af903a815406bf40f207501afd03c81d40abf40ea07301afd03a81cc0ab710b0dc42af710aadc429f710a6dc4293710a0dc426f7109adc425f71094dc423371088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187881c40d2051f104081c40d3e20ef03881bfbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027f1037819c05fc40de067027ff03881bc0cfde07103781af881bc0d602fe206f035813ff81c40de06bf206902480a7881a4092029f207103480a7c81c40d2049,0xba10b720b430b140ae50acf0a6b0a3c0a0d09de09b009820954092508f708c9089b0885082107f307c507970769073b070d06df06b1069b0685066f06590643062d0617060105eb05d505bf05a90593052f04cb04670403039f03700341031202e302b402860257022901fb01cd019f01710142011400e600b8008a005c002e0000)) else (if page < 6 then (0x1aa0b504c825754132095042da826412a085d0058028012208e0460222c01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208c044004344142091008d08244112011ef06782bc11f9c0ae04f023c11408600767824411e00faf048823c01f9e0af048823ebc13e091047e7824411e0879f048823c10f920a9044802664112087004c081c40c20418103c81840830207903881860208103e8186040fa061020c081f40e20618103e81e40c30207f0308106040fe071030c081fc0fa061bf85c6fe157bf84defe135bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0be03ffe077037817ff81ec0be03ffe07b037817ff81ec0ee05fbe85c6fa161be8536fa141be84d6fa119be02000fa07a03a01b00b803cbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbfa07d03d81d7e81ec0ea05dbd857ff41f607d03dfd81fc0fa07bbc84d6f008003c81d80e806802c00e3e40f205901cfc81e40d2039,0xd550d260cf70cc80c720c1c0bc60b700b1a0aeb0abc0a8d0a370a0809d909aa097b094c091d08ee08bf089008610832080207d307a407750746071706e806d206bc06a60690062c05c80564050004d204a404760448041a03ec03d603c003aa0394037e0368030402a0023c01d801a9017a014c0136010700d800c2005e002f0000) else (0xf405e02e016a0b20520253d01780b805a82c8148034f405e02e016a0a404a00d3d416a0b304add02d81680b30510248065e40ba05a02cc1440920197902e816c0b30510248065e60b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbbc17e0af047df82bc14e08fbf05782ac14f700b005482981480880147402e01600a90530290051d00b805802a41480880147482a414a029e605b02b814e0a2043009adc14e087013db82bc14e027b7057829c10f520a7043809edc1520a7013db82a414e087b705782a414fc00a104f027013009001070030014209e04e0260041820a1048808704142099010d08264122021c10508264123820a104e82470414209d04cd08274132091c1050827c123820a104f82668413e099048fc8364172099d805c028013209604a02236017009904b0250110018d805c02801320960440063601700a004c8250110018d904c8224033b20a104c806764142099044ec826412a019a104c8254033b20a104c825684132095044d0826412e089a104c825c12b6c09e04c025c12408600b6b02d813c097049021802dae0b704b821f5c16e09904beb826412e087b704c825c10fa80b404e026012a09200a6a02d01380950490210029aa0b504a82175413a095042da827412a085,0xf680f120ebc0e660e370de10d8b0d350d060cb00c5a0c040bae0b7f0b500b210acb0a750a1f09f0099a096b093c090d08de08af0880085107fb07a507760747071806e906ba068b065c062d05fe05cf05a0054a04f4049e0448041903ea03bb038c035d032e02ff02d002a1024b01f501c601970168013900e3008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1920c7043811f5c1920c7023eb832418e087e706b832418f9e0c9063821f9c19e0c9063eb833c1920c7d4066032018a0c204201133418a085022ea833418a045d5066831410baa0c90628117541920c5042e6832418a085d5066832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040808304142041c105f82840830106082fc143820bf05c8286020c105f82f7f817e0ba05b02b813c03ebf05b82bc07ffe0bf05b82bffc1820bf01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82dfe417209901cfc82e4152099f906082e4073f20c105c8267e41820b9054fc82e416a099f905c82d4153f20c105c82d7e41720b704cfc82e416e0a9f906082e416ff20b905b82d7d817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036b7053825c06f7e0b7053825fdc16e0b304bfb82dc1660a7b7059829c12fee0bf05b82cefc16e0b304bdf82dc1660a7,0xd750d460d170ce80cb90c8a0c5b0c2c0bd60ba70b780b490b1a0aeb0abc0a8d0a3609e00989093208db08840854082507f507c607960740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x3f41ba0db06aee836c1aa0cdfa06f03701b60d2065016be41b209902cfc8364192099f906c8354133f20d906a8327e41b20d704cfc83641ae0c9f906c835c1abf20f706c835fd81bc0d806b834818c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fee0d7069825f5c1a60c704bfb835c1a60c7f907a83641abe80dc06c03541a40c402a7a03601aa0d206202500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d50698257c81b40d40698308124052f306b83541a7b60d706a834fc01c00d10670330190050f106882440a3e20d10648147c41a20c9048f8834419a051f10688334123a20cf04881474419e0c9048f8834419e0c9d10678334123e20d106783374419e0cd064f883bc1a20cfef067831c11fbe0cf063823fbc19e0cb047e7832c18e08fec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133741a20cd062f5836c19e0cbeb06d8334197d60cf066832f6c19e0cd065fc83a41b20c9d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a4192089024f48344192089e9064831c113d20d1064831f4419e0c9063eb833c18e047,0xe7e0e4f0e200dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520bfc0ba60b500b210af20ac30a940a650a0f09b90963090d08de08880859082a07d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e4048e043803e203b303840355032602f702c80272021c01c60170011a00eb00bc008d005e002f0000)) else (if page < 10 then (0x3e41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707981dfe41ee0f305bfc83dc1e60d7ff07c83dc1e7f20f506a82d7e41ea0e506afe83e41ea0b5fd07c83d41abfa0f907a8397e41ea0f305afc83d41e60d5fd07c83d41e7f40f607a03cc1a40b20394001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1e20e906881c6020f10748347c41de0e9068f803bc1d40e606702b80ddfe0ef05781bffc1de0cf037f783ac15e06fef075833c15ffe0ef075833fc41de0cf037f883bc19e0afff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0eb8083e41e20e9f90748324153e20e906482a7e41e20e9054fc83c41d20c9f90748394153f20e90728327e41e20e9072fc83a41ce0a9f9074839c193f20f1074839ffc1be0cf02fff837c1ae05fdf06b833c0bffe0df06d833ff01c00dd06d033013805cfd06e833413bfa0dd06a8277741aa0cd04efe83741b60cd,0xcfe0ccf0ca00c710c420c130be40bb50b860b570b280af90aca0a9b0a6c0a3d0a0e09df09b00981092b08d4087d082707d00779074a071a06eb069506660637060805d905aa057b054c051d04ee04bf049004610432040303d403a403750346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (0x654029910486440218f04763c01d890446240110007f83f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110007f83f81f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110107f03f01e00e00600202020f90788206020f90788306020fd0788306020fd07c8306020fd07c83c6020ff07c8306020ff07c83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83dc1de0bfff07d83bc17ffe0fb07b83be000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7f83ec1e607bfd07d83ac177fe0fd07d81effc1fa0fb05dff83f41f60ebff07e83ec1e70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20e906c81e6020f906c81e6020f907481e6020f907482e6020f90748367e41ea0e903cfc83d41d20b9f907a83a41b30107c83d40f30107c83d41d3f20f707481e7e41ee0e905cfc83dc1d20d98083e41ee0e9f907b83d4173f20f707a83a6020ff07c83dfe41ee0b703bfc83dc1ae077,0x134b1335131f130912f312dd12c712b110b90ec10cc90c720c420c120be20bb20b820b520b220af20a9b0a4409ed0996093f091008e108b2085b080407ad075606ff06d006a106720643061405e5058e053704e00489043303dc03850356032602f602c6029602670238020901d901a9017a014b011c00ec00bd008e005e002f0000))) else (if page < 13 then (if page < 12 then (0xf106082440e2041008ef830412205f02080470416a09102080d4023e20a904881c4052011c90548244092029008e082a41220410148046d415209101a80a4023820990488104032011b504c824406a019008d4826412202900c804601080402080ff83fbfe07efe83f3fa07cfd83ebf607afc81e3ee0f6fb81dbea0f4fa81d3e20f0f783bbbe05eee8373ba05cec8363b2058eb835bae056ea8153a6052e881439e0cee7813b9a0cce68133920c8e481238e0c6e28313820c0e081037e0bedf80fb720b8dc80e36e0b6db80db6a0b4da80d366032d782bb5e02ed482a34e0a6d3809b420a0d0808332098cc80632e016,0x780073706ee06a5065c061305ca0581053804ef04a6048f04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xcc0277009d40271a00d9a011006c9804e600798017811bbff80fc013fc03e004fe00f0013f0038004f800c0013d602b004f500a8013ce027004f30098013c8024004f0c0270c02780040009db00d802768034009d700b802750028009d1804e3009cc00600272001300845804e600bfd07c83c40fa079038fe83dc1e207d03b81c7f41f20c103e81e4083fa0f106081f40e2041fb07883040f6071020fc83c41820790388107e41de0c103c81bc083e20df06081c40be041f906683040f204d020fc83141820790228107e419a0bf03c813407ff20c105b81e4082037fd07c82d40fa07901afc837416a07902e80d7e419a0b503c813406bf20c105a81e4082035f906082a40f2041014f8830415207102080a70416a0a902080d4053f20c105381e4082027f906082640f204100cfc82fc13207901f8067e416a09903c80d4033aa0b504c815406a019c505a826408a03500ce082d413204101a8067c415209903880a4033820a904c8104052019b5054826406a02900cfc83c41220790388047e418209103c8104023ee0c104881dc082011,0xc980c850c730c610c4c0c2b0c160c040bf20bda0bb80b960b740b520b300b0e0aec0aca0aa80a860a710a5d0a3b0a1909f709d509b3099e098b096909470932092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 14 then (0x53823c10f2e08f043e3822410f4e089043cb822410f1e089043e2822410b4a089042ca822410b840a2049022810c08487042fb03b81cfb81d40e7f40da04de206d026fd03881b7881b40cbc40da06bde06b015ef035812fd81bc0d7bc0ce027de067023ef034819fa819408be6073eb035f3819f940cbf407a035fa04101ec101e80d7880c4023c408203182031008f101880a710148046080c4053c406202fc405e011c405e029ed036de80f768037680f7d006ed012ca00df404b88037d018e2025ac01b58096ac057ac05e02ba5012e501a8097280a404ba80a404b6c027d804fe013a6013,0x733071106ef06cd06ab0689066706450623060105b805a3058205610540051f04fe04dd04bc049b047a04590438041703f603d503c003ab039603810360033f031e02fd02dc02bb029a027a02590238021801f801e301ce01ba01a60193017f016c0159014601330120010d00fa00e500c400af008e006d004d0039002600140000) else (0xed0728337f41da0e5f10768337f41e20edf10768397b41d60cdfd07683afc41da0ebfb07582afec1de0ebe7063829fa41ce0a7f7074839fb41d20e5f207503981c80c20517983afcc1cfba0db069ef83741b7fa0bd04efe82f416bfa0c105ee082f413b820bd05afe82f4177820bd05dfd82ec167760b3055fd82fc1777e0bb059f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ab046de82aeac14bd60af055f282d414b6a0a5042f282a414b520a5042da82a414bbe0bf04fef827c11f7e09f047df827c12f3e097047df828413f4209f047d0827c12fba0a104ed0827412bb40ba04f027012408adb05ddd827f3412208d9104682171c14e087c704b821e9c12e087,0x84c082a080807e607c407a20780075e073c071a06f806d606b4069206700627061205fd05db05b90597057505530531050f04ed04cb04a904870465044303fa03e503d003bb03a60391037c03670352033d031b02f902d702b502930271024f022d020b01e901c701a501830161013f011d00d400bf00aa00880066004400220000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x10007c83c41d80cd06482c00e16007002000c205c02b81540a004ff0054024010007103601400920300148098040011f00570240100071036014009e0300178098040011ec06e033c19a0c40460133500fa06102e80e803c0060025801c008003e81840ae0550280083de07f038fa03081780b805a82881320920450218069e80bc05c02d413208501a5c415009003401400520260100044011b00d0064831811007103480a6c00e004001f40c20550280124041e80d505e02e016a08501a6483081440920488228113e00e004001fc0e206c030817009e0300105801c008003f81840ae0500248083b819e0c205f02d41600af052828812408a01767830815e0a2049023c114084f907883b81d80d906802c00e1a00cf06102c01440a00490244114088008610288124091046822810dda0a00488238110010f405c02d412808d01a6102a41440920488228113b00cf064831c1840b805b02d414409e04c824811401800b78024010007103601400920290100044019fa0f907a83a81cc0c20517c835c1840b805a82881400990490228110018f907a83a81cc0c205a828a000ff07c839c1bc0cf05f01fa000c105e02e015e04001fc001fe0fa07b033c17c07ef207883bc1c80c2057828a000fd07b83d01e60b805a81f0069dc0be057829811c02ec2053828812408f0450213981ac0ce063830810c057027d802bc140099048823010e010b003800fa07103081780a004d0105801c008003e81840bc0500268083d01700b50590250069840a204c824812208a044d301d00d8064831811006c02e01540a004d0240033c01d00e006c03381920c604802200a0048c906102881320920450226000f907a03a01920b804c81e3d81bc0d806b833c1840b5051028413209504902280adec0de06c035c19e096043815b601ae0c205c02d41440a004c824812208a00c6c035c1840b805a82881400990490228110018b0038010006102e01540a002000ccd016807401c00d4064014ff07e83ec13c09c049022ae00f004001fc0e206b02800c2c00e004001840bc055028008220090030814006001900880300110007883b01a00cf05802bc0e110048013c09a02f0100046000c105f02d4152040f306982cfec1ee0f3f707a83cff41da0cd,0x19c1195d18ec184817a4174e16eb167a165715cd157714f91496142513cf137912ef127e11e711841121109710410ff80faf0f590e9b0e110dbb0d240cce0c6a0c130bbc0b660af50aac0a5609f30990091f08ae0865080f076a06e0068a062605750512047b03e40373031c02c6026201fe018d012900d200880066004400220000) else (0x4001f20e706c035c1920b803c5801c008003e81840aa0500100067e41b80d5064831012807502a7883701aa0cd0648230099e20ec074033c1600af0380147a183c80e5f20f106082f01700a00207e83cc1780b705a82a4069d00b80548298110028d806b83541840b8051028013209204502200310007c83d81d00c906082640f14c06601b00b804d0248110023d40ba05702ac14408aff07e83c41d00b005781c3e41b00d706102d41440a004c824812208a00c7403081700af054828812408a04400a34019e0af0488230110010e004802000fe06102c014009e0300178080022008fd07883a01a00c105801c3341920b50520264110085c906102a41440920450227a01840b805b82c01520a204902281100288802400d205001800a404a020008c001fa0fa07a03700f9fa0f407403941880a40324a015006801a80c00520190046c02d414009904b0220031f20f105a82a414c088c105a82a414c08801470030010006102e01600a004101e00e0060020a0030010004101f00e0041fa0f906082f81780b805802833815c097047822810c04f017fe83e41820b80580280081fe0f907a03c41d00b805b81e2980cc03601700a004d02200f7c01c008003f81c40d806102e01600ae05001800bfd01820b805a82c8148094ea05982b81560a204500abc01d60e906402a00d10007e83e81f20ec05e02d40f9ae0c9053026411c088043c001fe0c105e02e015e040f905e02e81700b605a829014409404900d00650007f83e41ce0d806482e00f14806401a00ae0500248110011f80e406e029f907b03d01e20d805c01e2e008003f81f40e205002781240537c07e02000fa07a03a0173c01c008003e81c40dc06102f01600aa0500185f01f808003e81e80d805501e7702f815e0a6044821c05d6007002000fa06102f01540a0049c205482881320920450227c01c007d03881840aa05002480a4041dc0c705f02bc10e02ef007002000fe07103601840b005002780c0041e80d506102f81780b805a82c015e0a204b825012408a01a00ba5209002800c00400110060023ec1e80bc05c02d816a0a40510248068032fb05b02cc14409201976033c19a0ca064823010a04cf906e03601aa0cd06482d4132054,0x196f190b189a183717e1177e1759170316ad166415cd1569150514bc146613cf135212fc1258120211ac115610cc105b10110fbb0f570f010eb80e6f0dd80d810d1e0cbb0c650c020b9e0afa0aa40a4e0a0509a1094b08f4085d07f907950768071206a1064a05b3054f04f90488043203b5036c02d5020a01a6011c00d300700000)) else (if page < 18 then (0x2000ff07e83d01aa0ba04f027012408a03e7e83d01e20e50648217fc1fa0fb07883bc1c80c20517f83f41f60e6072030814540060018408203e01e00e0061fe0f907b83a81c80c20517c83c81d40e90648308145ae0b8050026412808800c6102dc1600af054828814009904902441140880140043fc1e40f107783901840a2d806b82e016e0a004c82200310007f83041780b705802801336e0b005782a414809904400a3fc1fa0f4076037017807cfa07703b01d60db06782a80d5a701780a7c81d40e606a832418a0c20517e83ec1cc0e406d8308145d80c505e02c0154085e806a83401920c60440123fc1fa0f106a82f013c09c04902280f9fe0fd07a03c417809e04e024811407cc105e02dc16a0af0500103e41780b505482500fa07502ac001fe0f906082f016e0a00206082e40f20398782a80d403a01700ac04400a9a83c80f407603a01cc0a4032a083c80f407603a01cc0a40329b83c80f407603a01cc0a4032b883a80f406e03601ac09402ab883980ec06e034019c08c0269a81b007803001500900197103600f006002a01200338183a81cc0e403501980c9d08e060e607201980c9e00e003f81c40d806102e01600a004f0185f81fc08003f81e80dc05e01bca015006802480e006a029008c001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c188ce064031c1840a7043013c093cb0278136980cc03601700aa04d0248047e41e20cd0648304160070d506483141840a2049022810df20f106082f01400990206783081600a2050024812208c0450220021f20e806783341920c2051026412408a0245541c008003081700b00500106a8334152094046022010a004e806c03401920c4061028812408a0420122000ff06082f015e0a00207702c015e0a6052823805df20c905a82c01520880147c83c41aa0cd06482200916007002000c205c0280124082019f1064828012208c04400431c1840a204b8248114084940440150090034014007003001480800220088802400a00300128080022008e805c02dc15e0a905200a2000f907883341920b00386802c0140091046021c0217c07c83d41aa08003e81b00b803c,0x19ca193f18f61893183d17d91783172d16d7162615d0156d150914a6145013ed13ca1367131112c8127211f51178112210bf105b102c0fc80f640f000e9c0e380dd40d7d0d260ccd0c810bf70b930b2f094408e108be085a080407a1074b06c1063705d3057004e6048f043903e3038d031c02c6027001d80174011e00c700710000) else (0x3fc1f20de06b832413208702b7c83601aa0c205b82881400990490228110018e806a833c1920a204c824812208a0440122f810007e03e41ec0e806c035410007d0360170078035f207883b41cc0c20517c835c17c0b805b8298132036f407983601aa0c405982500a92e05701fc0ce03e01800bc05200ef907a02f016a09904280d3e41b00d505a828013208800c6c03401840b8058028814009904902441140180087883bc0fe06f9402a00d003d01c00a4011700b00548298110028012e7831815e0a604b022010fe20e806b833c1920990440123601aa0c105a828013208800c7402e016a0b00548298111d00d806803241840a2050024812208d0450220090010d505202641180880428117601aa0b5054826412c08800c6c035416e0b504c822010e018a603300fa061027813408800cd706482dc14c08e044021ef80f506a82d410007d03c81b00b803cd506482d4122088042ea82f01700b505902900696c0ae014809c027fe0ee05802bc1540a602080fc06f0007f83681820bc05802701320920450103681820bf057827012408acd06482d4132088042fe83b016a0b0055023010bd00d706803241320880438123a01b00cd06483081600a204902441140880240042c00e004001840b80580278083e41b00b5050026411008500c4001fe0fa074839c1bc07efd07d83bc1cc0e406102ec145fa0f905a826410a034ff07e83c419e0910387e83ec1f20f107483081760a2f907903c41d40e9061028be41e20b805802a41480880146202d41320910440217c41a00cf05f02bc12208801700435c19e0a604b02441100878003f41f20ec06a82fc17809e04e024811407cf906c035416a09904b0220031fe0fd07c83d01d80bc04f027012408a03e5801c008003f81840ae0550268083fc1fa0f907b83b41840a2b0038010007f03c81840ae04d0107602f016a0b0055024410bd00d706a83401920880438123d81bc0d806b834816e09902b53819c06e02f013c09a0460075801c008003f81840b805802b8083fc1fa0f107783981c80c205a82880f96007001840ae0550278134041ec0de06b832413208702b4b815c03e01800bc04c0250076202d412809104402173c1920c205802881400920488228110010,0x1992192f1898180e175c171316b0164d15dc15861523147f145013f913a3134d12ea128712311180112a10c7106410000faa0f2c0ee30e8d0e510de10d560d000cb70c610bfe0b5a0af60a930a3c09d90990094708e4088e082b07e20772071c068406210597052604d0045f040903a6034302df026e01f1018d013700d3008a0000))) else (if page < 21 then (if page < 20 then (0x19e0c20580288140092048823c11408800868030815e0a2050024812208a0440043d81bc0d806b83081700a2050026412c09204501580310006082f81700a00206082f816a0b005002640817c07e02000fa079036017006bfe0fd07c83d81d00d806a81e35c1920c205c02d41440a004c8248114018fd07c83d01d80dc06081f25c0ae038813c07c03001780a8023b00a004c825811004101c80a7e41920b7050026411008700c6c03401920c404401c40d2029b002000fe06102e015c0aa0500104400c2050027810406002f0088030011f20f106803241880990440122000fd07c83d01b80d806102f01700a905101f00f10007f83f41e20e8068033c1617c0a603f019807e03a01b00b804e02200f001b801800a104c0240041c009003e81e40c205802801340600200088022c00e003e81e40c205802801340416007002000fa06102c014009a020c005082440820218003fc1ec0ee06d82f80fd0007c830416e0b00578280081fe0f907a03c41d00c105b81e3e41920c205e82e01520a204902280510006082f81700b00308084023c0c0e4071037819009f0007c83c41d80c904881c2000f1076039c1a00b00387c83c81d40e906102a4145e40f107503a41840a90515801c008003e81840ae055028013fb81bc0cf066831811c04ebe03f010007d03601840aa035b803c00fa07103401840a0030ff07e83041780b805781036018a0b8050026410a018b803c010007103701a00a160091047023011006101080678181c80d40660327f83e41e20e806c035c1700788003f41e80ec06d82f00f90006082f01700b004c8184042011d5066830417809d04cc40120050010004401c008b003800fa06102f01600a0020f906e03541880b504c8152d81660ae055828812408a01900aa701320800380120030010ff07883041780b805b82c00810007f83041780b805b82c00818009c0380120030010be03e41ea0b504001f40d805c01e7f83e41e20e806c02e016e0788003fc1f20f707903c41d00e406102c0144070f907b83c41de0e406102dc15e0a2fc05a02000fa074036017007803801a80900290007c83a01b00d505c01f40ea035f10668280122088008714192085bd03fc13c09c04902280fc07b03901a80b403a,0x19a5191b189e17ed17a3174d16e9168615fc15a6153514d2146f140c139b131d12ba121511b1111a10d1103a0fc90f580f1c0ec50e610dfe0d810d1d0cd10c7a0c230bcd0b770b060ab00a4c09e80992093c08e50882084307e00789071806cf0678061405be054e04f80495043103e803770314027c020c0175010400bb00980000) else (0xe805c02bc1520a4044021f341920c205a82881320920450216000fd07c83d81aa0b804c81e2000ff07e83e41cc0dc06102f014407c8802400c204d0180080022008c005a010407c03801a80c805202000a5c02bc1520a4044021c051b00d505c02d41600a905202641100870140063e41920c205782a41440990490228051fe0fb07a83981c80c205102781380920456a83341520940440217fc1f40ec075836c19e0aafd07903b41cc0c20517e83d41e40ed07303081450007f83e81ec0de05781fba01700af0548298148088d805a82a413209604402140314c07803300fa06102681100230007e83e81f20e606e03081780a203e6c03081780b805b82d41520a7051026412408a01a0062800c0040010406a0300148082800c004001fc0820370148083d81bc0d806b835418a0b804c825811005600c5301e00cc03e81840a004d0220033a01840b8054828814009204882281100280087403601aa0cd0648244110048b0038010007d03081780aa02000cdb82d415e0a904400a22009002681240600200088022dc16a0b00548298110028f605f02e016e0a904c821c06d9e0cd06102a41440a00490244114087f406e03601aa0cd05a82140a9e80dc06c03541920b504281530814e0a204b8248114084a0030010006102080f807801197044015c090037014007c030017808002200eec06e035419e0cd04602140991004801840920410180044018008f906e035c1aa0c405a82500a9f40ee07603ac19e0cd05dfc83cc1b80d706a83100a9dc0be05b82c015e09104380bbe81dc0eb06502f6fc0fe04001fc0ec071030813c07dfc0f004001fc0ec071036018409e03e0184001fe0c105e02bc132040e806c035c1aa0d006483081440990490228091fa0f106082f81400408003c41dc0ec06482c00e1ae0d505c02dc14009904a0063fc1e20c105b8280132040e0607d03901b40cdc0c0fa075035019806bf20dc06a83081700b505102801320920450150031ec0d706a830817c0b805b8288140099049022806c018ff06082d41600a004c8103041780b705802bc1400990207e837419a0ba04f02481150007f830416e0a004c8103f41f20c10580280132040cf06682c0140091044021f5419a0a404c8230110085e005082440c2021,0x19dc1986191618b2183417d0175316fd166615e9155f151614c01477142113ca1374131112ad122f117e111a10b6101f0fae0f170eb40e430dfa0d960d400cdd0c600bfd0b9a0b440ae00a4809e50974091108bb0865080207c6075506cb067405dd0594053d04da0484044503f9035502a4024e01eb0195013e00e80092003c0000)) else (if page < 22 then (0xe0617007801fc09a04902080a6200d0058028011808802800c00400110060023c01800a804001c40d005002080e00600290100022f80fc03e81c40c205501afe83e41d00d806082d40f1f20d505e02e016a08501a6a832416e0b504c822010e018c105b82d416009f04c8103341920c2054828812809204502162009003881340400110046c02e014009904a021c031f20f607403601aa0b705a81e3d01b80db06c035c1aa0c402a7e83e41d80c105a82c013c09c04381f0081920b0048823811808803881840a350098034016006a03001480800320140044001fa0f907a83981c80dc06102f014409e04e024811407cb803c0100071034014006000d8003e41e80f106a8324170078cc04801b00b8050026811006002000880300116007001f40e206102a8140040019d806783341920c4044021c0910007e83e41d80d506082f01700b004f027012408a03e0103dc1e80e006a82fc1780b805b82d414209804800d0041f20d806a831c16a099044021c0310007e83e81f20ec05a81f3f41f20f407403701820b005482200f8028b803c0100071036014009e02f9a02d00e803c01b80d4048014f906b82dc1320940440062e0140078030010007103401400820380180082f41700b005482981100288883c018008003881a00c205002080f80235c071028013c07c03001780980400110060022000fd07a035419a0bc03e5801e00e006a83341900c4052824010006102c0140098020f907402d41600a904380a2000f907a03a01b00b703c6002a0120080034014008203801800a404001100450018007d03081040700300106c035419a0c90630244110048ff07e83e41d00d806b83540f15e0a004c82441180870084001f20f406c035c16e09903c4a015006801b80c00520240047f83f41f20ec07303901840b505101f3e41ec0f40740360182078f907b03a01b00d506082d40f1fe0f906c035c19e0c604b015bf41f20f407403601820b503c7c83cc1b00d706a831812c056eb067833419208c0428132000fd07c83b017e0bc05a827813809204501f2000fd07d83d01d80bf05e027813809204501f2000ff07e83341820bf05e027813809204501f2c00e004001e40c20570278080023e80c105a82a41280348003e41ec0d806a830416a078d506682f016a0a004ef003000fa06102c01540a004101c00c0041c00c004001840b805702801040780380180083541700a004c8258110018d8060826412c0940440063fc1fa0fa07a03b018207c,0x1c5c1bf61b5e1aba1a631a0d19b7195418fe188e183717e1177e171b16911621159714d8147414101379130812a511e6113510c5106e0fe40f800f1c0ec60e2e0dd80d4d0cb60c5f0ba00b4a0af30a4f09eb0988092508cf086b0807078a073406d1066e060b05a8055204ba0422038a031902d0026c02230199010200ac00560000) else (0x2aa0b403a00f006a0320120052e00f003e81a00c2050018004fe41d00b005482981480990447402c014c0a404400a00270007603a01a00b0038004fe41ee0d70600200052020009d001800b604001fc082029010004e000f9076037017807c03a804e3009802c0104052020009f302d815c0a7051021805e013fd07d827813809204501f8027c00d404001840b004d0248080027c00d406802c014009104402000fe06102c0124026010b705a82c0110087014004fd817c0b705a829812c036b8034419209103c81040520139a02e01680b0054829811004101c004fe410804800980400134008083e418008003081040700370148080027ec0de06c031812c056009cd816c04101c00bc052013b805801f20e006c030016a0880438120082030010804c02170078033010007103401840600138c03e41b20c90308104070013b803c0100071034018409a030a003f41f20e9064830016e08002080e0068030017808002740068030011008003f8104078038018004c021fa0fb07c83a419209e04e004fe41920910408184082013f907b03d01b00c905c01c40d2029ab03e41ee0b70308160027fa0f4073039016e0b5059827813808703e0130027920b0048823011008703881840a2013aa03e41ea0b503081600277e0b702080fff41f20ec07303901840b505101f80f8013f907503981c80bc05c02dc148034009fb03781920990438158027f20f007003601920b704b021c100071034015409a030010004fe41920c1044021c08203900c004c021e00b604001c40d8050027810407002f014804f8013008002a814009a03801000640270107c83040fc013f906a83341920c604882200916007c838018c0b704381fc0fa0710268080032013fd07c83d40a8013f907803241700a004401c40800380148064026010004fc83c41820a1044021c0e204801c00640260108003e41d80bf05e02d413c09c03e004e6c0ff07c82d816a0b002000e0052013f9078032416a0a004401c408003000c804c020009cd06482c01400910440042e010007802d81680b005702800e206102781340800380180098048013f907802d01500a0044021c0e2068030813c09a04001c00dc06a030014804c021f20f005b02d0142088042012008003801a80c00320130087802d00fa07103401840a003801a80c0048013b803c00fe071036018409e030f907803801b00d606082d014209e04e02600e204f01c00dc06a0300148080032013f906c832416c0b4050822010e07102000e006a0190098043e41e20b605a02a0110087038812008003801a80c00320130087c83801b20c904c013c09a0380100064027f20c104402100e004800980423410a04c00350018006102080f806a029,0x1efe1e9a1e361dd31d7d1d261cc31c521bee1b971b341ad11a6119b0195a190418a0182217d9174116eb169415d515641500149c13dd134512e2128c121c11c5112110a4104d101e0f940f170ec10df60d790ce20c650c280bc50b200ae40a33099c091e08a007fc07a606c005c10503046c040802fc023e017300e9008600570000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x4600f206101c00a404001900980463005801c00a404001900b0050023b00b805b82d414009904400600270005a82c0140099020004e6c0b6054829c0ec038009e803081600a2050024812208a0440138026010c905a82641220850308174027a80b403c81700b0038009fc8360140099044010407202900c004e6c0f906c02d414009904401fc08203800c004eb80fe071037804f300fa06102e804ffc1fa0fb04f026412a0920450217f80e206f017804ee00f003c81c40d806102800c0053d00b8058025c110028009d402400d005802800e006002901000640277007802000e206802800f406156064831c10e06102c004ee00f907482a40d80610248104060013f0054826011208003601a00c2049009d0018007d030810407c0300104d016807902a80e00277008803c012008003881a00a003001000440115406a01f40c205802a814808803a00f005000c004c2051024812208a04481c40c2051009c0014007903480a40260108003e41820b505802800816809803e80a40400130046002600fa06101800a40400130044641e007f03881b00c204f0185c41f20c005c02a4132087040018409203c01b00c0040013ab03e41700b7054826410e061024810407e036009d581f20f705b8184092013ab03e41ee0b704c82501100610248060027ac06102c8124027d2069009fc83c41d209804801a00c20380180080027aa0c906102d414409904902301140880434a015006801a80c0032013008cc02400c204901c00c002600c8c018409203801000640260119a02d0070013006f483701aa0d004601840b204c00c804e20090030813405202000c804e680b401c00c4027d00d806a83401920880428122500a803c812406a0300148066000e806c035419a0b404c0184052020009d201aa0cd06403140d005802801240111802c012407002000c804c0231004801840920410148044019e009803401840b004d02080a40400138c83c0100071034018409a030d404c01d00c205c0148080027b80cd05a02600b005501480800277007802000fe071034014005fd20d406403141080139b02fc16c07f03b00e006e03200b4641e007d03401840a0030009da02a00d0049020804c0230007a037019a0b503e004e680b403a01b40780350190052000f907403601800b805a81e00c205801800a4040013,0x1a9f1a2e19bd194d18f6189f180817a5174f16d2163a15fe15c21552151614a5144f13c51361130a128c120f11ab116110c910240fa70f500ef90ea30e330dcf0d100c6b0c140b890b4d0b2b0aa10a1709b3095008ec08af083207ce0791072e06ca063f05c1055d04f9047c041803b5034502e10298022701c3016d011600b20000) else (0x3c41920c2057828814009204882281100109b03e41ee0d705b02a414e038009c6016a0980308120070029010006402c014009c6016a09804401840900380148080032013f907b82dc0ac013c906102c01440a0049022811004e0098043241840b00510280124091045022009c0130087e83c41800b505802600f00610240104032013f906482d4160028009c4019809003080a4040019009ff83e41e80f107402dc16a0788003e41d40d8064830816e0b505101e3500c205900c804ff41ba06102ef402e01600a90520104062013f105802801220880308144092013fe04081840820138c83e41ee0b70308160027e00e004001c40d006102c015409a0300106482e016e0990408184082013f006001840920410148064027700b005581d00d806482e016a091044021c1000780308134090030010006402756064831c10e06100c804ffc1f20e6072033416a07c009d001b00c906002e016a078030810407003701a00a4040013c005b010407003501780a4040013fe03b80fc06e013b803e41e00e804c82000e20680308140090030017804fe41d00cd0648308144099049022809c048009c6012006102480e0040019009cd81520a704380f8070013ff05f810407e013b505482200fe04101f80a0027800b6040010407c0380130080027520a701b809c027fa0d505a82a4132034d40308164092013b882b812006e028013c06002f01300800234007e83e41780b8058028010004101e00e0060020fc06a02000fa06c03081600aa03c01a804f601aa0b8058028013202800c004c0215406a018409a049009fe035010007403601840b003c009df01f807f03e81d00d806102e00f25009904481a009203801a80a40277007801f40d006102480a40270007c83a01b00d505c02dc16807803081240480139a03e41ea0d505a00900270006c03541700b705a02cc140078020004fdc17e0b60598288124032d805f82e016e0b30500264128018aa03500fa07903081600271004801b40c204902080a4023a80c803401840b0050026804c011e40bf059825c0271803081240820380148064027180308124070029010006402c0149403e41b00d505e02d4140099034012407003401800a40270007882d4140099020004e800c003e818407003000980470814409904902281120130087c83601840b7051028013209204502200a8018009cd02000b805a02c01400380148090027fe0fd07c83dc1e80e606102f014409e04e024811407c,0x1c2a1ba01b2f1a971a0c19d0194618af181817cf176b1708168a164e161f15bc154c151014b9142f13cc13691269121211af10f0108010440f920efb0e970e400e040da10d310cf50cac0c700be50b400ab60a3909ef097f090e089d08390794073d06b2065c05ec0595053104c10485042103b002f1029a023601d3012f00b10000)) else (if page < 26 then (0x7403081700a9051024811408801700a0027a20c905a82640f007102b804ffc1f20f7073039016a07c009ff01840be057009dc01f20f0074832410007103601400277007803a41000710308134060013f406c030417007803b815c06e013ff07c83981c80b503e01300277008083fc1e80f006c02e00f007103081400600138003601920c105c02d413c09c04081e00e2061009fc83981c80cd05a81f80f8013a603c01d00d806a83301920c604401f40c204800980466c0b603b00e4052013f004801c40d0050027813405e020008c001d00e006a02f016a0a104c81f40f0071030815c0aa05001480800260118003e41d00d505a82640f100074038016a0a104c82000fa07802b8140040019009c001f20b50580184042019009c401980900388080026008e805c02d416004900c804c013f20f1068832416a0b004c01840b00138003d81e20e806082d41320780388104027d00b50580264050013f907a82d40e206102b81040270007b03c41d00c105c02d40f007103081040273607f83e41ee0ee05c02d816a0b00578104068029009f8834416c0b404c81f80f007603880e00520138003fc1f20ee06082d81680b005002640ec038014804fa016e0b004c80a0027a00b00500244110071037804c021700668280132091044021c1000710340140026010c005082440f206101c0080027e00e004001e40e206c03081700b005001800a40416e0b5048822010e028009dc01e00cd048821c10007f03781a00c205f009cd81700b0054829011008702080e0050013b5058026411007903481240278007903080640273605c029c1480880438104070028009cd81520a7043810407002f009e001e40c202900c804fc2013f4804fe41080480148064026009a8053828810e029013e001e00c205802080640276008003d016a08003e01840b005502800800320138003f41e80b503e01840ba04c009c001fe0fd07c83981840bc05101f00c205dd4050826012a084009dc02c01560a003541800b8048822010e078030812008203801480640270007e83dc1e80ba05c02d816a0b305102480f80340197c83001600a9048018408203801400640273407402e01680b0054822007803801a80c8050014e805c02c01520880140097c01c007d03881a00c205502800c0040019c00308104062019009f882c00c20590140064026010f905a82c0090028009e002800c204100c804e6c0f407883a01b00d7064829011007802080e0050013a00300132088030810407003501800a0040013c005a018408202900c804f0016a0a00308104032013,0x1d631cd91c761c131bd71b591ae81a781a15197018cb186817b6176c16ef15fc15a514f3148f143813d5135812cd12841221118910d710400f8e0f450ed50e300dcd0d290cd30c3b0bb00b4d0b110a930a2f09e609d009ba0964091b08c5082007af072406db05f5054304b9041403be033402eb0288023f01f6014400ac00560000) else (0x1a80c003e81e40c205801c00c0026011d805b82d41400990440060027ec0de06c035c1840b805b828814009904902280ac0189b81a00700300148098048008e28354193800b40400104060029010004e680b402080a4027f20f107403601700b703f01e00275608083e41ee0e806c03401920c005e026410007602f00d0052020009f0303f81f40f60660325c01e00d8064828010007103701400600290098042ac0f907b82dc0c2055009eb01840b2055009ec02e016e0b504c82200c2041010804ffc1f40ec075836c15404e009d001f20c90600264100078030810407003701800a4040013c005b020008203801800bc052020009fc83d01840bc05a82881320920450218069a80790308164027f20f705b82000f20610280080027f20f706b02dc10006102a8140040013f00660300100071034018408203501800a4040013c905b826410e07f03881bc027f20f506001c40c204101c00c0052020009fc83dc16e08003081600ae050010004ec00e004001fc0c205802b8140041f20f506002f81700b504b02540e206102080d8052020009fc82f016e09904402140e206102080d0030013ff07e8324082039014804e6c0b603f81e4082038009f0303c81d40d406601ac6013005802480e0052013f605c02dc15e09904381fc08203f01b70303901c40da066ddc0139b02d80fe07602080e0027fe0f907903c41d20e605b02c015e04101f80b80272807c83d01b00d505e028013209404481a0082034009cd016806d01c004e680f905c82640820139a03e41b80c103e01b4078038009d5813209704381fc0bc049009dc01e008003f81a00c204f009dc01a20cd04882000fe068030804ffc1f20c105f02d4160099048db82d415e088014004ee015607c83d01d20d805c02dc14209904881f40920380148080027ec0be05c02dc15e09904380da000fe07e83d01b00c005a82640f8078038804ee00f005702000fe07103601a0060013ab03580ec05e024804e6807401e00e006a0320148052800f906c030013208804000f8078030014804fc01d20e606402d414a068b003f41ba08003f81840b0057028004fc01800ae04001c40dc05002080f805e0260107c83541780b50520264069f20d505a82c8132034a0030010004101e00dc0600208003fc1b00b504c81f00f0040009ed03041740a104c82481150005a82640e2031009fc837019a0b504c815008a013b803c017008804001c40d805002780c0050013,0x1bf51b781b151a641a0019dd197a193d18cd17e7179b16f6169f166315e6158314c4144713bd13811311129411f0118d1103108610150f570ec00e6a0e130dc70d700cf30cb40c9c0c450ba10aef0ab20a6809f70993092f08be085b0812073906d6063e05c005760512047a042403a6030f02b90270020c019b014500fb00980000))) else (if page < 29 then (if page < 28 then (0x8c02600f2049014804e6c0fe05f82d80f2038009cd817e0b603f81e4070013e806082d41600a904400a30016c08003f81e40820380148080027100660240092030010004c022008f006002401000680248104070029010004c023d00b8044020008203801b80d4060028010004ee00f004001c80d006602480c0026011c105f82dc05c013e806c02e014009904400a0030013a10208084027340548294082038009d8804e6810007c83b01b80bc05a01f00780320120050027a808003e81d00c205002480800270007c83d01d00b804c81e00b31905a02400a003801800800260110045c01e008003881b809a030008cd01f20f505a00e0048013b884001d00d805c02dc16807803080900277e0b004d02000fe07483801aa0c905e02e016e0b404f027013208003c01b80a0024010004eac13408003a01b00b805b82d00f0061012004e000e806c02e016c0b403c00e005e029009f802d0150080034014007003001480980277009a03c016808003881a00a0038018004e500a8038812407003001480900337c07e02000f407102a80f0027680a803881240820290098047fc1dc0be05300b8026011007ff83f41f20f507782bc0275608803a01b00b504c82400e206102400a4032013ff07c83a01b00c105c02dc0f1e20e807003601800b705a81e00a004901800bc040013e807003601800b705a82000fa078028012407c030010004fe41ee07701b804e6c0f907b82d807002f014804e6c0f705b01fc082038009f4036016a0a004c81e00e204800c004f8185c01e008003f81c80e206603201400619c02f009804401f600aa04001c00c906082dc16a09904001f80f005000980466c0b603b00a404c013fd078037410007f03701a00c205802b81400275408003d81b00c105a81f40f0061024804e000fd07a03741b00b805b82641000780308140092013aa03500e805c024804f5819006802f01600a0049023004c0117105702400dc05001f00c005e0110070022601200710268104052013ab03580c20580278124027ec0b705a829812c04101f80da800f606002dc16a0a604b02000c204101b004401b2907802d00f206102800c0052013b804d01e00b403c81c40c205001c00c0052013a804801e40d006102c014006002900c804fc01a807d03c81a00c205802800c00276007603801aa0cf04602000fa06102f01600a0045009dc02500f005402000e206802800e00600290046d030417e0b704e0248115e00c005402000e2068030814009204101c00c0052011f006a02000d00610268124060013e006a03241800b705a828413209002b0080030013c9063815c08e013,0x1df81dae1d571d001caa1c2d1bbc1b251a8e1a1019d41964193518eb18d6183117c1175d16df167b16241599147213da134f12c5123a11c911651102109f10490fa40f410e900dd20d960d320cdb0c5e0bd10b950ad60a8c09f5096a08b8086e07f10766071006b9065605b1054004a8041e03a102ef02570201015000e0003c0000) else (0x4d41520a7043810407002f009ff83c41bc0cf066831811c04e980480140070030010004c018008f907883401820a004c81000260109403e41e20e901a80c005201900980226c0c105f82d80ae03e01c00a40271906002d0100038010004e3009802480e0040019009fc83c416a09102080c4027fe0f907b83c41d20e605b02c015e04101f80b80270007883a01700b404c0200082038014004c023f20bf05e02e016c0b50520250072019009cd82000c105f82f01700b6054829c080038009eb033819007f03401600260110044d81fe0c105f82d8070029009c001f20f7078830416c0b40500264082029009fb83d01700b705a82bc14e09901a004e820d603b0178092013ee05b82c015e0aa05301fc08203ff9074030013208001b80c00500138003e41e20d806002e016c0a804001fc060029010004c0110007f83e41e20e806c03081700b505802880f0070ec06e032818808c026004fe41920b805b80a00273408003e41ec0d805c02d00f003c01a80c8048014009d581f20b804c81fc08203f01b00a00270007f83e81ec0be03f0138027820bf05781f8027e40bf05b02cc1440920195c417c0b705502a012006802800b80520200098044011f20e806c03541700b705a826411007801a0063e41d00d806a82e016e0b505002640f003400c5c01fa0f0060828010006f036014009e040009cd81fc0f706082fc16c0af01c00dc064016009f402e0168098028012408203801800a00260119b02fc16c07f03b00e0064016009fc83dc1e80d806082e00f007701b804e6c0f907b835c082038009c4012005001e80c00400110045c01f20f006002d010006c02480e0026011f906002d41000710348124070013e806102e01600a9052028812409104500a34019e091046022005c0130087c83a016a0a0014004c021f20f503a804ea414e07f02080fc027f20e806002d013208001c00c0050013f906c032414009904400a0030013f905a81e40e2069009ff83e41e80bc053027813808e03e00b80273608002fc1780b805781e4080038009ec035416e0a90500060027e00b404001f40f206802800e0060013ff05802bc14c0a0048823811002e00862030816a0a204c824812208a044021b601700b5053828013208800c004f5419a0c20548288128092045022010dae0d505c02dc16a0990440063b81cc0be05b02a815002e014804e3c026011007d041e00c905b826410007f0340140070030009dc022009004001c40dc06802800c00400110044a02000e806082c014009904401a009204001c00d40520119804882240f206801800a4048013,0x1d931d2f1ccc1c5c1bec1b6e1afd1aa61a4f19f9195518bd1833179b172b16c7162f15b2156814f8148813c9132412ce128511d3115510f110b5105f0fad0f160e7f0de70d4f0cb80c470bca0b730b0f0a840a14098a092708d108a2085907dc076c07230699061b05c5054804cb044e03de036102fe028e025f01c7012f00700000)) else (if page < 30 then (0x1f00d403e81d80d0058009cd81fe0c105f82d816a08801f00e0027fe0f106783341820b00387f83c41d80cf0668304160070d706a82e0132094044021c031aa0b504a022010a04c009dc028013208803c8164027aa0b5054822010a04c009e002000fa0580280134070030010004e000ff07e83d81dc0e6072030817c0a203f6b01fc0f20580280080027ec0ec06c035c1aa0be05c02d413c09c04b02240ac04c01b004f5010007d03c8140092020009df82c00fe07002000fe07d03b01d40c205e02c014007de20cf0500220026010f105002200e004801c0060026010f106482e0148028009fc03c0027aa0cd06102d41520a20490228110086d506682d4152088042f6037019e0cd042813008a006b003d81e00d506082e016e09904402000fe06c02c0158030013008d501a807403081600aa0520268052900c803401600880290098047580fe06102f804ffc1820bc05c02c0140040ff05e02e0132040010804c0237007f83c016809903c814008003801800a40276007e83d01ae0d505c02dc15209904282000f20200098044013fe0f406a82e013207c020004f5c1aa0c105c026411002100980466c12807f83f413206802000e0060029012004e6c0b603f81d80de05f01c00dc064016ff06682d413207c020004e000ff07e83341820bc05c02c014209904902280f8040f606f036019e0c105a82841320960440158030013ff07e83041780b805b82c008128078026412008904001a007003001480800276e0b504c82200f2059009dc41fa0b805a026412208002080e0060028010004e000ff07d03d817c07e03881bc0277009a83c00fe079037814007e035018004f4412204e026004fc015009004001c40d0061024810407002901000440192807802a012008003881a009203801800a4040011f004c82240f204101c00a4027fa0f006002dc16a0a104c81e408203801480800273605b01e40ce029009ff830417e0b605402000d004101c00c0052020009f8030016c0b5054028413207902080a4027e00c004c822410006802080e0052013ab035819c06102c0124027820a104c804c021c2013b404c02400a0038018008003201600a004c01135080030417e0bc05c02d81520a702000e00270007f83e41b00c906082d40f8078009c001fe0f907a03981c80d805c02d40f8078009cd01680980480140070030010004c0110007e83e41ec0e806082d40f13608003fc1820b805b02c014004001c00a40270007f83e41e20e806c02d4132078038004fe41e209902080e0050013e806102e01520a5051024811408802080e0050013,0x1d851d2f1cb11c5b1bf81b951b3f1ae91a931a16198b1935186a18071755170c169c1653163115b4156b1508142f13be135a131e12c8126511cd1101109e102e0f960f180ec20e100d6c0d090c710c1b0b760b050a7a0a3e098d08e8088507e1079706f3066905ec05950559054404ad0415039702ff0281021d018500fa00a40000) else (0xf807402800e0069028804c013f00b501c004fe00d0038009ea82d412208c0388144027920c20580288124091046022811008403881840a2013f802800e0027f00e805a80a0027f0013008ca015006801a80640260119b02d80fe07901c00bc0273608003a01820b605a8100070028009f4030416a088014004fe0132013f1061030414409904902280a20130085b01fc0f204101e00e0060020009c001fa0fa07602f017409e04001f00b0049010004f5419a0c205202881320920460228110086db05f82e016e0ae04f026412008803c8164026011fc05a01e409a038009fe83c41820be05802640813608003041780b805b02c01520a702000e00272804c82240f20350098047fc1fa0fb060828413c099049022ac20d603b01780b0057029005bc41820990440144026010d404001e40e80580280134040013f806082f01700b7040804fc41d00d7064826411004e024004e6e0d40660184092013,0xae40a810a520a2309cd091c08ed08b1088f083807e10763071a06f8067b060b056604dc043803ef0399030102aa023a01d60180011000ba004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1949 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<13843 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<13843 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<13843 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<13843 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<13843 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<13843 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<13843 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<13843 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<13843 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<13843 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<13843 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<13843 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<13843 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<13843 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<13843 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<13843 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<13843 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<13843 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<13843 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<13843 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<13843 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<13843 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<13843 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<13843 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<13843 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<13843 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<13843 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<13843 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<13843 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<13843 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 29, refAt (1920+i.val)<13843 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6NewBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6JoinedBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6OldBank, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1.c6NewBank, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1949) : refAt i<13843 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<13843, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1949) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<13843, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1949
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe950332819640c86067503258058c02be015900b38196c0cba065f033380366093e08a08003c020c1d2a066506f2819ec0cfa0007006c82edc04fe0e1f0333805fc196a039f03a88159c04a20cdd001a807ac13aa065d03bd810fc16ed017f8041803641c3e0667013f8001c1bca06590321819d40c96064701d181eac05b20cb7018283b84055e01f6806cc001c1d2a066501658020c1bca067b033e80364196a01b901cf81d4402fe0567066e807dc04a2003500f5804c413aa01dd032e807140ef60709021f821e40846065b01f6804a419b2000902508193204a30e950332832d401060617016c821ca02ff0083074a8199401b20cb501cf806e4000e0659033d819f40c86067503258199c04a2017f001a808d403d609b504ea81acc0d72065d0327819340e4a07cf053981bb41db201f680bfc094402fe0667074a8199401b201b90041837940cf6067d00228010c19ba0521071481ae416fa02350019837fc00160b1b032d4094602fe0e95033280364196a0751004180e7c0372000706f2819640c86067503258185c0c2607ab016c82fe4141e03df01288148c0a2a0615017f8343415ea032f03e880e0c0e8a06ed038e81ecc079500d9800383a540cca02cb0041819640ce20683033981a140c86067503258191c074607ab006c80b641de60305060c81fd403f201e7012883b8c0cbe01c7033180d0608e208628128c198404a20e95033280b2c01060de503338363c0dc2069b035e830ac140e06548182c11d412d902d9874a819940682033f0660403660c8e000700418036402fe02d900d38159c067e030500fb4001e1d2a066501658020c1bca067b033e81914000e0bb7013f8387c0cce0463065a80104073e056700fb813a40c4a003500f58065c03be09d5032e81dec110a0b77032d810d40cbe01cd06cd8188c0cd906258041809fc1d2a066503228010403ee0e1f0333832d40ace075105db8379419a60565035b80004040e073b04eb8196c0ffe065c8231c020c000e0e1f0333809fc176e0645074a8199405960de5032c8190c0cea064b032380e8c19a606b701038196c0f4a04770157807dc1126096d048f819740e2a0eef019d80422055f0083074a8199400920047032a81d4410e50007832283a540cca02cb0041819ec0cfa00d900bf8069c03ee04e90003832d4073e075102b380abc0cba04630392812840aca0035011a807ac03be04bb032f82a44039a066d03318188e08da04f50299412ee0ef60de5021a82ddc09ae06bf0370812ec0461056583098343a08c70645074a819940c9a06b706c840abe0c8a00d900bf8069c03ee0007004183a540cca0de504ea807a403d60ba70157407de1d2a06650165819c40d0606730342830640fea089e8003c020c0c8a017f016c8159c0ea2064701d18069c01b20e95033280b2c0cb20643033a8192c08ea02ff018280cd4000e033b01968042403ee0ef5037681c041092013304498196a0267064d035b8191c010601330189c0014116604a280fbc1d44010603a3074a819941bca062f03118275407ba0d0d00f8818ac1c36038303a283bf4079501098041811d409d2056701d18069c1d2a06650165819f40cea065d033b82754038606e500fb807ec02760109032d8127c07d2053302088356417b604630189404260cba06e5074a81994038602ff0041811d409d20de50321819d41156010904ce8115c0eba04890387818ec0c4e0f1303a283432000f0645016c81d440c8e017f00d3803641d2a066501658020c0cb20643033a8192c102607a503268196c0d6e000704eb8197402660f0f0251c01a408bf068f0687404ce010604e9032380e8c1d2a066500f6804cc03ba07e70129c071404a50305832380bfc01060475027481d4407460de5032c8190c0cea064b05e482bac0c420d5c816cc020c0c8e03a300bf8069c01b20e95033280b2c0caa06bb0361803dc1afe0845054483bbc026e04e900e2806ee04a6065c80d3c020c1d2a0665032c8190c0cea064b00dc806cc034e01ad00dd8191c0cb60663033080e8c05fe049f03d2813a4065a0ef7037680f9c08ae045f0208405fe01b20e95033280b2c01060de5033381afc0dc20b7d011a808fc04820247012580a9c1812039f03a8805fc1b1e0b3d04ea807740cba01c500e08094c17fe02af85cd8322a04a7008306f2819640c86067503258191c08ea0d030400828fc0cb60ed10376804a40c9a02d90392829c202ff0e95033280b2c010606590321819d40c9601b900d98069c035a01bb03238196c0cc6066103d2813a4123e030d0376825bc147a06270312827d201b30083074a819941bca06590321819d40c9600490023801040caa064701d382f240ea203df05078159c0a46052103368199c19a606bf037082f8c046e023d06fd82fec0f4a0f0f032d8303403660d8e8041c3a540cca0de5032c8190c0cea064b033483b741e420647065a806e41e56064501298233401a600d9006e8031c0ca2064d032981d441e5a072503e78128c1e0a0cbd032d81bb40e0e04cb002280cdc0106066b02b281de410e203dd03a1826f4075e076f078d4020e1d2a066507908191c1bca0edd0334832d41e56064501298233401b200d3032881d4401ba0f2d033a8192c0c860659032681f3c018e0653065e81bb40e0e04cb0022834940c9e099703368128c0cb60a4501a782edc1e0a072500dc819c40d060673034280c14088e015b00aa80bd40cba065f017381dec1db20743060c81fd41dfe069300fc805fc03c602b101578020a060b0e95033283c840c8e0de5076e819a4196a0f2b03228094c119a00d90069819440ea200dd0796819d40c960643032c819340f9e00c70329832f40dda07070265801140946065b0782806e41dce07e5076c80c140cba090304ea8070c0dca010900fb80a941072094e8265c0f5c099602f08129c3cac0c8a0669074a819941e42064700dc832d41dba0de5033d819f40cfe0f2f022383cd4176e0227042d819ac1e6e0651012981e5c013200350019801141e71) (ReplayFast.packedGroup 2 0xde5032c819ec0cfa0643033a8192c02c2015d032d819740fc60709058c83ccc008a033f060c80f2e02fa003480afc020c1d2a066506f28058c02be0167032d8197411520666813fc3a540cca0de5032c8190c0cea064b0323805640c8a07ab016c805fc0cce0c610770405fe0c8a0e950332837940cb20643033a8192c02ae016905fa405660106))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7cf032d8193402b60155032e8197c0ef60efb05bb813441382066d024c812ac0972064f035783c9c17420e01034782cda08c70007074a8199404fe0cb500af819140372) (ReplayFast.packedGroup 0 0x5158223837940cb20643033a8192c0fc6))))
def a0 : List (Nat × Nat) := [(3,0x16a07d03c8140070013), (65,0x1f0013), (108,0x3e41e20cf06683241840a204c8248114048), (132,0x7883541980c105a827813809904b82200fa0790280080026011), (153,0x6a83341780b505402000fa06802c01400920380100060026011), (172,0x4c8144026011), (175,0x608144026011), (191,0x1400880388144026010), (211,0xf105a81e40b2013), (221,0x2900f406e03541700b503401600a80500260060026011), (251,0x3500fa07902c0140040013), (296,0xf105e02e013209103c80e0032013), (297,0xa403d01aa0cd05c02d40fa06803081740b00540280060026011), (319,0x7902880e0030013), (343,0x1e20b805a8084026011), (364,0x14209904881e4070013), (386,0x3e41aa0b50500264110018), (393,0x12807c83541780b505402640d004901c00c0052011), (416,0x3e41ae0c205a82881400990490244114018), (485,0xaa82600b0038010006402c014), (559,0x3e41aa0bc05a8264068025), (561,0x16a07d03c81c4070013), (593,0x12807c83541780b505402640d003801a00c0052008), (605,0xb804001e20e8067833410007d0340140026011), (613,0x7883a41820bc05c02c01400910460220080010), (650,0x4d825010007c83c41820bc05c026012208903c81c00d006102880e0032013), (690,0x7c83541780b505202640f2019), (785,0x8003fc1f20f4074035c1aa0b8)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3130099801cc1be9062f832282acc0ca9051580418001c074604750274820840c4a02af00ac83a540cca0ce1028a8159c0aba06630604819b40392062b80f98077a0c4b008301d180abc02b20007074a819941bca04790315813a40c4a082105db8334c19c206b702b4811840a2a0bb88315c020c08f203a3015780564000e0e950332837940cb206710341819cc0d0a0643033a8192c0cc207f500d58068c0cb60663024f831bc0f4a09a904b081adc0cda065f01628073403c201f100f9830240ea205670313c184c10d506258041811e4074602af00ac8001c1bca04e903128196c18de0adb035b815a408c1062580418001c07460479027482084055e0e950332806940cc604f5033680b140a2a04a102538193416ea0751030981adc0c2b00b301894184e010604ff0329813d40cda050106f2819f40cfe0e3500548148e01d603dc828ac020c1bca0cd306708159c16e90461833a8192c0c860659032d81e9401060de506378127c07460007074a8199409d208930670820840cba056700e18195416ea02a3836182a1c0cc5016d83228191c02b2008301d18001c1d2a066506f2834ec0cde0681033881a0c0ce60685033d8199c0d7e02cd00b68094403760bb706698081403fa01ff032d811dc014e066103fa80774049601f9059e805dc0a4e0cef0126836c40cd900a780418199c1bca0bb70669808140cb6047700ff807f41d2a0665016681b840c8a06bf00ac80e8c000e0d3b0337819640cfa0643033a819fc0c9604e90670814ac0a0a027f033682bdc101a0d6d032f822840cba01c300ee8092c03d201f100fd80a940f260aed05a18207413560061032981b9c014d01bb874a819940cce02cd035f8191c02b2008301d1819c40d060673034282df404820247012582cf403ba07f500e280704038601ba8128c199c0c8e0007004183a540cca0de5002480944176e0cd301028099e0cb6047706d9409461d2a06650023819540c8e0de500248283c0cda0667016681afc02b2008301d1819640ce20683033981a140c860675032582df4046e023d012380924049602a7059e809440cb609f103d28198c060a01c903fa8079a04a30e9503328011c0caa064706f280124141e066d04fb81d4401060a07016681afc02b203a3032c819f40c860675033f8192c04a20661040a82be4039201d103f68198c0dda047103cd81bdc13f60b430280838e204a30e9503328011c0caa075100248191c010606590321819d40c960305023a8204c0c9a08b30606405b61d2a0665033380b340dc20645035f8191c02b2008301d18001c1bca0d3b0337819640ce20683033981a140c8606750325811e404a20bb706698081403fa01ff032d836cc0f4a00490133819840fea01a3033180a4c15ee04570336835b40fc2016d032f81e4c114203f304d581974049a0677040e80a8c0f51045782af813d410d5016d81538090c0cb60e9503328199c059a06e10041834ec0cde06590321819d40c960d6d03f080a5c103a065f0352805b411420a51032e40a4e01060e950332819541aa20b7502954099e0c8a0e9503328001c04a20bb703238020c08f2066706f28334c040a0db30024819d40c960643032c8196c0f4a01ff00fe80b340dc206bf00ac80e8c1a76066f027480bfc123e0ce10295814140cda0d6d013f80cec07a2016f011581e4c043209ab03278099c05260751040540a4e0d9a0d3b033781a040cfe0a1504648118202df023301218092c02dd027f869d819bc010605050336835b41d2a0665033380b340d7e0681033f819541812056b05ba81b0c047e0103033181e4c1b6a0a870137826ac09de02930463409460c8e0083023c83a540cca06670166819140d7e015901d18001c1bca0659033e8190c0cea067f032582df404660237011e808fc04860249012580a9c181207510128801240676027f00b781984035601a303c88196c0cc60c6f022b829f40dda03fb0244814540cbe048d0483810ac1ad20db70280838d40ca6064f03e0802a20a2b0663004183a540cca01cd00e7825fc0cd90489832d8191402b20083074a819640c86067503258118e114207a6822bc020c1bca0e9503328001c0c8a064700ac8199c0d7e0b7d01198090c0496023f0604808dc0ea20251002480cec059a027f00b7819840356065b06378068c0cc607910338819cc0d0a068303fa80924047a023b023c81b840cb20643033a8192c0cba0a5d033b805b40042013d07048051c0cbe048d01f981ea4094a0461022b81bb4120e082d06b481404194e0daa822bc198c0c8e0083017d82b1408ad0461833d819fc0d8a0d18822bc0bec0e560663004180e8c0cb20681033a819fc0c9607ed04148137c0a0e070d0227811a20857066303a883a540cca02cd03708020c074606590321819d40c96056302858144c136e090703f7405be0c8e0083023c8199c07460645032c8190c0cea064b017f8247c0856065b00b780f8c14fa06ed077b81c0c0cc60cfd020a405be05fe00830274811e40cce0159074a819940cba0a5d00e181ec407d2016f00c98267408ae066303ae81184091205630546410ae0c8e02ff074a819940cce02cd03708191402b2008301d1819640c8606750325806940cc60ef7037683bd40cee0aed03e5804940c9a0ed9052e409fe0c8a0667035f819640c86067503258204c1d6a064c8128c191c0106047901d183a540cca06590321819d40c96025104b681e6c1ace06608128c020c08f20e950332819640c86067503258204c0f4a064d032d822cc03560c0d03304001e01060e950332837940cb2067b033e8190c0cea064b0003809fc196a01b901cf81d4402be064502318199c0ace0251066e800d400ea00b100be83064085607e303e7814540cb602070326410ae0106066702b38057c0c8a0427032d825341609042783228199c088e0e950332837940cb20643033a8192c02b60155032e8197c0ef60709026880bd4085602df021380fac0dd90515813f83a540cca0cb500af819140cce025100418159c0a29) (ReplayFast.packedGroup 2 0x159000383a540cca04e9023a804cc0cb60461016882b6a0c2b008306f28193409420cd28099c020c000e064701d1805b408ea04e90410819141d2a066506f2804cc059e02d101628195419c2066d03a88128409ee064d030a82c720267016d032381914010605150250819340106016d03228191c0a2a04a1031280e8c055e01590002818bc0ea2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x615035b8020c074602af00ac837940cb20643033a8192c03d201ed000f81a8400d2007103928128410260669802e82dea026706450323805b40c2a06b7004180e8c055e) (ReplayFast.packedGroup 0 0xe2b004f0059802bc0e1b0889003841b9e0c8a))))
def a1 : List (Nat × Nat) := [(3,0xb503e81e4070013), (83,0x3c01aa0b504c82400fa06902c00e0040013), (153,0x6a82d412007d03400e0030013), (182,0x3c016a09003e80e0030013), (183,0x2e20f006a830416a09c04802200fa07802c8080030013), (221,0xf005a81f40d00580100060026011), (296,0xf005a81f40b00380108060026011), (307,0x1f20e805a82801320780388120030013), (319,0x10107b83c018007d03301900a00380148080026011), (329,0xe806c035c1800b804001e00e203801800a4040013), (337,0xe006b030010007d03081700a004101c00c0040013), (531,0x8003541100700288124026010), (533,0x17c08083a41bc0c906082d413207d03881580aa013), (555,0x7f83e41d00d70648304132078), (560,0xf106c035416a09904001f40a004801c00c0040013), (561,0xf907803a01c00d8066832418c0c2051026412409004502200a0048), (580,0x1e00e806c033418c0990480220090013), (650,0x3c41d00d505a826410007d01c00c0026011), (657,0x10006082f01700b003f810007e037), (777,0x13608003dc1ae0c105e02e0070013), (778,0xf105a8264050013), (786,0x7882d413207d02c80e0026011), (787,0x13608003e41d00d706483041780b804c81e0070013), (789,0xa0838010006102f01600a0020), (791,0x6002a012008003401400700300148080026008), (820,0xf907402c01520a404c8220052027), (883,0x16107882d413209003400e0026008), (902,0x94044012006802800e00600290130080022008), (906,0x9b82400d005001c00dc06002f0148080022008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa70323804cc09760615033a8192c0c86065903d58020c07460e9503328379402b202af031281154176e04a1024f8196c000a0137033082da40fce065d00f4807b403e60709021f801a4181206a1019f82bf2026f045505db804cc0c8e0625004180e8c055e01590053812ec0c2a067503258190c0cb207ab000383a540cca04e9023a80c141042033f05ba8195418120eef033181b0c15120137032e8094c150d045580998191c0c4a008301d180abc02b200a7025d83a540cca06710341819cc0d0a0515033081fd403ba07a7023b8196c08aa0714825dc3a540cca02cf016881954067e0c0a822ac04cc0106064701d180abc02b200a7074a81994059a07e700f9830240ea20433819f817fc10e50133833a8029c0c960643032c8191c0f56008301d1837940cce0133035e834140d72065503268334c067e08470151c14741c21013380538191c0cce029d00998001c1d2a0665012880cfc1402027e814ec19d40c960643032c81eac1d2a066506f28058402ba065b032e81c2414fa0f30813fc3a540cca06670166819540d8600f700f9808fc0cea00a703258190c0cb207ab004180e8c000e0de505be82edc1c5e0cd3032d811dc12760293032e8198c0f6201930777409460cce067503258190c0cb2064703d58020c07460e950332837940ce20683033981a1402fe030503fa80944176e0b7d00868196c08ee09f104b58099e19fa06628128c19c40ce60685034183a540cca00830323819d40c960643032c81eac060a07f50333805fc1bca0cd3010780814021a0b7c8107c191c04ce00828086c0924048e00830323819d40c960643032c81eac060a0661074a819941bca0681033d830b40356065d00bc81c24021a02f70493827fc0dda065f037e8366c08e2084a8099c199c0c8e00a7004183a540cca06590321819d40c960159035f804cc0cc2020f012882edc03760b7d023c8068c047e0663060480cfc10c502518107819c40ce60685034183a540cca013303fa819840cce06bf032380564059a008301d18029c000e0de50669820440cb6047706d980cfc0caa029301514083e0266066100418191c074600a7074a819940cb20643033a8192c00920251023c8068c0f3a06628099c199c0d7e064700ac83a540cca02cd0370819d4014e064b0321819640f56008301d18001c1bca04e9023a80c14067e0a010604808fc16fa022b05db81b4419a60ce10295807fc04fd00a7804181914026600a700b6802c4041e029d035d81adc0d62065503268193c073e0567039281284110e0f24814ec083c0c8a01330053805b401fe00b100f583a540cca00410041837941812039f03a88057c0ace029d0330821f4059e02c501ee819b407720b1d0326812841e49029d80418083c0c8a01330053805b401fe0e950332830240ace015f01cf8065c0262003f00f5808d4008200070340819f409d20adb032d8000c036a0a4704d08267c0cba0e09014e82edc0a4e052f023682ef40cc60d9b03298072c0392027300c6804740cbe0e7d033640a760ef6065b03228020c1d2a066506f282ed40256014b032f812ec086a02cd05bb4083e0c8a01330053805b4053a00ff001f807ac046a0e95033280104000e008306f2834ec0cde06590321819d40c96066700b381afc0dc202cd05be808ac15ae0c0905db81b440cc2039f03a8813a4041e065b0637811cc00020ba700ff8149c15ee0aa1073d819740a0a06a501f1819b41ada0b0f03c980a640cbe0a15021980d7e15ea089a8107c020c1d2a06650322804cc0082066700b38029c02da01eb056b8198409d206bf007f830240ea2039f011a82df40dc202cd011581b44176e0099001f837941a76066f032c819ec0c860675033f8192c0006020500da82ebc148e09a1032682adc1e46099f00ee819e40d4206a5032e83824029e07250376807140cbe035f037981bbc15ea07f7022a828c4106a009503ba81dfc0cc60787050a81d8c0396020f03b5826e202db0e9503328010401060de5033d819f400720bad00008322a014f0e950332819140266004100038020c0cf6067d01d180564014e0625030a800040d6e003b00f5803fc02fa0c09059e81d440ace016d028a8149c0cc20325043e80b3c1149016d832281adc1d2a066500208020c176e04a105ef4029e0c8a0159074a819940266004106f2819ec0cfa0667035f80b34014e066100d78324410fa0bb700f582ff419a500a7874a819940cce02cd0370819140d7e0159004180e8c026600410003819640c8606750325813a408ea016d05db8029c19c2052b00da806bc0352002f02828196c0cc6066d03d28060c0fc2065f045080fcc0cba041103d9c19dc07d20ad880c1c020c08ea0e9503328071403860801032e405b60c8a0667035f805641d2a066500998010401060de505be808cc046a0237012482eb40cb60c6f06e080004094a088a8099c1914000e0083074a819940ce20683033981a140c8e03a300ac805b4055e0625030a81adc02660bb7028a81fd4030607b3032d4060e0ce20673034281a0c1d2a066503228191c02da013305db814540fea0661030a81adc0c4a008301d180abc02b2000706f281a040cf60005010281c54059e02d10162819541816066d03a88288c132e0e8503278194c163a031d0027802cc015e01830429805dc11a2006e838ac19c40ce60685034183a540cca051503fa818540d6e0625004180e8c055e015906f28077416d201f300fd81e9c0cba0c09023881dec0ace0d9b05bb815a6086a065e828ac18540d6e00070041833840ad205148099c19140c8e016d030a81adc0c4a008301d180abc02b20007074a819940ce20683033981a14026607f5038a800140cb6049f03d9c11dc0f4e01dd016680b44058a0e85033641e9e000e0083074a8199403e601f9060482cf40e3b0567029341c560ce20673034281a0c1d2a0665009981fd40c8a064700b6818540d6e0625004180e8c055e015906f281b9c03ba02cf016880b140caa066d03a88288c132e064f032981c541639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6550361803dc033a010300f9819d40c960643032c81eac010603a3000381f9c0cc204e9023a80bfc19c2082105dd815741b6a066c822ac029c0c8e0133025d819d40c960643032c81eac000e0083074a81994060a0ee304c2819840cbe065d00a98094c0cc609bb00fc830b40cb60ee1024f8083a04a706470041819640c860675032580d02026f) (ReplayFast.packedGroup 1 0x1416000e0de502828196c13260477049d80a4c08c2065d03318198403460eee8282c029c0c8e0133025d83a540cca0137022a82804067e))))
def a2 : List (Nat × Nat) := [(83,0xb504801f4070013), (134,0x17105a828012205c0248060026010), (153,0x1e00b503e80e0030013), (155,0x2d40fa0380180060026011), (182,0x46016a09801c0064026011), (193,0x6a832416a09903e81740a8013), (263,0x7402d41400780388120030013), (296,0x1e00b505002440fa0780180060026010), (297,0x1ae0b50500244030013), (307,0x6b03441920b504c81e00e2013), (319,0x3c01800b504c81f40a00380180080026010), (334,0x16a09904881c40a2013), (337,0x4041f20e905c02d414e0a004c8220030013), (431,0x7c83a01b00d506803241880c205e02e016a0a20490228090034), (537,0xf907883041780b804c82440e2011), (554,0x2d414007d01c0060026010), (605,0x3c416a09904882040fa013), (642,0xf907883a01840c005c02d414409c04c824812208a04402000fa06102800e00600290100060026010), (650,0xf1074035416a09903e80e0026011), (692,0xf1068833409c013), (910,0x7c83d01e20e806c0304170078), (985,0xd5066032418a09003601700a004d0180080022008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e3063c807ac0162019702308198410fa02cf025d8195208c3067503258190c0cb2065b03f183a540cca094d046c8314c0dd903f58041837940cb20643033a8192c0c9a03a1039281f3c12510131804183a540cca013300da80ac406c600270738805f4167a01310058807ac014e0007000482f14073e0567025d821f403ba066100e182b6c0cba0709021f80fd408c104bb83a88020c073e02b1074a819941bca02cf0162819b4132e0b1c8230c3a540cca01b506f2821f403ba066100e28070c0cba077b05bb8108c176e0b9c81fac00241d2a066500da80b3415ae020500ee81984025201c500e18197406cb077b0189c0fb4084502b18013804cc014e0083074a819941bca06590321819d40c960667016680ac40d7206bd03598193418de0655032780e840e4a07cf04238196c0ea20a7300b0806d40dda07070189839c403d60ad700ee81984068f01c3077840c4e0caa0e95033283794008a09ad0180c0d9407bd02b1874a819940cce02cd03708009c026600a70041837941a76066f032c819c40d06067303428190c0cea064b015880c4c02ce015700ae8058402d2065f032e8196c0e120c6f03f182b8c05e20f33059f8217c18f20717033081fd4172606ed0327808d403d600b100d78078c04b6024d012b81cac07ca0903018080d1c073e075101fa82edc045f022f0217c0854085b020d04d540fd60cba065b054c80f9401060e950332819640c96040d0209811bc07ea042f0214810b40cc6080300e481dfc0cda0b3702af8398c11ea05508189c0ac41d2a0665033380b340dc2002700998029c000e008306f2819640c860675032580c4c0cb60c6f03f1831e4046a01eb00cb833dc15ae0661023982534149a06ed065481974178a039f062a40c4e0562002700998029c01060e950332837940cb20643033a8192c1ce201b50189808d40c9a0b7d01d081c940f9e0bb701ae40ac60cce0133005383a540cca06590321819d40c960045002080ac4179a017e8158c020c02660e9503328010c0caa0de5066e8157c0cda039f001e80104008a066703708009c014e0659033d819f40c860675032580ac40626065b03f182c8c1202003305e18197a05630083009983a540cca0043032a8379419ba055f0336800f400820045033380b340dc200a7032c819c40d06067303428190c0cea064b0326838a40f9e084705db82df4047a024b01588070c0cba070904d681bfc1db607f48158c19d40c960643032c819340f9e0667074a819941bca08b700f38197c13fe02f7038381bb4197a0c43015882fda06270667074a819941a82020505c44009e014e008301d18009c06260e6f032a81d44067e08728189c009c0cea00a703258190c0cb207ab00998001c01060e95033280c4c08c20f0902238195419020ca50192806d4035e01a9032d819840cc6049f05104118606260133001380d8c014e04bb000383a540cca0515019f80c940caa0ca500da806bc08c20660828ac04cc004e03630053812ec0c2a067503258190c0cb207ab004183a540cca0985032e8070c065e0505832d81156093e04430447811dc12b5032f874a819940cf6067d00da80024065e01dc81b1c020c1d2a066506f28010c19ba0567032a40c4e014e0027025d81854010603a3009983a540cca067b033e80564055e06250000817b40a0a003b0330801d401fe0475028a8302408c20bb703a880c4a004f067500538192c0c86065903d58020c07460de503338009c0d7206bf035e81acc0c9a0655032781c94108e0751019f829cc07be06ed01b180d9404ff07d3048a4009e014e0667014e83a540cca02cd0370819d40c960643032c81eac010603a306f28009c08aa065b0637817bc04fe0751019f82c641202065d032f8070c0fc2066d02af823a41a4e0ecd01df82cbc0c9d05ef8041811540cb6047706f2831bc004e00a7033380a741d2a06650166819d40c960643032c81eac0266000702f7800040bda050503308253405f206ed019f80bbc0caa0c09057d8067418a607e88282c3a540cca067b033e806bc10fa032f80f5800ea05f30083023b819d40c960643032c81eac07460de5027480bfc129a07d1019781bb40dfa030d013380be208ab002700538199c053a0e95033280b340cea064b0321819640f56008301d1804cc0cf6067d00da8061419220b7d0330808d404960475017f82eb4007601dd013f800240386033f032683bd4065e0a3b0423406161bca0bb701028334a004f00a7033380a740dc2067503258190c0cb207ab00998020c1d2a066506f28011400820043066e800f40caa055f03368009c0cb60b190480819740cbe01c3045b4009e01060133074a819940086065506f2833740abe066d001e8009c0082004500538199c053a02cd0370819d40c960643032c81eac0ce20683033981a14030a064d0669831bc0e4a0bb7028e8144c16fa02410123804a408aa0e950332801141bca0043032a827dc0ea2008301d180bfc1a1e08350197818440c1e097306094061601060133074a819940086065506f2833740abe066d03a8800f4004e004100228029c0cce029d016681b840cea064b0321819640f5606710341819cc0d0a020505be808dc048e013700c2811560fea0c2d01f7c2d9c116e0eaa80c2c020c08ea0c0c809bc181c1099013380538191c02660615009b81ad40d6e0655019f81152026f00a70323804cc0976067503258190c0cb207ab074a819941bca0681033881a0c0ce60685033d804dc08aa033f050080ce40caa06c3007b806140a0a029d022382664025e015b00aa819740cbe0709017a80b7c0dda02fb049383bd407de0bcf033041416014e06470099812ec1d2a0665009b811541402033f032a81b0c01ee019d0081807cc047e0615004180e8c000e0de5033e819fc0a0a049f02498196c0fce06610274811d410420d2305ba8194c1abe0db50331809cc0c9e066d0736802a20a0b00a70323804dc08aa0339074a819941402033f0099812ec0c2a067503258190c0cb207ab004180e8c0a09) (ReplayFast.packedGroup 2 0x654828ac029c05620131022380fd40266036300138020c1d2a066506f28190c0c96016100ad80554036a0e710004819740cbe007500be82f140ef60709059e80e7c0ea2056705bb81344176e04a10255812e4109a0069034781a540e86083301be404c6014e02b101fa804cc06c60027004183a540cca06590321819d40c960131032d8127c0886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc7900f5802c4032e0461033081fd4172601af0713817b4073e015f02b3812ec0a5e05270525824e408d60b43032f8198c1b6e01c9032783924124905ed874a81994194a) (ReplayFast.packedGroup 0 0x8c30515032d8127c0fc6))))
def a3 : List (Nat × Nat) := [(19,0xb504c81f4070013), (152,0x16a07d02800e0060013), (153,0xb503e80e0030013), (155,0x12805a82640d003501800a4032008), (194,0x16a09903881a4092013), (279,0x1c0c2e00f004001c80e206c034019006002f), (319,0x1780b505802a8140091047022010a010), (344,0xf005a81f4070013), (380,0x1aa0c905a828013209103c01c4068013), (384,0xc105e02e01600af053828011e040), (393,0x7603701aa0d00668230098045), (407,0x8002e01400920380148080032013), (419,0xd505a82a411008503e81840ba013), (433,0xf105a8084032013), (434,0x7883701aa0d00668230098045), (503,0x7803801a80b0050024411008003f81c40d806102e01600a004c02480c0026010), (506,0xf105a8244050013), (534,0x1c0c0e407103781980c802f), (535,0xe0607203881bc0c802f), (554,0xf907883241840a205002641240910450220090010), (560,0xf907883801a00c205a828813009204882280fa078030814407403801800a404001e00c804c00c004), (642,0xf907883081440a004c824812208a0440120026010), (758,0xc003c0160032013)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x645037083a540cca0641032481a0c0ce6068503d8819dc004208bf07048053c0d2606db003c8005e11960016800ec009c0cb600830323811dc0cea064b0321819640f4a0e9503328020414020e21074a8199401020a0100138196c01060647023b819d40c960643032c81e940cce02cd03708001c0ca206c506f2819ec0cfe068905888024c176e020300fe808ec0456006301d3800741202065f05878087c0cda055f06df8332409f2086a800ec0a7c1d2a066505008196c01060477033a8192c0c86065903d280b340dc206c506f2834ec0cde001d0023822fc140e06db04db828540cc20295052682fa200c70667037083a540cca02cd0003819ec0ca206c5033f81a240126023b011582c44040605db014f80664020200b500f7807fc01020a0102c48009c0cb600830323811dc0b8e067503258190c0cb207a502ba8160c0b5e05bb02f4817440b32059f06f2834ec0cde068102de815fc0cfa058102ca832b4195605a9032a82c041812057b058c824040b6a065d02dc8197c038608ad058782b24138a021f02e4817940cda059101278173c188205d3014a80a6c0b4a055b014581ba40bbe055702a98175c1c6a04f700e78170c0cc6059d0329836ac0b9a09bb00c58018c00ae05bf0330805340242058f02c6835dc0aee008782d6815c201030027032d8020c0c8e0477033a8192c0c86065903d28001c0ca20e950332837940c8a0047002481954140e03a7019480cac010206890326812941bd5008183228009c0cb60083023b819d40c960643032c81e941d2a0665033380b340dc20007032881b140cf6067f05888024c176e0141014f826dc0cc202fd037681c0c09120ce88013c001c0ca206c5004183a540cca0de5032c819ec0cfa0643033a819fc0c9600270326802040f9e013300da8021c056203a501a7800d4046a009905be8024c176e0c9281a7c020c004e064d009983a540cca01b5015880e94010e067500408192c0c86065903e78199c059a00070328837940ce6033f025d82edc16fa0c910588808d404960661034782eb403ba036100e1819740e1202ab03db80bda05630e950332832d40bd900878099819d40102064b032181964004e064d03e783a540cca066701668001c0ca2008306f2819ec0cfe004500208010c0caa03a5052782edc092e0b7d0588808e40476023d016181a3c0d2a079701b080ac40cda05dd00ec8070c051e065d038480bc4135a0437032f8085c116a065301a580d3c0c9e0015004341776004e064d074a819940266004500218020c0cea064b032181964010207cf002081954074a0a4f024b82edc16fa023d06f28001c0ca20667058881a3c06c202b1033680a9c0496083d00da80b340dc206c500f380a5c116e02ad032f8310c13fe06ed01a8c1c1c05ed02b1804181954074a064b02af827e4078a03bf01dc8310c16da064e8099c0204004e0e9503328199c059a000703288191c05620351019f804cc0cc20515812d8378206a3064d074a81994059a06e10003819440d8a0083032a8388c01ee023f05ec40ac6004e064d00418191c0756067500408192c0c86065903e78001c0ca20e95033281a040ce20683033981a140cf60a010158804cc149e066103fa82edc0356025b05be8029e048e01768040c001c1d2a06650322802040082000306ee82eb20103064500538009c1d2a0665033380b340c8e02b1025d82edc16fa024b03f38198401060007033d819fc0ca20e9503328199c059a002703228029c0c8e02b1025d82edc16fa023b03cb8389c0cea064b0321819640c9a081306f280eac1622068f01b08092c047a0e170370819cc08ea008100ee8070c0cba02ab037681c04188603510382829cc069a064f032982fdc0ff200e706798197c0cda04cf854f8198a0977067503258190c0cb2064d04098020c07560007032881b141bca067b033f8331c06ba086f04308194c0e6e0127834781c9c0c9e0df1004981bb4016a0c4300748039c165603dc8040c020c0c8e0475032280ac40cea064b032181964004e064d040980eac014e06670003819441d2a066506f2819ec0cfe01b300d28198c01020bb7024b82df416220233011d808f40d1e06a1034681e5c06c2001f07138048c024e052d0554831f2024f067503258190c0cb2064d040983794010603ab01b0808f40ce6055f02b1819b4024e065d015581bb418860a7301a68193c01ce06528223c020c1c4e05d5074a819940cce02cd02f4817440d0205bd033d815fc0cfa0581033f81654195a0cab00e28075c051e05cb02e680d9e0bba08b08155c2c0c1405012781538092c047a0e95033280b340dc20007032881b141a76066f00e181ec4052e02ab0154835b417ee034f0460402060c8a02b1033a8192c0c8e0643032c8009c0c9a0813004180eac1d2a0665033380b340dc20007032881b141bca067b033f80d7410de0861034781c9c0c9e0b11004981bb4024e023b005a8025c1886022b0040826820563064700538009c1d2a0665033380b340dc20007032881b1401060de501a18011c140e01330330806ac18610133833a8192c0c8e0643032c819341026008301d58199c000e0651074a819941bca0475054280ca41bd602fd05db81bb416220131838082592014f0e9503328199c059a06e100038020c1812023f07184009e0cce0007032883a540cca0689010282c42000f0083074a819941bca00a7015880fd402620e6f035c81abc0d6e0655032780e7c0ea2056701ee8009c0cb6000702238056c02aa065d032f81dec0f1900278041837940cb20643033a8192c093e044303f18270c099e074101b380bd2000f00a7015880fd4026206af03278020c1cde065503a883794073e056701ee80ed40ca60e950332820ac0cda02c503e0804cc06c600270003819c40d0606730342819f40cfe01b5073880cbc0162017d03fa802a41cea0b3d01388198c08c3046d0410404c6014e02b101fa804cc06c6002700038020c1d2a0665032c819c40d06067303428190c0cea064b00988111c08c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd75032a401e6000e008303268129409760e228031c1914003a0027032d8020c0c8e0477033a8192c0c86065903d283a540cca0667016681b84000e06510362819ec0cfe068905888024c176e0203011d802d40202022b060480e9c00c6065d0450812240cbe0b0f05648087c0cda064f02af8115c1b7e082707318198c101e07b48031c025c03de) (ReplayFast.packedGroup 1 0x48608ee067503258190c0cb207a5074a8199412f6086d05268197c0cc6065d00e381ec20103))))
def a4 : List (Nat × Nat) := [(3,0x5a81f4070013), (11,0x5502380d404e01d00b805602200f003c014006), (14,0x7801f40a00380180084030013), (19,0x3c00fa05002480e0060013), (49,0xf004801f40a003801800a4030013), (60,0xc904c82000fa03801800a0040013), (64,0x30016808001800a4040013), (67,0x8003fc1fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e507203881c00df06e036c1b40d906b83501a60d0066032c1940c806383100c6), (83,0xb883500e805c02c01540a4014), (144,0xb003e41d00d506482e014009904881f40e20500240080030013), (147,0x3e41d00c206082f01700b405802b81520a7052828812408a044020007803801b80d40640300140080028013), (152,0x5c02c0152097044021c050025), (341,0x6a83341480990440214098006), (344,0x600160032013), (424,0x2c0140091047022010a010), (435,0x4001fe0fe07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063831007a), (547,0xff07f03f01f60f707603ac1d40e807303901c60e2070037c1b80db06d035c1a80d306803301900c706201e007d03a81740b2013), (560,0x7c83d81e80f106b8354170078), (615,0x7f83e41b00cf06302580ac013), (650,0x1a808003e81840aa05002480d4040013)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x181004b802d403de004906f2819640c860675032580514000a047501848053c0cba01c3052381eac12fa086d033180694133e01dd00e480b3c1d0e066c80a7c020c0c8e00070328819ec0d8a067f03448024c03020145023a80e9c003a056700ac8066403de0049074a819941bca06590321819d40c96077b00a7821b40cc601a504cf8366c0392065f077c819b206130007033d819440d8a067f03448024c02020e95033283024003a0127030e8371a0093001d004183a540cca06590321819d40c960049032681284061206470022801040086064503e78293c074a06548184c020c0c9a04a106f2819640c860675032583a0c102603ab032a80d7406860153839b822920093001d0003819440d8a0083074a819940cb2067b0321819d40cfe064b03448024c0132014100c0806640092069d035781ad40d6e064f032a81914069e034500a281334036a0d4103d5822941dc60985039b81cf40cbe065d04a982aac12b206ec8024c001c0cf606510362819fc0d12009300cc80604016a009b004c8007401060e9503328379400920645050080c240ace034f00a28054c099a01b50021800241a8208a50503839e4074e073f021f819741e2a0e770099c3794026504cd83228020c1d2a0665032c8190c0cea064b032380e9c0f560475043683b8c0cc6065f025dc06941b35034f874a819940c8a0a010041819640cf6067d0321819d40c96065b014581f8c111e06470383800f41952003280a9c3a540cca02cd0003819ec0ca206c5033f81a240126009b004c8007402a601b506e58182c1a810309874a819940092064505008001c0cf606510362819fc0d120093014f80604020200b5000e8020c1bca06590321819d40c960655064182c04009a064703d5826140cba01c3037280a2c028a0153023a825f40ca60b57006f803840c9e066d02ae812dc06120493024c834dc09d60557047c814fc052d0309825b8020c0aba06c506f2819640c9604d5043281ddc0ee208f504bc40a2e0cea064503258190c0cb207ab02828020a0427095b04474054e003a0645033a8192c0c860659032381eac130a065d037283a540cca01c307718197c02a60007033d819440d8a067f03448024c053e0181011d8020c1bca0d3b033780814028a081f0118811d412fa066d06628082c042604cd050a80a540c7e09f3031e8332a00930007033d819440d8a067f03448024c053e0101000e8020c1d2a066506f28011c0082004906048191c114a056701d38281c0e7e09c7009380a2c0cb6049f023b82214143a065d00e181b941e2a086b029380a6e0a9e0e270614819b205170083074a819940082064701d383794003a056704e38011c009208a5039f8001c0cf606510362819fc0d12009300c0802d40cb20643033a8192c028a047500a783b0c12fa066303298398c1cea00eb03364053e000e0651033d81b140cfe0689004980604028a0199005a8026c003a0de507878309c176e0133809981352028b0e950332819c40d0606730342819840fea025b06d1404ce01060e950332819640c9604750293814a409ba04e705de836dc0f7a064e8093c3794000e067b032881b140cfe06890049804041d2a066506048020c140e03a7000e8159c053e06590321819d40c9606e1016682be40cc2047500938196c093e07a504c38224c17d209888093c020c003a0007033d819440d8a067f03448024c02020e950332830240ace009b06f280814000a0c270034812841c05001d80038020c1d2a0665032c8190c0cea064b033380074174a06b9035f81af40d6600990326819140caa064f03e780e9410c204a5032d8049c1402033f07388191a024f0007000e82e9404760667035c819340c860659033a8192c0d7e064503e781acc0c9e0083035e81954074a086105db83a540cca02cd02528196c02c209af034c81b840ca206c506f2834ec0cde067b041e827f40242066d0104834a40422065d050a8070c1311012182af801e6077e09f88013c020c1bca0647023a830ba003b0e9503328199c059a00070041837940cb2067b0321819d40c96001d00b48059c02ae015d00b0819140cbe065d032d81f8c0fae0709050082cfc0dda03e500138193400f204a50577810340e22047301844009e1d2a06650500819d40cb6064b0321819640fc60007032881b140cf6067d033f81a2401020093019f802640c8e003500d7806f403520661055780fcc0cc5001d874a819940cce02cd0003819440d8a008306f2819640cf60643033a819fc0c960027032d804840266064d02528215c003a03a507288272410de086101ae8049c0ca5001d833a8192c004e065b0321819640266064d042b8020c094a0121000e83a540cca0667016681b84000e06510362837941a76066f033d819fc0caa0cb502f6839cc01ee0c9705a8806bc047e010100a28198416fa022b03cb82eac149a06d1050a819740db2014d80e1804f202670121000e8009c0cb60e9503328199c059a06e10003819440d8a0083032c819ec0cfa0643033a819fc0c960689004082c4401260bb70101808ec03de00b5014f808ac10fa06610239804cc0fc60a4d032e8070c0f6201dd0440806a4154606630280813d409fe066d075f8194a02670007033d819440d8a067f03448024c012e0099032d8020c1d2a0665032c819f40c860675032581914174e0001032e82f1c007608a100d48197c0cc60217022b819b20243001d00138196c01060e950332819640c860675032580114008200430322819540fc60121032681294074a0a4e8090c3a540cca001d00228009c0cb6004106f2819140cea064b0321819640fc60b19032e8070c1202065f0021819540cce02cd03708001c0ca206c5069d819bc0cf6067f034482c44012601ff011d80a7c04560e3f04e28018e049e0294800ec009c0cb60e9503328199c059a0007032881b1401060de5033d819fc0c8e001d003c81a2400c60b11004982edc03de0101014f80204074e033f00908198415f2083d03aa830ca0243065b0041804840c8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a70003819440d8a0a07045280f641e2a073f0293821ac053604d48093c191c0106014f032d811dc0cea064b0321819640f4a001d024f8001c0cf606510362819fc0d120093008083a540cca0c0902b380a7c024e0635031c821ac15f20c0507304053e010606470003819ec0ca206c5033f81a2401260101074a81994181203a7000e8159c02b2) (ReplayFast.packedGroup 1 0xc26059e01dd00f08064c1de60663071a821aa05370083000e837940ace0885032e81b941d2a066500e1811dc093e))))
def a5 : List (Nat × Nat) := [(14,0x7801f4070013), (19,0x3541700a00140060026010), (36,0x3e80e0042013), (49,0x17c07e02000fa0730360170078035), (60,0x4001fe0c105c02bc140040), (144,0x3fc1f20c105c02bc140040), (147,0xa003e81c40700300148060026011), (153,0x55826c10007883b01d00d505c02640f007002480e0052013), (162,0x2a80d403e812406a013), (166,0x14c06601f40d8061028013409400c), (167,0xa003e81240700300148060026011), (169,0x3e41e20c10528280132040), (265,0x1e20e806c03401920c205102801240910450220090010), (325,0x1e20a004c8120026010), (333,0x2f80c9060828013207d0380100070013), (388,0xb004d82000f907403801920c105c028013208803e81840b805002080e0040013), (423,0x8c03c40900380148084026010), (605,0x5581ac06102b813c092013), (614,0x15607883541820a00248060026010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x931037680e8c0eae0d5100248196c08ee07a500ac837940ab6066d00d8814ac05260663067e809bc0392040f06b781c1403f6095d00a78077a03630083032380e8c1d2a0665032a8199c05ae00070335837dc1d460bfa80a7c020c0c8e0e950332819540cce02d7004080e8c0cb60477033a8192c0c86065903d28015405260663067e8068c081e0acf033040156010603a3032a83acc1d3a0ef28024c3a540cca065500238191c02b206b70003819ac01060005002480154029e06510040835cc05ae02c9004d8025c0cda022304978197c0ef2008302b083a540cca0de505bb82194087e064f032e819dc13c5014f8003819ac00920779004181584000a0e95033281954008e064700ac81adc0cb2064b03ab8139407460acd02a08319403620bb702508124c093208f9033680b24029e01b3023c836941cad014f832a83a54029e066480d8c001c0106066b002481de40ac20acd032380e8c09ca067503258190c0cb2005503d583a540cca0655002383794028201b105bb810fc05de065d01828081e186e0b6880d8c1954010600070335815840ef204e501d182b3402820e95033281d5c0a820c65002a80014008e0159035b808140bf2060506708149c0cc201b100a7c211403ba014b80f68259a00ab0005074a819940caa004700ac81adc000e066b0041801540ca2008106b980b5c0592009b004b819b414ee09a1032e8088c0ef2008302b08379416ee0865021a836bc0c9d00558003819ac0ef20005074a819940caa004700ac81adc01060659032580154176e04a10249812640c5e0aa5062f40156000e066b074a819940eae077900418158409ca0541063282b340746065500ac8050400aa014980d98377a02830083074a819941bca02d5016b80b240a5e04d502a5819b200ab0e95033281954008e06b70422807740d4a01e905cc40126000a0e95033281954008e064700ac81adc000e066b0041837940cb20643033a8192c0cce02d701028354401020d8706f983a6c0eae03a30392817cc0bee07ed068780df40dda066106c2806ac0cba070903c081d0c0e920049024b81274171a0c51033680154066602ef002ec282c08450055832c8190c0cea064b0129829041cc90049834981c941bca0643033a819fc0c96095d053f80076069a099a8003c020c1bca0659033d8190c0cea067f03258001c0ca206c5000e8012400aa064d0250801740c8e014101d28052c0cb60149073881914013207cf064a405260296065b002e8191c00920007074a81994175a0149004c82e9202970083002a81934028203a5000e8159c09420007032881b141bca0659033d8190c0cea067f03258215c1ca209c9076f8218410de068f03938193c012606ed005a832c41e2101498041801540c9a014101d2801740c8e001d025080124000e0651036283a540cca0de5032c819ec0c860675033f8192c175a009905d58024c175e068f07164050600ba064700418007400aa064d025080124000e0651074a819941bca067b033f8195405620cb5064782ac419120c9700da806f403520c8d00818040405da065b033181e5c1bce0e270643401760106001d002a8193409420007032881b141bca0659033d8190c0cea067f032583a0c102603ab06638195406ba086f02b381cdc0d1e03dd07488024a00ab0007074a8199400aa005d0099c320c0ca9005d80418007400920007033d819440d8a067f03448024c0132005500888196c093e0e950332819640cfa0643033a8192c00ba064503f18110c024e0bc7001a832a4035e01bd05d181982024f0645019f80a2a02230e950332819ec0cfa0c0e802ec020c003a0567002a8001c0cf606510362819fc0d120093014f8025c016a0099002483a540cca0de5032c819f40c860675032582eb400020bff00af8196c178e003b024f811dc026601af00d4821ac110a06610331819741c6a0a2105d380bbc053500558003819ec0ca206c5033f81a240126019900c0800740cb20643033a8192c0c8e0055035c81ad40d6e0655032281eac067e005d0770401560c8e0007033d819440d8a067f03448024c03320181008080074029e0055032280cfc0516005d82668051200ab0083000e8001c0cf606510362819fc0d12009300808053c0ace064700cc8060402820097005a80af403de0049074a819941bca0d3b0337819640d020643033a8192c02b20127019f801740cb6049f03d2804cc110a065d00e181b940cee0021009e804ec02960661012d805dc035a011100898068c10d609e10331835a40872045702808194c1b56065f033680154029201470162835b41169014b874a819940106065b06f28159c110a065d00e1811dc0cea064b0321819640f4a049f01d380fa4082209e102018197c028e01e1016580b1410d605270336804d60f0604e704c6404ce0106065b023b819d40c960643032c81e94003a049f01d38159c000e067b032881b140cfe0093014f80604016a01ef002483a540cca0681033881a0c0ce606850166804cc0cc207f503f98096c15f2017700d68198c0eaa06268099c3a540cca02cd03708020c003a065b024f8001c0cf606510362819fc0126029f04c38224c0cba01c30440826240c7e0ada802ec056401060007033d819440d8a067f03448024c0202014f01d3800740ace019900c0804d4012e00b500f7801241d2a066506f280514000a0a4704d0819740ef6005d044280c24026604d505bb806cc040e043104cf804ac0296065e8184c001c0cf606510362819fc0d120093004d800740106022385db812841165005d8003819ec0ca206c5033f81a240126009700ac80124000a09a107048020c0202014f01d38026c0476001d074a819941bca02cd0102838141166007106138088c00fe04a1002e8193c112e0a6080a7c01241d2a0665055881952024f06470003819ec0ca206c5033f81a240126029f0080802d403de0049000e8020c1d2a066506f2819640c86067503258302402b2056701d38053c0cb6049f03d28049c110a065d00e180c240535) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66307038140c19fa01c900c5836040fd1014f80418191c0d6e0e95033281954008e0667016b8020407460007033581d5c1aa20049032d811dc0cea064b0321819640f4a0159033f8053c0a66052706ac81eec0362066d02798299c19f60acd03968201a029f0643032c8192c0cea064700418001c0cd606b7074a819940caa0047033380b5c0102) (ReplayFast.packedGroup 1 0x223833380b5c0d6e014f052b806740206008303238020407460d5100248196c08ee067503258190c0cb207a500ac81a040cfa01b1029580a4c1b6a))))
def a6 : List (Nat × Nat) := [(3,0x1f4070013), (14,0x2cc15c0ab054829c144092045021c06402a), (36,0x3000920380148060026011), (42,0x1e00c005a82a013208803c8164052013), (46,0x3f41d80d0066831017409e049023011404c), (136,0x4600920380148080032013), (147,0x1e20c104c8120026010), (153,0x1800b403080a4032013), (154,0x8003fc1f20f707a83c41d00d506102c0144070), (160,0x2000fb07a03c41d80e805c0204082013), (164,0x10007c83d01d00b804c81840b2049), (165,0x58415006801e80e0052008), (167,0xf007403000700340148060026011), (216,0x7803601800b504401fc0f20380148080030013), (259,0x7003501000610268124040013), (273,0x7803a018007f03081040700290100060026011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a5024a8126c067e03d3035481b740dbe0dcf0010801fc0daa0e090327822ec0e5e0147826080da2012b06470024802bc176e0667074a81994010603a706f28001c0cd6056303aa8269402b206b7032c8190c0cea064b02728025407ae03dd019f80cd406760a97035681cec0f0207730114819740466023d01218092c0cee002103e58196c08ee0b4904798151418ca01e1009e80774028e0193032f8198c091a061301f981e8408d2053d83c3820d2012b00830003819ac09ca06470024802bc176e0e95033280e9c1bca056303aa8269402b206b7032c8190c0cea064b004a806dc0cb607a5023b812540a5a0e8f03368141409de0bfb053380cd406760b4905664144601060495033a8192c0c8e0643032c81e940cd604e503aa8158c074e093103dd81bb414ce08f305668269c0a7a0d0704f4414160cce065306da8037c047a01030131c2f7401f901b7805782edc0cce0e9503328020c074e0de50003819ac0ac6075504d2805640d6e00050176819b40a0a04f90238811dc036e066300e48077c1b42024b00fd8046c1a36026306f7413e601060007033581394176e056301d3814b40ece04f88282c1adc0bf6061b045983aa4046e0adc827cc020c074e000703358158c09ca052d03aa83a540cca0659033a819fc0c9607bb053382b3413de0da506da82014016602bd01be40bb601060007033581394176e075502b180e9c1d2a066506f28190c0cea02ed053d836140cba078105c282b34090e0795019a80f0c07c102ed85db8001c010607670275813dc19f6049d021c40256010600070335813940c8e0049005782edc0cce0e95033280e9c1bca056303aa8269402b206b7032c8190c0cea064b0288814941d4a009503108196c12620495024d81bb405da066d027c827a40c520af3018580cd4067603d3033082ccc16820394827cc199c01060f1d06a281a9c047a0cf68176c199c0cd60083074a819940cb2064b0552829e40d5a073b06328343c1ab60cbe8057c199c1d2a0665004180e9c1bca000703358158c0eaa09a5035b8190c0cea02ed016980b5c058e03d701ee819b4067e0335019d826cc1d6e0a9303278398c0cba00af053b800140cb6047707478374205db0e9503328020c074e0de50003819ac0ac6075504d2805640d6e02ed032d811dc09f2065103448141407ba05a904358149c1bb204e300f7802d403320661030981e441ad206630731833e20b53065103448020c0cb604770333805640d6e0e9503328080c0a7e066d02b8837ec1c360d590327814cc1892023b06ec415c60cce0e950332808f4016a0d92829fc199c04060159035b83a540cca0d95032881a24000e066b0764808f41d810505835b805641d2a0665004180e9c1bca000703358158c0eaa09a501768196c08ee04f90328819640c960d730360807bc016a0101061980f4c0a0a086b02938184c09c6066303308068c0f2201dd00e48071c03960c650336814860cbe07c3053c41416010603a70003819ac0eaa0de5035b805641d2a066502b18269405da065b023b813e41ae60101032881b04186603d3019f803f4012e023b03338080c0c3e0be30624826bc1b9e06a9031983ab40c32002106e2819b209f306670003819ac0eaa008302b180e9c1d2a066506f2819640c86067503258139415ee0533070f8356409f203d701ee80cd406760a97035681dcc0efa0229047a808f41bf904f9804183a540cca0d5903338387c000e066b02728158c074e0621030f81eec0872066d06a283c74047a06a705f1410e6000e066b03aa8020c0ac603a706f2819640c8606750325813cc1d3e0a6701f082b3408470335078640bb60cce0e9503328020c074e0de50003819ac0ac6075504d2805640d6e0005010280bb4068a03d7019f80fa607b20bab069981f2a07b3023b004b82f42068b0667010281adc1d2a066506b98371c0476009702fa8305c045102ed833383a540cca008301d383794000e066b02b181d54134a01590321819d405da03d701ee80cfc066a033b054b81ab40f02030983e5819dc0cb902ed80418001c0cd604e5033380814000a0e95033280e9c1bca056303aa8269402b206b7033a819fc0c9600950293833841d12047100db836140cc6065d06a781e04170a0acd06328201403ba01ed015e80df40c3608b2815ec1a3c029f07250034402560cce0205035b8020c1d2a0665030f8180c1d4e0ea9011b801560d520be28024c191c000e066b004183a540cca0de5032c8192c0caa004700248196c08ee005502b081de4093e0095016a80b5c05920a1d0336812dc095e04a907428193c0f920651055a83132012b0007033581de401060561074a819940caa004700ac81adc1bca008103ab81394074605410293814cc18ca01a706ac8211403ba0d5f06fb81b0403e2064f0336812dc1999005580248196c1d2a0665032a8011c0c8e0159035b8001c0cd60083069d819bc0cce02d7004a82edc00aa055b00a7819b414ae023f00818381c19ee09af03c9834e40ca606df014dc08440447026504d5401560092065b00418025409360495032381adc1d2a0665032a8011c0cce02d7004080e8c1aa204770003819ac00aa0e8d068f401560092065b0041802540936049502528001c0cd606b7074a819940caa0047033380b5c010207570323811dc0cea064b0321819640f4a015900d8801540cda0aa5053c81ab418ca0cbe80a7c190c0cb2064b033a8020c000e066b035b83a540cca065500238199c05ae0081049881bb4176e03a3023b805640a42050b02ad819b4029e0e0705a6803e41ac20d3f03274053e0106000703358156c0cda052105db83a540cca0655033380b5c1a76066f03298313c01be023f0081830f419ee09af069c81b5404ca0d3c804ac020c0c8e06b7074a819940caa0047033380b5c010203a306a8801240cb6047700ac8001c0cd60d3b0337819ec0cfe014f036081a2414ae023f008180404012a022303368156c0a66052706ac82f8c1d4206dd06a14088e0caa0e9503328011c0445) (ReplayFast.packedGroup 2 0x3d7019f80d140cb60495032581964066a033b05a48296c18ca0675032181e9407ba0667035b8146c0a7e0571070d8151c0cda06ad06fd832fc075e0f17038740d160cce06b7000280fa200ff0651005782edc0cce0e9503328020c074e0de50003819ac0ac6075504d2805640d6e0d3b0337835cc068a06c1011d80404012e065b0619826bc0452))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64b02a3814b40d5a0a670278813bc04520653011e82e2a07d3075506f2826cc1d6e094881b4c001c0cd60e950332802bc0106015901d3837940ac6075504d282edc00fe) (ReplayFast.packedGroup 0 0x246c19f40cfe))))
def a7 : List (Nat × Nat) := [(36,0x1800380148060026011), (42,0x17007801e40e206102800c005200d), (63,0x1e00c105a026410004101c00a4026011), (74,0x7802d41000380148060026011), (87,0x7803a018209901c00a4026011), (163,0x7582f81600af05502380de02e), (167,0x12805a82940d003801800a4048008), (219,0x78030416a09904001e009204101c00a4026011), (273,0x1c0c0fe07703501980c8037), (305,0xb805001e008003881a00a004101f00e0060020), (333,0x38181fc0ee07103781a80c8037), (350,0x9402d414a06801c00c0052008), (374,0x3fc1e00e906082d413208003c012408203801800a4040013), (388,0x78033012008003881b00a00490148080026011), (418,0x7802d012008003401400920380148080026011), (436,0x1e00c105a026410007901c00a4026011), (492,0x4d41e009004001c40d00500180080022008), (500,0x7f83f41820b802000a404e013), (529,0x7f83f41f60c1050826412408a), (540,0x7f83dc1e40c105b02d415009904001a008203801800a4040013), (582,0x2000fd07d03e41e80f007303601840bf05e02e010007f03e01e00e206802800e0060013), (636,0xe906c030416a09904001fc0f0050024810407003401800a4026008), (642,0x7b83c016c08003f81a00a004101c00c0040013), (648,0x1ee0e9064830416e0b503e00d0030013), (656,0x2000ff07e83e41bc0dc06102f81780a203f01f009c013), (670,0x7a03cc1a60c105c02d4148094)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x791052b8390c0cc104f9804183a540cca0471023c835340cc504818125807cc15850449874a819940caa0667016b81ad40106029302958198c0a0a03f980d28353a06630049032a81ad4013a019b0323819140cce029d074a8199405ae067503258190c0cb207ab00418094c060a06630330807240346079107758092c03e6020f007b8081417b9019b874a819940caa0667016b81914010609d10076805ce1c3e0e2f0107403b61d2a066500418191c0cea064b0321819640c8a07ab032a82744060a066101298198c03460667016b8379401da06ed049b81c1c08ee02f7032d827fc0cbe0d2b01248366a01db0e9503328020c0c8e067503258190c0cb2064503d58195413a2030503308094c0cc601a3033380b5c1bca00ed023b8196c1b0a0b67032e834a4140a0249074c403b61d2a066503228195413a202530331807240cea064703258190c0cb207ab00418359417da0653011e807c40336026d068d82d52013b0e950332819540cce02d7035a819d40c8e064b0321819640092064503d58001c0cd6008306f280eac07460d3101ce80cc40ca20081011d807bc013600b500808194c16ae06890360827441a2e064f00bf8038401be09fd03368156c01da009d039e81d640e9e02f704ff80b840cbe07950387821440902075b02248154c043e0d6a8076c020c000e066b03368156c00920667033a8191c0c960643032c819140f56017f01d1819440d12039d03298060403de033101d583a540cca0de50340819ec1c4e0509026d8138c09c20dc303308155c0a7608f90364803b4040a065b058c824040cba065f00df81ff402e60663008980fc607f204108076c026c04760667069d819bc0d02067f0036808a4014608c9069e402760106000703358156c00920667033a8191c0c960643032c819140f56017f074a81994013a06ad03b981df417c600b3847a814c2013b00830003819ac0ab600490333819d40c8e064b0321819640c8a07ab00bf8193c0ca60e950332837940a8e0541029b814e418ca009d01018081403fe0531032d813cc09ea08f502a5824041c160663032f81cd40e6207fd05558213c114e0660804ec193c0cce067503238192c0c8606590024819140f560007033583a540cca0de5003682d3c00ae065d070a8025605c20a0a8024c191c000e066b004183a540cca0de5033d8190c0cea067f035b80564009203a702b181d54134a009503bc802cc09f208a501ee80cfc066a033b054b80fc409e2065103368389c09b604e1016381e5c0136009d004b803b4176e04a1024f822cc0cb500ed83bc8020c0ac60de5032c8192c10b604d50218825a40f7a065f03278004c01da0a36827cc19ac0ef20083074a819940cb2064b0164819b402820bb702508127c09260499032d82a94170d0141874a819940592066d016b819ac0ef2008302b1837940cb2064b026a812bc095207c900a082a02016700070335802540ef2004903aa8020c0ac6064701d3837940cf60643033a819fc0a360bb702508127c0cb600b3045280f74066a033b054b813c40ca20e2704598026c0f2d00b380418127c0cb60005025082edc000e066b03bc83a540cca03a706f28158c0eaa09a500ac81adc170e04e504f7831940166047900ee807b403e606e704b38069e067e0c328059c2edc0106049f032d8001409420b8700d38001c0cd60779024c8192c092606590552819b409ca09ef02b180e9c02b206b7074a8199410420da5027c836d4016608b280d3c001c0cd60e9503328020c0ef204e504f783194074e0de502b181d54134a015900d38180c0dce01dc828dc001c0cd6009503bc801241d2a066500418191c074e0de502b181d54134a01590321819d406d208a501ee80cd406760921054b819840ca2068901f8819b4035a04f106ec807bc016a079100e48198c08e206130294413c60cd60643033a80956152a054680d6c19440cc2064700ac8001c0cd60083074a819940d020673033d819d417a6025500d6807bc013600b500c082fc41dd601df00ba83c1c1e1e0dfb063282b14039a065d018383b5c0cbd03f1833a8001c0cd6075500418158c1bca03dd032181de4152e0651034483adc11aa0e6301e9c02d41bb10369874a81994010603a706f28001c0cd6056303aa8269402b206b701b4819441ae606c100f78040403320c33007e80cd4067603d301f88037c01c606530327813c40c6a061d06e38196c08ee086b0293835a4164904f1833581de401060563074a819941bca065903258216c09aa04310256812cc0cbe07c900e6827bc18ca01e081f8c19ac0ef2075500418158c1d2a066506f2819640c8606750325819b411ae08d503ca8198409b604e103c8823b409aa063102a940da6000e066b03bc8020c1d2a06650272827bc18ca0369033680fc403ba047900d382a7207e300830003819ac0ac603a7074a8199403e201fb01f882bdc1d1204790246c2d0c1b6903f180418001c0cd604e5074a81994034e0d4507758356408e2053281b4c001c0cd6008301f8818d406d20af70102810e608ee065a81f8c19ac0106056303aa81de4105e0539029b8139413de03a706f2819640c86064b042d8135410ca04af04858152c10ce06c70396814bc0a66084f023a810840c5a08db023b80fc206d300830003819ac0ac6075503bc820bc0a6a04e5031a833540c3a09cb021c4025600920e9503328020c0c8e03a706f28001c0cd6056303aa8269402b206b7032c8190c0cea064b0333802bc176e0095016b80b1c07ae03dd033680cfc066a033b04d983adc128a0a9303ca8193c1cc6065d0672808f40dc6065f01168122c0986093502ac8141c18010095832380124015e0bb7033383a540cca008301d383794000e066b02b181d54134a0159035b819640c8606750325802540ca20689003f80f5c07ba033f019a80cec068a065b023b81294092a0b4906e78296c06d203e90336812341bb204db03e482994047609af05a7834ac0436065d032f81306145e0a0a8246c199c000e066b0041819640919) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb45032e8198c04de01c9067e8103c0a1201f300fd8295c1add0509874a81994039206470041811dc0cea064b0321819640f56091b00f08198417e6088d048f411260c8e0049032280cc405b20655035a8027403360667014e8020c000e066b027283a540cca02d7033a8192c0c86065903d58120409f202930295811240cc60505032d807241c0e) (ReplayFast.packedGroup 1 0x81f00830003819ac09ca0757004e83a540cca0655016b81ad40cea064b0321819640f560de502ad819b403360331016c811241c5e065b023b824ec0526))))
def a8 : List (Nat × Nat) := [(36,0x380148060026011), (74,0xfd06e83341740af049024411e08a), (78,0x7803a01800b901c00a4030013), (89,0x4001fe0f907a03a81d00e406c0308144078), (118,0x7803001700b503f81a00700300108060026010), (160,0x7883a01820b804081f0082013), (185,0x3e41d00c005a828010007103480e0030013), (205,0x7803a01800b805a81fc0700300108060026010), (211,0x5001fa0f906082f01700b004c824410004101e00e0060020), (214,0xec06a02fc16809c04001fc0f20380100060026011), (298,0x4001fa0f407602fc17809e04e024811407c), (408,0x1e00e806002d414007f01c00a4030013), (436,0x1e20e8060826410004101c00a4026011), (489,0x4dc1f20f505a00e0048013), (504,0x74039c1b00d70648310110048), (508,0x1f20f705b82000c20570280124040013), (519,0x2020f0074030016a09904881c40a00380148060026010), (540,0xf906c8264090013), (548,0x1e00e806002d40fe06801c00a4030013), (576,0x5841e00c004001c40d005002080e0060020), (582,0x2ac13607c83dc0fe06102c0104070013), (608,0x3f41f40ee07603ac1ba0cf066827812408a), (632,0x10007a03b017e0bc04f02700f8013), (636,0xb0036413208003f8140040013)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x647002680e9c000e066b02b181d5400920645019f80f8411d20e628040c19d40c8e064b0321819640c8a07ab0333805fc0cd6008306f28139404a60305033180204013b0421032e81e040e120b85024380bdc0e3e0a968040c020c1c3e02050107401360092064503238001c0cd60083074a819940cb2067b033f8192c0caa009d02b081de40102004d05a380b5c05aa02c9032d819b4125e065f006f8124c09320aa5047c819441ae60a75005a80664188204490238838d40aae04b702548193c0f920aa906264037e0caa0e950332802040592066d016a80b5c009a00070335802740ef2008302b0801240c8e0de5032c8192c09aa086500d0812bc0952064f032881f24189a00a381ce820ea010300830003819ac013a0561032a81ad40cea064703258190c0cb20049032281eac1d2a066500518127c09260499032d803940ca2008106b981b0413a200b5008080604033208f70771826140cbe065d0224830b408e20e3504be8194c16ae00df00708193c0cda04b7077640396010604990249819ac0ef2056103228191c0cb20643033a8192c0eae04e5041782a94134e054103368082c06660339049681c3a0147009d032a81ad40cea064703258190c0cb20049032281eac01060e9503328028c0cda026f0328802041ae606c104e88040403020199047b80a2c1dc60985006f803940cbe065d032981124185a039d05de8284204df00a303368001c0cd6009d03bc8020c0ac20655035a801240c8a0647074a819940c86067503ab813940746082f04d38150404160a01019980ce405b2070f0293814bc0e960471023b80c740cc6065b03d68072404de0e5d052b4082e0cea064703258190c0cb2064503d58020c1d2a066506f28094c05160ee301828198c18c2065f03308068c1a2601fb02244028e010600070335802740ac20655035a819d40c8e064b0321819640092064503d583a540cca0de5069d819bc034206510040835cc0d1206c104e8808ec013600b501438040403020199047b80a2c1dc6098506308197c0cba04490616811c41c6a097d0436827cc0ca60b57075080eac179601b30327801b410ca00a3037180a14046201b181058350a034300830003819ac0ac2067503238192c0c860659032281eac1d2a066503ab8139407460509012980a2c1dc6098501828197c0cba00f98224806841859009d832a81ad40cea064703258190c0cb20049032281eac000e066b004183a540cca0667016b80274176e00f90170812ec0cda0439007681394053a0481027c806c41a3d04bb8170803e4013a0bb7074a819940caa0667016b81ad40cea064703258190c0cb20049032281eac1bca05190328802041ae60439036082744047600b500808066411ee0b4f06208197409760b19032d41466176e0e950332819540cce02d703228191c000e066b0041819640c860675032581d5c09ca029d016e8280406660339016c81204123a079503b281dcc0a8a08f506328143e0a5a047900ee40b760c8e0645033380a740cea064b0321819640f560083012980c1405ba066302108197205c300f9004e82edc1d2a0665032a8199c05ae06b5033a8191c0c960643032c801240c8a07ab0003819ac01060de501d580e8c1a62039d0287814640ca20081021c808ec013600b500808194c16ae068904e8819b4169e006d0580803840c9e017f032e8015c135e0781070a8131405c2055704a3814e40e66017385058150201f3009d05db83a540cca0655033380b5c0d6a067503238192c0c8606590024819140f56000703358020c0a26051f02ad819b408720757014e803b401f2065b025282bec16ba072b03f6821641aa900f9832a81ad40cce0e95033280b5c0c8e004903228020c000e066b02ad819b40872029d004e82edc0a3e00ed0240803e40fbe0662807cc01240caa06b50041802740a3e0bb70003819ac0ab6066d021c803b40c8e0645033380a741d2a0665016b819d40c960643032c81eac02e6065d0384803e4047e09af069580cc404320e2b032f403e60caa06b50003819ac010606590321819d40c9600f9052b8295401c600e504988194c12ea064f01a9c0d4c0dd90173874a819940caa0667016b8191c1a76066f010382bfc1c1a023f05b9402761d2a0665032a8199c05ae06b5033a8191c0c960643032c801240c8a07ab0003819ac01060de50340819ec013a01730328802041ae606c104e8808ec016a010100c08066411ee043903368156c188204bb032d811dc1632096b032e82d840a4e052907138138c09ea066103318068c1da504bb80418001c0cd6066d02ad801240cce067503238192c0c860659032281eac02fe0e95033280b5c0d6a0de5010282d3c135e065d066281c2419860437017b81bb40cbe021d010f8193c05c20449071a823c417ce05568224c3a540cca04bb0331410e600920667033a8191c0c960643032c819140f560655035a83a540cca02d700408274402fe0d730080808ec0ca206c1004183794169603310207c196c08ee090106b58085c0cbd0331874a819940cce02d7069d819bc040a0aff00cdc34a40cb90173804e83a540cca0655033380b5c0d6a004903228191c000e066b004181394081e017300cd819b406620449016c838bc08720d1e80cdc020c000e066b027281d5c0cce067503238192c0c8606590024819140f560e9503328142404a60305016e8066c0cc60661032e8083c03460bcb062d41426000e066b0041819640c860675032580ccc067202d9048e824640a5d019b833a8191c0c960643032c819140f560083074a81994060a02dd01038197202e7064703228199c053a0e9503328195405ae067503258190c0cb207ab00038020c13a2019b012980c140cda0663016e8197402e60421874a819940cc201bf0333819141bca06590321819d40c960b4f06c28092c0cb607fd063940b760106066b027281d5c0cea064b0321819640c8a07ab06f281e04170a070902a38121c05e202f703ca8108405ba0e128207c191c00920645033380a74081d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x56303aa80f840cea064b0321819640f560e9503328199c05ae017f006f835cc09ca02530182802040cc60bb7004e4037e00920645032380134067e067503258190c0cb207ab0333805fc1d2a066506f28020c000e066b050380b5c0d6a023b005a8037c0cda040f00d0c199c02fe0e95033280b5c0c8a0de5010280cc4198a09ae806fc37940106) (ReplayFast.packedGroup 1 0x13b07ab004183a540cca02530182803e201030de500268020c000e066b0323801240c8a033f050381ad4074e))))
def a9 : List (Nat × Nat) := [(38,0xc001c00a4030013), (64,0xf001c00a4030013), (78,0xc205a8288140099049024411404f0268124030013), (81,0x7f83e41e80f107402dc132078), (114,0x7883a416a08003e0060026010), (185,0x4001fa0f407603341780ba04f024811407c), (205,0x170068824410007f0340184098013), (208,0x2e00f005002200fe04902080a4026010), (216,0x38181e40ea071037819809e035), (366,0x8003fc1e00b505002000f80680180060026010), (425,0x6102dc15e0a70510248114084), (548,0x15606b013c092013), (647,0x2c010007c83d81e80e005c026410007803081700a0020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b9002483a540cca067b033e8000402ce00390070c08d401320dcc8030c00cc00d2002f033381ae400920e950332819140002016701ec83a2a0067007f0003819ac00920069004081d540106056300178199c0d720e950332837940cb2067b033e8190c0cea064b0022800f4008203d701ed8191407320093032d81f8c1632090100bf819740cbe06e30070803fc046a023d001980184015500ff8333838fc045500ab8329819f40cfe0e6306d58312c015500e1874a81994009200410322801141bca067503258190c0cb20093032d81f8c1632065d04808197c115a06670371805fc0b7605b902da815d40b5e0083003480204000e066b03aa801fc0ac603d701cc8194c0b3a03a502c7815ec007a05c501ed816240b4e05eb032881a240b32002f02c281ae40ba205e102cf81a040b7a067b02bf819f40b02067f02ca832b419560dcf05a782c54009e0057011d808f4048a06ed02c88193c0b1a0dd9073181c1c130603c102ea8179c0cda0a2504d68168c1cea07f1045b8085c1bf601cd013880b940b8206630632806fc0bb605cd02ec815dc02a205cb02df815bc07fa05ac8049c020c00920069004083794000e066b03aa801fc0ac60e9503328011407ae03a5001e819440d12002f033381ae41b96007506a0401fe000e066b0024801a40102075500418158c005e0667035c83a540cca067b033e8010c05ae0d73011d80264016a003500dc806bc037a01a903308198c09c60abb071a8197419ea0aa28034c00bc0cce00490003819ac01060e950332837940eae006902b180e7c19ba007f0057802c4012602c703368037e1d6e0b1c8049c3a540cca06670003819ac0106006902b1837940eae039f003f80f7407ae071900178024c067a0b1f03c08197402ba06ad035c8012419ba00af011a82f8c165a066105a782edc040a0af702398196a015f0049074a819940cf6067d0738831ea01270083074a819941bca0049066e8001c0cd604e5032280d2402da0713001f82e1418d9007f804183a540cca0de500248001c0cd6006902b183374005e0667035c819640c860675032580b5c00fe009305db8037c015e0337019e8196c0fc60b49063c82b34046a078105a94024e00fe0e9503328199c05ae008306f280124000e066b00348158c19ba04e503ab8190c0cea00e1019b80cf401260e1f010282bdc1d12065b00de82d4408e601eb00588065c0cc20b430651836d402ba066d032e803e60f02091c8049c01fc00d200e1019e80cdc01260e9503328199c05ae008306f280124000e066b02b18337409ca0757001781ae40cb20643033a8192c015e065b03f1831e4046a01eb05a7819740f020b85049d8247418ca01bd0237819b41d9e01e28057c199c1d2a00af0332403860126007f004183a540cca0de500248001c0cd6006902b1833740cce06590321819d40c9600df070f8081415ee0e89032d811ac16a2047303f182c641202066300f5819840cba0909032f4037e0cce0e9503328037c015f016100574037e0126007f074a819940cce02d7004183794009200070335801a40ac60cdd001781ae40cb20643033a8192c0cb607e3058c831e4172a065c8057c3a540cca0667016b8020c1bca00490003819ac00d20563066e81394005e01b5019782e5c19410093803f83a540cca0667016b801a4005e06b90024805b40002016702fa808d403d6007500588065c01260bb706c5402a60d4602288049c020c0c060e95033283794000e066b02b1833740eae0659033e819fc0c960af70744806f408d6060105a18077403be0663069c8194c01520c6500e3817f40cda00e10290401fe1d2a0665033380b5c01060de500248001c0cd6006902b18337409ca07570017819141b3a016d00b38197403d60b85055d831940f3206608034c020c000e066b0272800bc0cce06b9002483a540cca06590321819d40c960655065780ac418ae0c81002180b5c035e01bd00d48196c13b20661033181f8c129a0b75063c81bb41952023500f5801d401fe0197007b8326c0d3e03a101cb801a40ca60bb705ad814c2005f0667035c80124000e066b004183a540cca0de50017819440d12008101d38158c0eaa007f01eb80f74067e06450000802bc176e00930163819b41d6e03e906bc8398a012700490017802041bca0007033581d54010603a702b1801fc07ae033f0322802bc176e0159000080d0c0ca20689033381ae40cf6067f01a280f640cb6009305d58129410120966803fc001c0cd600490017802040eaa008301d3819440cce06b9074a819941bca0043016b835cc0d82007f00808069c0c890081874a804cc0cc9002f833381ae40092000703358020c1d2a066506f28190c0cea0757027280e8c005e0563066e8020407ae03dd019f80c7c066a033b032282a5c000200af039d81e04176e037b032e804dc00e60ba68040c020c1d2a066506f280124000e066b00178158c19ba0667002680e8c0eae06b9032c8190c0cea064b03068185c05ae0081032281eac067e03e1006f82edc01f2065b017c82c640cc2065d00d78316a01f3000700248199c009a002f03068020c0c2e0e95033280b5c1bca03a303358158c0eae0081032280cfc07c200df033a8192c0c86065903d5833740d720c110176808d40342066c806fc020c1d2a066506f2819ac0ac60cdd01d1813940cea067f032582bdc1d12047100de80c840f76066303d68353c1c8d0081874a819940cce02d70017801240c120083030b83794000e066b02b183374009a03a3027281ae4015e05f100db82edc0cb60bdf023b83a3c0352052d03368198c09fe05048017c199c009a008301d18001c0cd604e5035c801241d2a0665032a832bc05620c57002180b5c037a01a900178196c0cc60b75014982d14094a0afa8026c3a540cca0167014e819120093000703358020c1d2a066506f2819640c86067503258191c0092064503d580134067e0a0700408049c1dc60985032f81974013a0d7300c080664099a0c2c804ec19d40c8e064b0321819640139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f033381ae41d2a066506f2819640cf60643033a819fc0c9603d701ed80e9407320dcf03298013c0c9e03bf01e080ef40cda0133032d81f8c16320901032e8197c0dc60b2d05a782c54160e0a2503f081984047606ed01388098418ca04e301f381e5c15460851043d80c0c16910133874a819940cf601b5000482b8201ff00330034800bc0cce) (ReplayFast.packedGroup 1 0x1518201819b408b2065f063281f8201c300e10333403fe01fe00610019801fc000e066b0024801a40102075500418158c0ca2))))
def a10 : List (Nat × Nat) := [(23,0xf004c80e0052013), (25,0x1e008001c00a4042013), (36,0x1c00a4030013), (38,0xb504c81c40a2013), (48,0x3c012008003400e0052013), (52,0xf005a80e0052013), (63,0xf002080e0052013), (64,0xc005a00a4032013), (73,0x1e004901c00a4042013), (78,0x5a828012204f0268124030013), (84,0xb803c01000710340140060025), (85,0x9b030417e0b601c00a404c013), (87,0x46016a09801c00a4040013), (111,0x13607f83f41f20c105e02e016a0b002000e0052013), (112,0x11907802d010006802800e0060013), (124,0x3fc1fa0f907a033417809e04e024811407c), (127,0x78028010006802800e0052013), (153,0x150098034012406a0300148080032013), (168,0x7f03f41e80f007003601aa0d2068832418e0c404001c40d806102a00c0040013)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83032d8127c1d2a066500dc806bc037a0527033080e941e52084d0322832a40016013e80a8c020c00320009032d8127c00660049074a819940cf6067d001a800e4035e01bd0000832a4001606610322804fe07ce04430206404f60106001900048196c093e0081032881a240066000703358012400ae075503bc815841d2a066506f2819ec0cfa0643033a8049c000203690099c281c1e26033b019a8248409e2066106ec806bc01ff0099001d40026010206510344800cc000e066b00248006400ae075503bc8020c0ac20de5033d819fc00120111003a80264174a0d7303cb83764109a0b7101d28300c07ba07130057c1c6409e1008180198001c0cd60049000c8015c0ef2008302b083a540cca0de5027280e7c13de0c650038801a4015e01eb00588065c012600df00ee824e40102015f032f8196c0c8a043d024f8270c13ba06350667812340cd900df80498020c073e066b03bc83a540cca065903258050405920493024c82ce201270083033581de409ca09ef01cf81d540ac20de5043980f740e260719058f402060092000900198001c0cd60019002b801c400d200af003a807ac1d2a0665004181de409ca09ef0632815840eaa082f06f2819640c86064b00ee824e402ca016100ad8058c0cbe04d104e08216c0cba06450255812e4093207090327824cc0d5e0867003fc0af40e850071804183a540cca01b900da806f40cb6049f057b401a60032000703358012400ae006f0034802c403d60e9503328020c0ef204e504f783194073e056103aa820bc1bca065903258079403ba01d50336814d40a6e092b00a08037a00df06590321819d40c960159078f401a6000e066b00248006400ae0083074a819940222065b0093811dc093e0bff057b4015e01060561074a819941bca0655065780ac4010201b500d78196c18e20661001ec127c19c1003380418001c0cd6001902b0801241d2a066506f2819640c860675032583374008a00410021819440102083d03228287c074a03990329800bc00ea0099005882e940156084d0027800240016064f063f8196a005f0de500248020c000e066b000c815841d2a0665066e80204008a0043050380104007a0d4101a7400660092000703358020c1d2a0665032c819ec0cfa0643033a8192c0cce002f0034819440102068903aa8006405a602c700b5819b4006600ff002b82edc040a065b0036800d4013200b106ec801c4066e033d03ca824740f02077303be823d400fe065c8036c020c1d2a066500d7806f40352066105568198a00af0e9503328199c0032016b0019803fc058e066d0003819ac00920069004081d540ca2068900418190c0cea006f004c802c41bb20071019b80cf4123a0781032e8020c1d2a0665033380064058e066d032c8192c000e066b033a8012400d2008103aa8190c02d60033007f801bc01620071019b819440d12009906ec80cf4123a077d03b9823d40ac6079502a2831940f020235035c834cc045a0bab033d819fc0f2e013f003a8015c0cb602d30017834ec0cde013b009e81b3c0db2007f024a81294117606d50036401fe0cda00830003819ac0ac60e95029782a8c079e0b070725401c61d2a0665033380064058e066d003f8001c0cd600490034802040eaa008302b18379407b608cf0731401be0cea0e9503328199c0032016b0019803fc0c960643032c8015c0cb607e30163819b405a6000703358012400d2008103aa8020c0ac6002f035c837940cf6067d033f800d4007201af00de806a403b600010654819840cc606eb03838138c09ea0abb0296827cc0cba0399024a8126c0dc608f902a381dcc14ce06cd02268136406ee070b03a280c540f7e0557054d8197c080a03fd010f80bd4045a04c7017280186048a090e802bc00cc1d2a0665033380064058e066d003f801a40ca20689002480204005e06b90003819ac01060e710004804cc00ea007101d280fa200670e9503328199c003202c70336801fc000e066b0024801a40102075500418158c0ca20689035c837940cb20643033a8192c008a0041004980f6c113208cf03228196c0c9e0653073181f8c12020b190027808f40cbe0b17032e400660cce0007033583a540cca0de5032c8190c0cea064b003082edc040a065b000c805a402ce015700ae819140cbe065d03f181e040e120b3f057181bb407ca08030011c10a408250019833380184040a065b0019801a4005e00490003819ac1d2a0665032c8190c0cea064b007f81f8c034201eb000c806bc165a01dd032e8319417210019833a8199c00c20205032d8192c0c8606590019803fc0fc601a1011a81ae400d200990699808ac01060651034483764175600b1003a800fc04060bb7003f8001c0cd6004900408158c005e0e950330811cc0a4e0ab5055180e940ca60db703278069c066e033d01e780064162603e704f38054408760b0d032f400660c9e00ff0003819ac00920069004081d540ca20689033381ae4010600010011801bc00320057070e81ee4036f021b03364069e0ca60007033581d540106056306f2819f40cfe03db044c838f2034306670030808140cb6020305db800cc0106000703358012400d2008102b1800bc0d720e950332819ec0cfa0035001c806bc037a01a9065481984173e066301f3819740dc60150807fc01a4005e0667035c801240cf6067d0322800041d25006183338001c0cd60083074a819941bca06590321819d40c960061007f805a402ae015d00b08197c0cba065b03c081c240fc60b3f057181bb4100603e500b6c10a4022b0413020b8105201ff006100198001c0cd600490034802040eaa008302b181944005e0667035c83a540cca065903388195c0cf6067d033f8192c01fe0337019e803841ce20035001c8196c037201af00de806a41952000b03308198c09c60abb01f3819740dc60b4f011d8090c0f2e0bab00a882d24092a054702a28299c18ca06cd009d81b3c04ba025f008a405460106066102718196c0cce0e95033282a8c0822040d027a8117402a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67501d38049c028200010099404f60106001900048196c093e0081032881a240066000703358012400ae075503bc815841d2a066506f2819640cf60643033a819fc0c96013d00a8807ac00ea009905d281e5c1bb20b7104d38151c18ca013f00ee824e402be0445032f8191416ee04d703f1805fc09620b21019e80cdc0dda070f047e824ca027f) (ReplayFast.packedGroup 1 0x26706510344800cc000e066b00248015c0eaa077902b083a540cca0de5033d819f40c86))))
def a11 : List (Nat × Nat) := [(4,0x6802480e0052013), (12,0x7800e0052013), (17,0xe8068033c1960c9062023c110048), (23,0x11801c00a4042013), (25,0x6801c00a4042013), (30,0x8003e41e20d506482d4132078), (43,0x1fa0f106000a4032013), (48,0xb883380dc05e027813408c00e), (52,0x2d413205801c00a4040013), (54,0x3fc1fa0e803c0164032013), (55,0xf106082640a2013), (56,0x3f41e20c105a8164032013), (63,0x9403b01780b505802a811806801c00c0052008), (64,0xb503400e0052013), (73,0x1e20c105a81f0080013), (87,0x10007a03b017e0bc05082700f8013), (111,0x1e20c105a82040f8013), (127,0x9a816007002000c8058028008), (138,0x3e41a00c90630310110048), (153,0x3e41e20e805a026410206802400e0052013), (158,0x8003400e0052013), (168,0x23009803400e0052013), (182,0xf9068033c1960c9062023c110048), (219,0xfe07781c40de013)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70335800240eaa008302b1800040c9a064701d5837940cf60643033a819fc0d82013d0330836140356065d03c081e4403ba0c6502a182dc40f2e023b0080826bc01fa0c33015980cec066a0b6a809fc199c049601ef06e6404f6010206510360803b4000e066b000481d5401060563033a8192c0002064d0321819640c8e081301d58199c1d2a066506f28138c1576065d037182d3c0476023d011f8090c1d620b5f06f3832e401fa0c33032280d740dda0e25019d80cd4092e066d053c8247418ca07410099c256410d100ed804081944000e066b000481d5401060563033a8192c0002064d0321819640c8e081301d58199c1d2a066506f2819ec0cfe034304d2820f410820027032281af41b0a0a4f032e8125c0e1202f7017881c7c01560e2703cb808ec03020d2906d18327c0cd900ab833581e040eaa008302b181504090e04f08040c001c0cd6000903aa8020c0ac606750325800040c9a0643032c8191c102603ab033383a540cca0de502728211c010202c7016b819b407ba0eb7075e83b141e020e668040c191c0cce00830003819ac001205630682800040c9a067503258190c0cb208130423806141d2a066500b081d5407560de5004082f2407ba033b019a82a5c0d5a0781011481974047a0d850733811d4071a09568040c02040c8e066700418001c0cd6000902b183414030a04e5074a8199402c206750325800040c9a0643032c8204c0156066d061f803b40cc20d8500d581974170a0111863280774049601f30131403b60c8e066700418001c0cd6000902b1834140002064d033a8192c0c86065904098211c0e4a04e503aa80eac05fe0475061c8255c06fe062101c38141414f500ab8041800040c9a0de50004819d40c960643032c8191c10260df9024e8125c0cce000703358158c1a0a0185074a8199419f60c51032e8361408ea0a8d0310830e20103064703338020c000e066b00048158c1a0a00010326819d40c960643032c8204c108e0185027281d5407560e95033283794068609a5041e8009c1c220645016b8361408f202dd032e819b4170a0b67063280126021a0d288004c191c0cce000103268020c1d2a066506f28195405ae06bd00048196c18de04a50711400260cce0655035e83a540cca02d703238000401060009002482edc1c5e0e228024c3a540cca066700b0819540d7a02d7033a8192c0002064d03218196410260049032883214047e006980808373200930e9503328199c0caa02d7035e805840902000103268020c075600070335837940cb2064b03ab8334c092e049d0024819b40ab60cfb0628829e40cba0c6506c28077403660a7a8024c020c0002064d06f28334c093a049703928199c0caa06bd074a8199405ae067503258190c0cb2081301d58001c0cd60d3b0337819cc187e0843011f8040c045209af03c982d3c197206ad036f80844043206ed045d8193c1606000b8397824fa00130e9503328199c02c20655035e80b5c0cea064b0000819340c86065903238204c010603ab0003819ac1bca067b033f8011c1bd2064505278009c176e0497024e836140cba0709017880bdc086e065f0004819440d82000b03368156c11f20019001d8389c0a0e0797011d80404135e08f7010f831040aad003b833581e040c8606750019c151c10a2002f83a78282a00330721038d81c7c0aaa050d01954002e0caa065103608199c0d7a0e95033280b5c0cea064b0000819340c86065904098020c07560de50695808ec047e0b5f0712823da001300830000819340cea064b0321819640c8e0813032a83a540cca004701d5819141bd20a4f024e8125c176e0667035e8001c01da0cea8000c001c0cd60083074a819941bca0659033d8190c0cea067f0325801240032056103bc8015c0eaa000905db800cc0cb60069032881a24005e000b00f5800fc01320ba503cb82eac1bb2027b05b88151c18ca000103228270c088607e30113800ea0003065b05db8020c1d2a066506f2819640c86067503258000402be001f04e18110c0fc6003b81128135c03ba076d00d7806f4035206610551810340cc60785027d8237a006b03a703d14002e005e0033032d80024000e066b000c81de401060561002483a540cca067b033e800ec006a003900d7806f400020ca90005819840c8a03e704e18110c13cd003b8017800cc0cb6000905db8001c0cd60049000c8015c01060561074a819940cf6067d01d38049c08ee000105ff800ec0a4e01af0592400be00d2065100198196c000e066b00248006400ae07790041815841d2a066506f2819640c860675032580114008200430017820f40c8a009901d280e64138607e3044782e94161207d48034c00cc0cb6000905db8001c0cd60049000c8015c0ef2008302b083a540cca0de5027280d8c00e20093006f801a413de0b6f066b8319403d60b770027c089c03b90033800482edc000e066b00248006400ae075503bc8020c0ac20e950332837940cf60643033a819fc036a0205042d8135402ca0431032f800cc0ca2068900278044403d6009905d2835cc0f2e0bab06ec82dc40a8e0c65049c8079403aa066d02a683c4c143e0baf003ac0cf4066e08d48027c00cc0ca206890003819ac00120bb706f2801240032005701028216c0eaa07790041815841d2a0665033d8190c0cea067f0022801040086002f041e80f6c0c8a00990058805f4073200ab021f81e5c1bb20653032e82dc4134e004f06168193c090a09428019c3a540cca0007033580024176e0de500248006400ae0205042d805940ef20083027280d8c01be09ef063280cba001300070335801240032005703aa81de401060561074a819941bca0659033d8190c0cea067f0325800cc010206510344800240cb6049f009e804cc02a2003f003a80264174a0d7303cb82eac1bb2027902a3804fc0c8a09c3022181f8c058e04d703368152c11f609cb02a682a8c11fa0a1f058581bb2027f008300008057c1762001f02fc8270a0267013d0041800640012065b024f802040265) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4970294404f60012064706f28020c000e066b007e8281c067e0645019a80cec0ac60755000081934075603dd074a819940cce01610040804fc01da067503258190c0cb20813027183b14157609210336819740e760b4f033b80d840466023d01248007c1cce0bbd01a6829ec0dda01b3076383baa01fb0e9503328199c02c20081009f803b40ca2) (ReplayFast.packedGroup 1 0xb3c2a4c01560c6503368389c09c20543027c80724035a079703a38198c016a070f03098237402a3))))
def a12 : List (Nat × Nat) := [(0,0xe0052013), (4,0xf006000e0030013), (5,0x7e83b01d60b505802bc118085), (12,0x10007f83e81f20e905c028013e09904782200fc018), (23,0x3f41ba0cd05e827812408a), (25,0x2000fd07d03d01d80cd04f024811407c), (26,0x8003e41e80e80648304132078), (29,0x4001f40f406682780f8013), (36,0x1a20cd05a828012208003f81a00c205c0248060026010), (39,0x2c00f107002000e206903081700b0020), (52,0x5c02820f005a02000e206802800e0060013), (58,0x3fc1fa0f407883041780a1049024411407c), (64,0x1e00b502480e0030013), (85,0x3d019a0c105f82780f8013), (118,0x7802000d004901c0084030013), (126,0xf004001a009204101c00c0030013), (136,0x3f41e00e006e82000e206803081600a004101f00e0060020), (153,0x14c06a8330148099046022010a06c02e0134092011), (158,0xf006a82000d004901c00c0030013), (159,0x16107802d010006802800e0060013), (168,0x8003e41ec0e706c02e0152078), (179,0x2c010007e83e41d80d406683081820bf05e02e01680a90510278138099049022810007c030817c0ba05001c00d406402000c0050026011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x219010d82e640c9e07b901e482afa010304750720400e60c8e0001032a802fc0ca60643032c8192c0cea0083000380324126206ed01858199c030a0e950332805840d7a02d705be800e4047e0249012582f54177a0081059d81be416c500078041800040c8e03ad074a819940cce0161032a81af405ae0de5032c8190c0cea064b033581b840d86000703268204c01620651005b8194c10aa0bd901238092c028a0475070c8012c178206ed017e8010e14d60ac5032e8010c0cc500b1833a8192c0c8e0643032c8193410260083000080eb40caa0e950332837940ce20683033981a1419a60bd9011f8092c0102004706f481914021a002703fa402060caa06c3074a819940fce0d0b0330801b40ca5000783358020c0002064701d683a540cca066700b0819540d7a02d7032c8190c0cea064b006b802fc0192020503298194416fa0249012582ef4007208110330813a408ea052d02b5801b4102600068036c020c0c8e0475017f80004075a0e950332819640c8606750325825541c1a06ed033183bd4008701a504e9400e6000200c903288035c0cce06bd074a81994008e0de90004c09440c890007874a819940cce0161032a81af4040a0b7d011f808cc000200c90328802fc0ca606c303708020c0c8e03ad016b819640c860675032581eac001e06450023828e4037607fb04d083104034a007b03318193c06aa09748000c020c1d2a066506f2819ec0cfa067f0003819ac0002064d0004815840942008103aa80e940162064700218024c10e603dd03288011400da0797004c802d41ce20039032d80b6c1ca20e670437401b601020083000081934074a00090003819ac0eaa00430439815841bca03dd038c81de41c4e006c8021c020c0002064d004080e94001204a1032c8190c0cea064b00218196c10ae0e81076f4010e01620647074a819940086000700408002401060001032681284074a01410335815841bca06590321819d40c960e7100f5800fc01320de7063180d740f9e000d0322829dc02be0e6b032e8224409ca0c6505c2402c601060001032680204074a0007033581d54001204a103bc815841bca06590321819d40c96061507418204c198e0a07019d80cd41e26035d04378399c09e2068f01e9402060106000103268002409420e950332837940cb20643033a8192c0caa0e83032380ac4192e0c8900da806bc037a01a9064681f3c05de065b03308198c00d3040d04898229a0013000103268001c0cd6008306f2819640cf60643033a819fc0c960069032d831bc094a08570328800240ac6075501d28394410c2035d04378193c0e76068f00b380f5c07ba07190733802d40f2e0dd90036c2dc40e2604f08004c000401060de500348196c18de0651033a8192c0c9a0643032c8215c094a000903338001c0cd60e9503328195405620cb500218323c05ae06c100d7806f40352006d007b819840cc6066d00818040409c60e3506f3814ac16f2039b07128194c18760c3c8034c00240cce000103268001c0cd60083074a819941bca067b0321819d40cfe01b501588158c0eaa03a5003480b1c05ae0105033680f5c07ba09b301d980f0c008a064f073881acc0132017d0040819440f2e0bab071382ebc0156033d032e823fc1859008180048001c0cce0e950332806d405620083000081934074a00690082837940cd6075502b180b5c07ae00450738802c4007e03dd0163819b4078603c5075b819640c8606750325813941dfa00ab03e78003419b500698041800040c9a0009074a81994036a02b101d28001c0cd6075502b18199c02c20de5032c819ec0c860675033f8192c00d200e101eb801141ce201eb004c802c4032e01dd063280204176e02010076819440f2e0bab071382b2c0f9e0ba505d7403b60106000703358158c00020e95033283a2416860f248040c00241d2a066500da80ac400d20de50003819ac0eaa0083000081934074a0563007080f5c008a0e71004c8199c02c201eb00ee83194010200b1011a80f7404520bd705d281acc108e064f05248399a01c300690041800040c9a0009074a81994036a02b101d28001c0cd605630333805841bca06590321819d40c960043035e839c4046a01eb001f8026411220de706328020417b2035d03e7800340c8a0aed071d8197409ca0b848040c001c010606a70697401a6010600010326800241d2a066500da80ac4074a0007033581d540ac60de5032c8190c0cea064b0409801a4176e0cc7043080d7410de064f00b38281c07ba0e6701a180cfc01620c448034c001c0cd60667000483a540cca01b50158804f402c2008306f2801a4140e0343019f81914175a0003011a800fc17a100698003819ac0cce0009074a81994036a02b1009e8020c0002064d01d281d5402c20de50021802040ca200e1036082eb40c8a033f0758801a418650081874a81994008606750325800040c9a0643032c8204c010602b101d28001c0cd60563027281c940c1a08470498830e40dda06610659807c419450009800081934000e066b0041837940cb2067b0321819d40c96064701d58204c0012056303aa802040cb60c6f05378129408ee064f05f080d7410de0deb01968059c0e760727019d80cd415a603068040c001c0cd60667032380024027a075500418158c0cea064b0000819340c860659040980eac1bca00810082803b4176e0cc7043080d7410de064f039d81a3c02ce0a0701ee8399c06760335005a8376409e101678321819640c9606750000819340e4e06ed073f8379a020b066b03aa8020c0ac60e950332837940c860675016380b5c0cda0a0701ee80f0c0676033f0549819140cba06e3009f81984185a01bf00828061c10d1013f83358020c09c60ec4809ec020c1bca06bf035e8191401fb033f0503403b601da0081032883a540cca066700b08001c0cd6000903aa8020c0ac6000103268191c07560de5032c819ec0c860675033f8192c027e00fd050380f740676033f019a81914027a066106c2806ac0f22065d00ee81e0402cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa050124811240cbd00e1800081954017e065301858199c030a0e950332805840d7a02d70041819640c860675032581eac001e06f5037c8191401da0229007081aa40cda0b99027b83664157d00ed83228194c0caa0083074a819940466023f0124828cc177a0d968070c191400020655005f8194c1d2a06650333805840d7a02d70114826bc0d52) (ReplayFast.packedGroup 1 0xed80c28020c000203ad074a8199402c206bd016b83794008e0de906b281914060a047106c2819741986))))
def a13 : List (Nat × Nat) := [(0,0x70013), (3,0x1f80f00600124030013), (4,0xf005a82800fa0780180060026010), (28,0x78030016a07d02480a4030013), (33,0x2c00f9070035416e0a904c825011008504001f40c20500248080030013), (52,0x7403601ae0d506803241840a20490228110048), (54,0xb0035416e0b504402000fa0500248080030013), (64,0x3e41d00d505c02dc16a0a004c81e0068018), (88,0x30016a08003e81b00a004901800a0030013), (112,0xf006002d41320890438124052013), (118,0x7802dc16a099044021c0e20490208084030013), (126,0x3f41f20c10580264122040), (130,0x6082e013208103e01c4092013), (158,0x1fa0c104c81c4062013), (159,0x3fc1aa0b804c81f0080013)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37a80a0c19d40c960643032c81eac0c8a000f04098001c00020653005c819440ea2005b0333808141d2a066500b081ae4010603a9069d819bc0cd606e105be81fec046e023d015383b2c00d60ce7033681a3c0d3e068b0135835b41a1e08190330402b60cce06b90323800040106000701d483a540cca06590321819d40c9600f500798035c017e00c90329819440ea2004d00568196c0f4a0477001c8352417de0661037680f5416620101008681b840cd604e5057b814440a59010d8041811dc0002000701d48199c04560cf706a9836fc0cd90101874a8091c049600e106d6402b60cce06470000803240ca2004d000381d44017e0653006b803cc01ea06b9004180ea41d2a06650321819d4040a00ad0335813940ac60141008680404169e0229019d80cfc066a065d035681aa40c8a091d05c282e640cda0da500f4813e2028300830003819ac0ac6065102728199c009a0751000080ea41d2a066506f2819640c860675032581e9402820207032e82e141b4a0323042080edc015501418687829ec19c200db83b383452015b066701028191c000200c9032880134000e0751005f8194c01ae00f3007a81ae401060e9503328204416fa0661011b80924049604e9017f811d400da0d3505de80f541519000780008020c0caa0007032d802b401b600d50060839440ca500ad80038196c0cce0655035e83a540cca02d700008020c0c8e03ad0056819341ca204a5072c8194a015b0007032d8020c0c8e0477033a8192c0c86065903d280004075a0e9503328199c0caa02d7005f8032417de065303288012c009a00390330802b41a8e09310272819b40dda0d530070826bc168a0b7506ab4038601060e9503328092404960d6903c88072403a20b348056c001c0cb60001032a80324017e0653001c819840cce06470328801341d2a0665033a8192c0c86065903d28020c08ee0bef00258035c075a06bd016b819c40d0606730342819ac0dc207f5005682df419ee00e105a28149c09ee056a8070c19540d8606e10000803240ca200bf03298020c0c8e03ad035e83a540cca02d70668826440cc602a1056280c3c17aa0b3b06a5402b60caa066b0361819d40c960643032c8191c0f4a0083074a81994047e0249012580a9c17aa0d6903c881fcc10320663015682b140cda02fb024780126120e06ec801cc194401060647023b819d40c960643032c81e94000203ad027480bfc12aa07d105d94001e1d2a06650003806d405610007874a819940cce0161032a81af405ae00010041837940cb2064b032380eb4000e0039032881b04019a00b700648194c0c9a0cc705db8125c093a0049005680384045209af05a781ab40dba06df032e804b40cda055b027b823e401da066100d5805040c9e03c702628155a0283064b032c819b411f2008302ad834ec0cde021d010a808840cbe08bb02ac8155c08360a2f0391828a41e35012d8041819341bca0cc7024e8125c0cea064b03218196410260d3b033780864042e021b01088193c0cbe08bb047380d2c0e5e072703ed80daa01db055b027b829ea01c300830326837940ca60cc7024e8125c000203ad032a83a540cca06590325808fc0492024b007d82ef41c9a0b3b03368156c11f20a7b02aa81efc0cc2065f0058c073c0f2100ad86f2800040ca200c90323802dc0ca60cc705db819d40c960643032c819341026008301d6839440d820e9503328199c02c206bd016b819ec0cfe004706f481914004e066106c2806ac0cba0709017b827fc0cbe007d033181124038e01170124807ec0332019f00f3804b40452017105c1401f608e208ea8024c379400020655001c8194401920647005b8194c198e0bb7032680334000e008301d683a540cca066700b081af416fa023f012380924028a0bbd023a829ec1c32055b0025819b41c9a0bd4801cc001c01060001032380eb41d2a06650333805840caa02d706f2819640c860675032581d5c09ca0185001c8193419a6081303928125c093a0361003e801240ca60b65069281bb40c9e02fb056280dfc0cc6037101c38069414ce0a5f0552814740cda0541010c836a200930667001c801f40caa00070024819d40c9606470321819640c9a081306f28020c000203ad039280d8419a6049d024b806141d2a066500b081af405ae00b7061d802b412620c3903768361414e6065d03278314417ca0d10803ec3a540cca0161032a81af405ae06e10058401260cea064b03238190c0cb2064d0409837940106000101d681c9406c20cd303338061409ca06bd074a8199405ae004706f481914004e0e1106c2814940a3a065d012882e1405ba07090632819b4009202f0801cc191c0cce018500418001c09ca0757000080eb41d2a066500b0819540d7a02d7032c8190c0cea064b005f803240ca609310376800e401c200ed0081819841b0a065d0086808a4135e06a303548040402820645003e82e64032a0bbf055f405060cce0e9503328195405ae06bd011481a9c135e07810041837940c860675019c80ccc123a066d065d80864043607910327828ac03e60b3b007d401f600020655005f8194c1d2a06650333805840d7a02d7032481a0c0ce60685032280014173201e9003982afc0f22006b059d80acc06ae06d5003e8276a02030e9503328199c02c2064700c280b5c0d7a010d011481aa401060001005f8194c0c8606590325819d40192093103768040c1b0a065d01858379413d601010238807a403f60449032f82814173206448086c191c0cce0185074a8199405ae06bd004180004017e06530321819640c9606750064824c40dda010306c2819740f02066100d5803b4061604e503ab80eb402c20249012582ef40202079100ee8319411ca066d027c80724039a01d101968198c0f42065e8081c11d412a901018000802fc0ca60643032c8192c0cea0647004180324126206ed007680c2c0cce0185027281d5c1d2a066500b081af405ae030504f58361408f204f9032e807740cda0781007bc319411c900ed8323803b40ccd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3430766819b4039207c703314059e0c8e00ad00a0800040ca600b903288016c1d2a06650333805840d7200070041813a405fe0305054780d0c067e07fb03224050600020653005c803140cce0205074a8199402ce066b01668050202cf067503258190c0cb207a50003819440ea20001004180ea41bca04e502b1820f40646031b057b814b401b6) (ReplayFast.packedGroup 1 0x59e0ea20667010283a540cca0161035c8020c07520de5032c8190c0cea064b037082df404960167033082044102a))))
def a14 : List (Nat × Nat) := [(3,0x3c0180013), (28,0x1aa0c905b80d0030013), (36,0x3d81bc0d706483081440990490228108056), (62,0x7c835c1700b70500264110018), (86,0xf002080a4030013), (88,0x160070037c10006102a814009e020), (109,0x3dc1e00e906402d414a068), (112,0x5c41920b704c821c10007f02a8140040013), (118,0x7f83f41f20d505c02dc132078), (123,0x7f83f41e80ec05e01f00c205d), (128,0x5c42000c906082dc16a09904382000f00550280080026011), (129,0x7c835416e0b504c822010e018), (134,0xb803c01920b704c821c1000780360140060013), (150,0xb704c81fc0e206f0350190050013), (160,0x7802d81320890248100052013), (179,0x1e00c105b02d413208804001f409204001c80a4030013)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67503258190c0cb20009032d81e940106047706be80cfc0c8a0343000080ea40cce0e9503328091c049200e100dd82cf416860b448070c001c0c8e0051033a8192c0c86065900048196c0f4a0083023b835f4067e0645019d80d0c0cce004d074a81994059a00010141805bc0cc201a3033182b1405f606ed0080803841655005183238020c0012065b023b802b40cce06b900008001c07520e950332837940ca600c5005c819440ea2004d0028813940ac6083d054e80f740a5a033b019a82edc19da007b0673808f404520b7d0356813c200f70001004180ea41c6d005183338191c00020653005c81944009a000703a8803140012065b004183a540cca066b002880d0c0676033f0322801ec176e006500fe807fc0272014103308061c0cda055f022b8338c0cc50187874a819940cce02cd032981ae400020d3b033781a040cfe0d6d03c9826ac0d9a024d01328231419cd01418003800040172065103a8803140c8e008300048196c08ee067503258190c0cb207a501d48199c15ea091f037681c0c061a026703f4404e60c8a0e9503328199c059a06470000802e40ca2004d00628020c0012065b023b819d40c960643032c81e940d72000701198092404960a77032e82504091206ed05ed80fec02de066303f98198200f700070323819ac00a2033f032280cd406760343074a819940cce02cd0370800040ca600b90328801340ea2005b00628020c0012065b023b819d40c960643032c81e94015a06b901d4819c40d060673034381a1416fa01bb011e8092c054e016f0673819840fea07f303c88198c0a02007b043f814b40f8a0e27036582074055206e90336820ac091e0981032781fe40117028d00e9401ee01060663028083a540cca0667033580b3408ee0001000380ea40abe066d00e880aa40856081d0713814aa00a30e9503328199c059a06e10323800040ca600b9032880134018a008300048196c08ee067503258190c0cb207a500568001c07520de505fc8083c0f360cf702898198c047a0cf3067340026015a0667035c8191c00020083000380ea41d2a066506f2819ec0cfe016101028059c028200090328803440d12005103358158c0eaa083d075b80f740686033f033680ed40c8a064f00028086407b209af0119809240496001f05de813e40d4a0e4e8028c00240ca206890000802e401a2064700b3805040cce0205074a8199402c206b900418001c07520659033d8190c0cea067f032581b8416fa06c50119808ec048e0249004880514177a0e27012c811d40a5a0aa302af8022c12fa0343019f80f440c8a000503e58291c0cf2065d00288290c06b60f188028c3a540cca0667035c82df40466064504d0819b40586023700008020c000e03a9069d819bc00d60139003d8086400a6005104ba8061a02730645032c8190c0cea064b0327839141a420731078c4022e00020009032880344010606c5033d81a240cfe0e9503328199c02c20205035c82df40476009107138001c0752064700b38050404920bbd01238051408ea052d011b802e40cb20643033a8192c1026000f00358022c07a2031901c88014c06aa064e8045c199c0dc2064700b3819d40c960643032c81eac0c8a0e95033280584011607cb034b808140d720b7d01198003c13420a7704098020c0282024905de8000400120651006881b140cf60689033f808ec01220e2700038091c028a0475055181e9410620237003580ea40a5a055f033680964058600b90056834ec0cde0139039980f341c8a0a11003d8086400a201878331835b402e301c9015b404e60cba008300038000401a20e2701d4811d40a5a055f03368093c04b202c3011c8199c0dc200b9035c83a540cca0de5069d819bc0c82065703438190c0cea03df05068268c076e03bb01d78193c13da070f010c801440cbe0419050a835b4118602b9015b804e403920277013a4022e0cce0205035c800240ca20689000783a540cca016105be808dc0cea064b03238190c0cb20813003581e940f56008300038000401a206c5033d819fc04760091071380ea402ce0141012482ef4048e0145023a814b40abe066d0125809040dc200b9005680d0c0116073f039e80f3414220663022480694104a01c906c68197a0117000701a1819140002008301d48199c1bca03df050680eec0c9e021906cf8006e00360077803b822f20013064700b3805040cce0205074a8199402c200ad035c800040106000701d4837940ea20af10004813940ac6083d075b80f740686033f033680ed40c8a064f000280864135e023301248092c148e0bbd027c819740a5a00ab0141806ea0013064700b3805040cce0205074a8199402c206b90003819ac16fa024701258022c00da06610408806ac06860d8f00048051402e1006d83238020c00da034301824022e1d2a066500418191c02ce0141033380584040a06b9033582df404920bbd01538091c0dc20001000380ea40cb20643033a8192c030e008b00478034401720145057c80a5409d202ff023a82a34038a0a13022980c6407a206f305b1806560df206ec80c3c19d40c8e064b0321819640f56064500078204c1d2a066500418059c0282066700b0808140d720b7d012482ef40466000700568379415e20751000080ea402e2081103f5829dc03760661002d819740506047900d280bfc1a1e0a8d04d18198c0e76030f050d80f441dd10171874a819940106064700b3805040cce0161010281ae416fa024905de8092c0dc2000703a8802b4000203a906f2819640ce20683033981a140c860675032580d0c1d9603df0506819b40c9e016b033081fd403560815041b807440cc6047106bd405ae05fe0475060d8343202cf000100418001c07520667074a81994059a010480a0c001c00020653005c819440ea20e9503328199c02c200ad03238020c07520de5032c8190c0cea064b00a0819ac126204e502b1820f40dda03dd01a180cec067e0335057281914015606ad0184405060c8e00ad00a08001c00020653005c8059c0ca1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2fd03768241c07f60d21037f8329c03a205ad02c9815e40b1607b100f0816cc088d00e1874a819940cce02cd0370801440c8e008300048196c08ee067503258190c0cb207a5035c80004000e03a90026835f40686033f03228038404520cf705f1801941b7e010d033681bb405f60a7d0562819740cc60aed00e4807a40f6100e180038191c00a2) (ReplayFast.packedGroup 0 0x4060b820663076a82b1412ea))))
def a15 : List (Nat × Nat) := [(4,0xf002480a4030013), (13,0x2e206c01e00c005e027012008402200f), (40,0xf005b00a4030013), (54,0xb003541820b705a822010007d0280124030013), (59,0x17103600f006002f013809001e00c), (61,0x7b83d01b00c103c01dc06e013), (69,0xbd83780fc05f02d015809c01e), (112,0x1e00b503e80a4030013), (128,0x1fe0fe07e03ec1ee0ec07503a01c80e2070037c1b80db06d03501a00cc064031016007c83d81e00e006a83241840c105f02e016e0a8051026412408a04402000fe07d03a81c40d806102b014006c0290100060026011), (179,0xf004c8204092013), (181,0x1f20d505f82e016e0b50500264068018), (184,0x17e07f02000fe07a03701840ae03e), (202,0x30814e0a20490228112084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70004800040ca6066b002f81944016e0249033383a540cca02a7057c8198400ca033b01a18020c08ea02c30125808f4047600bd036280b340dc2067503258190c0cb2064d04098050407520de5069d819bc0ce6067b033f8196c0316019f024b812740042066d004680244184202590127803840a5a0123003d807240cc604ed043a826fc11720059014b80ae4038600eb00738197407ba064f039b829cc055606ec802cc1b2c1d2a066500e68197c0ca6064d00008020c07520de5033e8190c0cea067f01448061c055a00a5061d8016406c2064f039d81cc4128604bf04714008601060009032680004000e03a9033a8192c0c8e0643032c8204c0cd6005f011d819440cce0e95033280a9c15f20661023a8067c093a0497005b8092400ca033f032281afc0686024b0119802f40d8a02cd0370805041bca0673033d80634158e0295034781a840386036100108197418760e09015581bb40e02070505398193c0ff2065f00d080694133e01cb04dc812f411ea076300d3c13740a5901a182678020a031b0001005e8020c07520e950332834ec0cde0681033e8389c04b2024f0296801ec09ea04eb0331821d4034a08b9008d80632033f065103628193401060de5033d80d74130e068f05634062e0cb600070323800240002065303358017c0ca200b701248199c1d2a0665015382be40cc20065019f80d0c0106047501618092c047a023b036280b340dc2067503258190c0cb2064d04098050407520d3b0337819ec0cfe055f01e8819b4015a050b00468024404b200e1009180744030e029700e18075c0392065d00418191c08ea067503258190c0cb2000903268204c0002000701d4837940ce6066300c580d84055606ed03808064e0e0a046480c5c198c0cba00830323811d40cea064b0321819640012064d0409805040002000701d483a540cca0727055c81bb4061a0a5280c3c3a540cca01cd032f8194c0c9a0de5069d819bc0cfa067f06b680ab4055200a5061d8016406c2064f0398805be06da0139817580dba0247066d074a8199403c201018147822d201c30211010482852011b00830004819340002000701d4819d40c9606470321819641026065303358017c0476023d03288199c1d2a0665015382be40cc2047500568125c176e00b7012480194067e0645035f80d0c04960233036280b340dc2014106f2834ec0cde067d033f81a3c0d42008d034680d84003e029906b6830ec0422026b046080294024602ad04cf402b6000206530328802f40c9a008306f2819640cfa0643033a819fc0c960861043780d740c9e0c3b03478039c184200a50138814aa00cb00830323811d40cea064b0321819640c9a0813000080ea41d2a066506f282a141bd6086d0194812940cc602fd032d81bb40e020361039b83b340cda01c906964017e0c8e067503258190c0cb2000903268204c0282000100418001c07520667074a819941bca0cd3042382edc00be0b7d035f834140c8a051d019f8384200bf0007033a8192c0c8e0643032c800240c9a081306f28334c108e005105db8020c18de065b039281d441d2a0665033380b3402820001012581f9c0cc2047506878257c017a033b019f805bc037606448028c191c0002008301d48379401e60343015182fe20013064700008020c000e03a9033383a540cca0de5032c8190c0cea064b035c802b40012065b03d2801440282010102b181d54107a0eb701ee80d0c0676033f019a819b4077603af01da81914058e070f03278086401c201390328803440d1201870115826bc1bb606a905db8019400be065d055e8311a030f066d0041811dc1d2a0665032c8192c04760249012580b0c1bae049505a48375414b60661063281d740f220d6904f2807340cc6065f01878056607e60466809cc1d54010605630323811dc0cea064b0321819640f4a000101d481394152e00ab03b98197418d20283013e83bac1c1a0f068070c199c1bca000100418001c075200510056804040eaa0eb703368158c07ba03b50327808641d2a066501638191c107a0335019d80d0c0cea064b0321819640012065b03d28050408ee06b9033d819fc0dc200e101158194404760249012580b0c01a206890362802441ba6025b06ea8198202030647033a8192c0c86065900048196c0f4a014100288020c08ee066b0080803840271014180038199c02b20e9700bf404e60cd60651036281a24000200d1074a819940cce02cd037081ae40106000701d4834ec0cde067b033f808a419ee01fd00ff836fc0cda079306b6828540122010d814f80a620203066b0070819440d8a06890000803441d2a0665033380b3400a206470041800240cb60477033a8192c0c86065903d28001c07520d3b0337819ec0cfe023b01248092c054e02c3004882be41c4e025901278198412fa0343019f8191402be010106e982aa40a5a0495024d8198c09ee04ef028182d0c0326066d043a807841172028f010880aea020300070323819d40c960643032c800240cb607a500288020c08ee066b0070819440cce0e95033280a9c15f2066104be80cfc0c8a015f01a18092c04920681033e8157c0cda01010285813fc0a0604fd0331807240f62018b032e822840912065f01ff81ed20203008300038157c0cda067503258191c0c86065900048196c0f4a0051023b819ac01c20651033383a540cca02a7057c8198412fa03d1019f8191402be03430362819ec0d12067f011d802441c4e024b0000802e401a202cd035c80ea40a5604a50080807240f6201e1032e8071407c6087b017e80c5c0dda039106a983484194e0ad50327830d40cbd01018041800240cb60001000380ea40cd600e10328803440c8e04770362819ec0d12067f011d802441c4e052b02528163c0bb2066702af819b40fe2067503258190c0cb207a5002883a540cca02a7057c8198412fa03d102d28179c067e064500af816ec0afa034302c3835dc0b7e024b005c8166c0bb60599016681b840bc605c702ba816bc015a05a702c1816840201) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cd0323819d40c960643032c800240c9a081300a0800040106000701d4834ec0cde067b06f582edc094a0b7d04d78196c0d3206bf00708009c158e006580c08051200b3065303358017c0ca2067503258191c0c8606590004819341026000100418001c07520667074a819940476023d015382be40cc20475002c81294015a0b2b00cf401660c8e) (ReplayFast.packedGroup 0 0x8d874a819940cce))))
def a16 : List (Nat × Nat) := [(4,0x7800a4030013), (16,0x17108003fc1f80f002480dc030013), (40,0x74830416a0a70440084030013), (44,0x2e20fc07802d8030013), (47,0x1e00b503e80dc030013), (50,0x26a0d403e812406a013), (70,0xb803c01b00b405001fc0fa03c01b80d4030013), (112,0x1c0c0fe07d03a81c40de035), (128,0x2fc0fe04001fc0fa07503701780ba037), (134,0x9a83f010007d03d01d00d803c), (145,0xbf05801fc08003e81d40dc05e02800dc040013), (156,0x77833c17c0b005782a814c02e), (160,0xf004c82200a2013), (172,0x7b03601ae0d2067832412c056), (183,0x33c17c0b005782a814c02e), (201,0x7b03781b00d7053825810e056), (207,0x9a04001d00d806a82e016808803e80dc050013), (211,0x8003e41ec0f306c0354170078)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34301258050402ce006d074a8199404920bbd0161808ec0d8a066d0370837941a76066f033d80284013e0a25032f8017c06c2068f039382b1c0dda00e1009180c2c039201d103cf8198a00bf067503258191c0c860659040980d34071e06ed0021c0bf41505003b833a8192c0c8e0643032c8193410260de50328800ec148900218335837940012064700138331c176e067503258190c0cb2064d040980504000e0001074a8199400420b7d007880632004300830013813dc000e03b902af819ac0c8e0009000080ea41ca2065b00b3819d40c960643032c8193410260141074a819941bca0247012580084148606ed039380d840076014504be80bf406860042801dc191c0002008301d4819640c8606750325819440ea20a588013c191c0cea064b0321819640012064d040980504000e0083074a819940d02067d03298009c0226003b0238811dc08f20663032d8059c00be066d027c8072404da0f0a802fc3a540c8e0083001d811dc0cb6016700038009c02260665023a8081c0cba005f03aa8158c0ca6000101d4837940c8606750056802dc1d76083c801dc00ec000e064700138044c00be0667009e81d54010605630329819d40c960643032c800240c9a081300a08000407520e95033283794027e066d01638061c016e00bd041e80f740676033500d682edc094a0497024e826bc0452065b010c81ab40c9e092104a180ec40cc208dd00d583c6a035b008302b1819d40c9606470321819640c9a0813000080ea41bca067b066982f8406ba0527054181c9c09c6030680c3c3a540cca06670163800ec004e0647033a8192c0c8606590004819341026014100008020c000e03a906f28194412620cd3039281bb4176e0a7305f5826ba027f005f00418001c004e05630329819d40c9606470321819640012064d0409800040752066706f2819ec015a00b7005e820f4027e0d09019d8061c020a065b025282f84035a035c80c3c199c0c86067503238001c004e0083000080ea41bca06530056802dc107a033b03aa8017c0ac603dd019a82a4c0cba06e3005e800ec027a064b032c800240c9a081300a0808a4176e01868056c017c0c8e066700038009c027a000903268020c1d2a066506f28194418720c6f06698196c176e0497024e8059c1b0a0cf0801dc001c0c8e00270089819d40c960643032c800240c9a081300a08199c1d2a06650125802b40076066d0163813e202270001004180ea41bca00f301a1820f200770083000481934000e0647033a8192c0c860659040980504004e023d0125802b40cda0e9503328199c058e011302528196c093a049701238017c0eaa056303298000407520de5001d802dc107a03dd01a180cec066a01bf0330830b40356065d00ee802ac18ca0ade80dfc001c0c8e002700418000407520de503298002400be02470326819d40c960643032c8204c0282023d0125802b40cda0e9503328199c058e011302528196c007600b7041e80cfc0c8a0335019d80d0c0ac6075501ee802f404860233027182aec124209df032e81ab418ca01bb8576804ee10d201258092807720077075500418158c0cea064b03238190c0cb2064d04098000407520e950332819fc0ca20c39027281c94108e0c2d01be838440cba0805019a800ea0227008302b18194c0cea064b0321819640c9a0813000080ea41bca067d033f8334c10c2086f03288193c187600b7005e8039c014a083d013880d0c09f205288056c091c04860233002f8001c004e075500418158c0ca60647033a8192c0c86065900048193410260141000080ea40cce0e95033283794015a00b7041e80f741366013f01a180cec067e03350327819840c8a0a93032e81b8c0f160c2d033b806fc0cbe065b009d812940226047700dcc1ea401d704030206402b60c9a0083074a819941bca0651061c831bc19a6065b024b81274185a0cf0802fc191c0cce00070013804f40eaa008302b18194c0cea064b0321819640012064d040980504000203a9074a819941bca06e101668017c0ca200b7041e80cec066a00eb05be83404045600ad05db8197c0cda035d026181e54128a073b039881ca40367048b05348060611ea05588075c191c000e002700418000407520de503298017c0ca200b7041e80cec0ac6075501ee802f40d8a0e9503328199c059a067503258190c0cb2000903268204c1a76066f033d819f40cfe023b011e8091c058601a100c0819b401d601b302528196c028a04e3053d801ec014a0c3b01b081a3c01220291007080ae20367064703288091c0342023b033a8192c0c86065903268204c0002008301d4837940cf60be101ae8067c035b0a83039380c1a0303064703298017c0ca201a100038009c0106000101d483794016e083d019a80cec017a0e9503328199c059a06e103aa8158c0012064d0321819d40f2a094500c08061a03430083023b811d4028a065a80c0c020c0cb2064b02528125c0cb601450271829ec08fe008d82758016614ce05488013c194c0012064700008020c000e03a9033383a540cca066b037080b3400be06510362801640302066d005681afc0c8a033f00468009c08f20c310330406060cd6018100008017c0ca200bd0362802dc1d2a0665033380b340dc20647033a8192c0c8606590004819341026014100418001c07520d3b03378063416fa022b05db81b4410c201870327811e408ea020d050a830aa031b000100418001c07520667035f81acc0c8a064f00c5c0cfc024101878323819d40c960643032c800240c9a081300a0800040106000701d48199c1bca0deb0430821bc06ba0529029380d0c0676033f019a8193c1876073b039b81cc40e5204f3047a829b40c8a06b303fc8358c12890181833a8192c0c8e0643032c800240c9a081300008020c000e03a903338157c0cda00ad035f81914067e0a4f028e80232015b0e9503328199c059a06e10323819d40c960643032c800240c9a081300a0800040106000701d482df404560bb7010c833fa011b005f032881b140119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d10347830840122027d02964027e0cce06e103238020c00120001000380ea4004e0e51032d8059c0cea064b0321819640c9a081300a083a540cca0de5039380bf411ce0ac505358193c0cc6065d00d28070c106d005f83338001c0c8e067503258190c0cb2000903268204c004e0083000080ea41ca2065b0123800ec028a097d019f819140d7e) (ReplayFast.packedGroup 1 0x17e0cca0de5033d819fc0476024701248092c177a01450036825f4067e0645035f8017c013e06ed01a68290c06c2))))
def a17 : List (Nat × Nat) := [(16,0x1fe0fc0780360030013), (19,0x7802d8030013), (29,0x3601820b701a00a0030013), (33,0x6c035418209904b022010a018), (44,0x2000fd07d03d01e40e606e03081780a2), (47,0xb883f81f20f007003601840c105c02dc1520a204c824811408804001fc0fa071028012407803901a80a0030013), (70,0x8003fc1fa0fa07c83dc1e80e606e03081780a2), (117,0x74036019e0c90638310110048), (137,0xfd0608264042013), (146,0x2c00e004001840b80500248114040009), (157,0x2c014c070033010006c03081700a004d0248080022009), (192,0x4001fe0fa07c83b81d40e406f030814407e), (197,0x7f83e41820b80578264122040), (198,0x1fe0f004c8100062013), (208,0x2a80d904c81f406a013), (214,0xfd074036018209c03c00a0030013), (217,0x10007f83e81f20ee07603901b60cf06102a814407e), (220,0x2980e806c033c1920c404401b00b8055028013409000c), (221,0xb005302200e0066024010007103601840b80500268124040011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1032d81f8c0c8a004105768007c006e0ad7032e819e4035206610331813a415ea04ff029581bb4080e0409037b81be408ce0ba905b18112c018f048306c440286000e00270000800240c9a00d50067819440ea2004d03368199c0d720011006e819ac005a024b01248091c04820235074a81994059a06e1004180ea41bca0659033881a0c0ce60685033d819f40c860675032580814036a0bbd001b82cf4008a004102958234c07be064502058193c025600c706c281fd40cba0837045b81c240cc6065f0200810dc0142088301c181bb40de2037c8063c009c000e0de50000800240c9a00d5004180ea4019e065103a883a540cca066b0016808d40022067b033e806d4006e004501ef80eec0b4606670026819b411a6064f010c8238404820205006e80924177a0247059e814ac0816012b0094816c40b26004102bd816240baa05d902dd81fc40bce05a702b98165c0186059b02ed8163c0b0a02c3012580b340bd205e302e3816840ba2068102de815fc0b02067f02ca832b4195606590321819d40c960af5037681bdc0df606f502d6815e4014201c500e08070c03b205cb02df816cc0cba05cd015b80ad407da028902d58177c116205c300c48170201430007001380004001200d50067819440ea2004d03368199c0d720e95033280b340dc201e7041b8074416b1004d80008020c07520de50018c157c1329002d81258092404820e9503328199c059a00270004800040106000701d4837940cb20643033a8192c0056002d001882d0c009a064d07288331c1026065b05db805040fce012900958077403be066100e28070c0cba0d0303288032c0142066d00e480744039a0663032f80c3c015b04010232402860cea064b032181964102600210004800040106000701d48157c07720a09052180c7c1c1d004d81248020c1d2a06650013800240002003105a1800b40056024b0123809040cce02cd000380ea401ba00cf032880134167a0ad700ee814ac0cc201c500e18060c176e099d032e82e740cb500278004800040106000701d4819d40cfe064b03298031c018200bb0061819440c9a075103928009c0cd60563027281e2406fa052d03a283262004f0e9503328199c0002000903298030c01060de5005d8194418de065b00b0819340e4a000703a880ea40cb20643033a8192c059a00270036819b4013e0df905db82df41a5606bf03598197c0c8a064f053980b8c0dda0707057a826b410be020700cd4027e1d2a0665033380b340dc200210004800040186008306f2802ec0ca20c6f032d806d40c9a0007032c819ec0cfa0643033a8192c0f9e000d05eb81914176e0041055b800dc0dda017d037782cf4151d006d8329800841d2a0665033380004001200c30041837940176065106378196c02c2064d03928001c0ea200c101d4819640c86067503258157c1d9a082b066e81e240c9e0719073481acc0e220b7d01a482edc00a307cf06fc4009e1d2a0665033380b340012000103298030c01060de5005d8194418de065b00da805840c9a0725000381d44018200c701d4819640c86067503258091c04960b3d01be8009c0cda00510330830b40fce0815032e80114008201cd03228197c0f9e005f821b81f5a00a300070004800040ca600c70060802ec0ca200c303268020c1bca0c6f032d8091c0752072503a883a540cca01b5059e80df4004e066d0125808f40cce02cd03708008402c20659033e8190c0cea067f032582bd40dda0ab705db82f5c108e0a73061d81c040e0a064f00738029404e2026d033181194153601d101b98267c0e8a003b802280f7a004f0083074a819940cea067f03258157c0f120da701d9813ac06e500218000800240186064d005d8194401820083000380ea41bca0021041e81394063e0a8e8010c020c00120001005d819440186064d03928001c0ea20d0f03308379418de065b03338061402ce002d001583a540cca01b500b0803041a76066f033581b840fce0de106488092c03ea02a5012b81a6c031a09af0095820640cda06d306b64002600020083000380ea41d2a066506f2819640ce20683033981a140c86067503258191c0012064d040980504004e0e5106638196c092e016700108158c0eaa011300288092c00760479023a813e403ba066d03fa8327a00a300830003800840ac6006d032380024000203a90013839440cb60167032683794198e049d024b82edc0cea064b032181964102601410333826bc045206dd036f804b40cda03b9027b823e41d5d003b800380024004e003b0323800840226075500418158c000203a907288196c02ce064d06f28331c092e067503258190c0cb2081300a083a540cca06810339819ec048e0249012582ef400a2005f03368027c0cc20c2d00d581e440cba01dd00e480744039a078106328198c0cbe0b71056280c3c00fa0eb900ba81c441dae0306804fc001c0c8e067503258190c0cb2000903268204c0282002700418000407520e51032d83794198e049700b3800840076024700288017c0cda0e95033280924177a024b008981d540ac60667027182aec14f6097d032e80a0c067e06e3048b83b540c89005f83aa8020c0ac6000101d483a540cca0de5032c8192c1d6e0a790066831941b4a00ed07138368a00a30247000380024004e003b001081d540106000101d4839440cb6064706f28017c028a0eb7031d803b20043006d03238020c00120001000380ea4004e0e51032d8059c1bca0cc705db819d40c960643032c8193410260141033383a540cca066b0370808a4048e024b0010811d403420661032881f9c00a20a448010c191c0cea064b0321819640012064d0409805040cce008300008001c0752002707288196c02ce066b037083794198e0bb70036808a40042005e8036c009c0cea064b03238190c0cb2000903268204c000e066706f281afc0d660645032780cfc11dd005f800380024004e003b0362819b40c8e0083000080ea41ca2065b00b3819d40c960643032c8193410260141033383a5400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb19050282a2c0252065f038780fb415ce0d9a8073c001c004e0001000480354019e065103a8801340cda0667035c83a540cca02cd03708079c106e08b700e88198c0cbe00cd818881e7a014300070000800240c9a00cf032881d440cce06b900088030c01ba066b00168092c046a023300138020c07520e950332819640cf6067d0321819d40c96) (ReplayFast.packedGroup 0 0x247))))
def a18 : List (Nat × Nat) := [(4,0x3c0030013), (16,0x78026406e013), (19,0x78036016c013), (22,0x2e20f006c02640fa013), (24,0x7f83e41820bc05c02dc160040), (29,0xc105f02f01700b00308100042019), (38,0x1fe0c105e02dc080013), (40,0x3a01840c105a82c01520a20490244114028), (47,0x33c19a0c205802881400920488228110010), (54,0x2e00ff07802d80fa013), (79,0xf004481f406e013), (80,0xb883f01e00d805402240a0013), (86,0x7b03781b00d706782580ac047), (99,0xdd06d035419a0c105f82dc12408a), (102,0x7b03781b00d706782dc10e056), (115,0xb003d81e00d804381f40b805802800bc052013), (145,0x5582900f406e03601aa0cd05e02e816a0b00500278124091045022010e06803081600a8050024804c020008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44f04888198a014306590321819d40c9608130050400b61d2a066500418009c0002000701d48019c1ca2065b012482ef4048e02350004806d40c9a001502b1800b4014200d3060c805141b4e06508069c019c01060007000a8158c004e0009000080ea409c600e70069814b200cf0007000a81d5401060563001380024000203a9033383a540cca0de5006e8033c01aa0651041e83adc07ba04e5066e819b40a5a02c7027f80e140cc6037d03d6806a40e72072b018f832741a9e0f33056840056004e000100418001c07520667074a819941bca06590321819d40c96066b01668005400ce064d07288196c02c20119042a82edc16fa09af007881acc0c9e03b501a580d840e6e07310026806dc06d90119874a819940cce0083001380004000e03a90033839440cb601610326819ac059a06e10004819640c86067503258204c0f9e000d05eb802840c8a028105db807ac007e009900cb801040d7e0ad7000f82ef40cc206a1029582a8418410067800a83a540cca0667033580b340dc2002700048001c00020de5032c8190c0cea064b006781ae401aa065103a8801340cda0b0f032f800a40cb60067008c8057c02ba01690322819740e12093b042f82edc1a3901198033819ac002a0029032d83a540cca0667037081ae4000e002700008002401aa00cf032881d44009a066d05878197c01ba02cd0041837941a76066f032c819c40d06067303428190c0cea064b05be808ac0f260cf700fe807fc0432021b06b6826ac0c9e03b503ee8234c008a0119033081fd410fa012381268047e054a081c808cc19440ea20001004180ea40cb20643033a8192c15420af504a581bb407160389008bc0fdc12c500678335800540052065b074a819940cce06e1035c8001c004e0001000480354019e065103a8801340cda0b0f032f80374059a008306f2834ec0cde0659033881a0c0ce606850321819d40c9607a503f1819140082015f05be808ac0f260cf700fe807fc0432021b04d58193c076a07dd0033819840fea024d05c94019e0c9e03b5032881d440002008301d4819640c860675032582a8415ea094b037680e24102d0029833383a540cca02050612400561d2a06650333819ac059a00270004800040106000701d4837940d0206710341819cc0d0a067b011a8091c0496002d00148019c1ca2065b00b0806d401420015033081fd4028a07e700bb822440ca20045071381d440e4a0a450083c0f7c004b038101be40056001202350335800b400520083001380004000e03a90033839440cb600a1074a81994036a066700b080a9c049602490166837940cf6067d00738032c15f20015001b8077403be000300e28070c0c8a065d038480094069a0361039b801340cda01c900e68198c0cbe008f81888248a004b065d000480004000e002700738032c01a6067506f28190c0cb2008301d48192c10aa0e51033383a540cca0671037681c9c113a03eb01b080d2c0c9e06b3001281fdc0e7e07750026826fc0cda0a2d0767400961d2a066500418009c0cb60bbd0004806d40cce0161016681b840002000701d4819640cbe08af06cd82034038e01cf0336811a40abe0451029640056004e0667033581b841d2a0665016680a9c005200670004808d4005a008300008001c07520e51032d8028401ce008f005d819d41bca0643032c8192c10aa0bb7012482ef4036a01610120819fc004a00450020804ac0c8a0107032e81c24135a09ff032f8366c022e0119000a80d340622039101c982a6c075e0374800ac197c1bca06590321819d40c9606ed039380d840696064f000a820fc05d2072102324041e1d2a06650004801040c8a0083001380004000e03a90335800a400ce0e51032d806d40482067506f28190c0cb2064b011a800b40142085505db8199c02c200250095804a4008a00e703628034c04920bbd01538092c059a06e1069d819bc0386010704408079c052e052d02af819b41ada01c900e880734023e0663032f8119413fe031103ea826b2011f066b0362800041d2a066506f2819640c86067503258023c16ca029501a381bb201cf0001004180ea41bca06590321819d40c96065103a882d9415ea06ec8050c3a540cca01b5032c819ec0cfa0643033a8192c0f9e000d032280104006d0067801680924048e0e9503328199c059a06e100008019c0142065b00b082f5c024500a1800380004001200cf032881d4401ba0027004180ea41d2a066506f2819640c86067503258129410ae095d01a681bb415ea066100d7835a4167a052a8014c19ac005a023500048001c0cce0001074a819941bca0659033d819f40c860675032581934019e00110328800a402ae016100af805740cbe065b0322819740fc609010384801141e660c67001b400a6000e00270000800240c9a00d50067819440ea2004d03368199c0d72024b074a819940cd602cd0370837940cb206710341819cc0d0a0643033a8192c01420123032d800a40cc207f500d7821f4116e00450020831d20053064d00918196c000e000100048033c0ca20751006a80044005a024b0124808d4004e008301d483a540cca0659033d819f40c860675032582bd40dda0c53001482d0c006e004500208234c0c8a064f055782fa401cd002983268048c0cb60e9503328092400120643032c8192c0cea000700008033c0ca20751004180ea415ea06ed0629813a4004e00d50026819b40022024b01198199c005201a905938198c0cba04ff059482d140c8a09a103f583824025b035704a84048e000e002700008002401aa00cf032881d44009a066d033381ae40022002d011a83a540cca02cd0370837940ce20683033981a140cf6067d0102806d4006e004500208191402460d8503fa80fba0247000700138379400020009006a8020c075200cf032881d441d2a06650016808d40022067b033e806d4006e004501ef80ebc076e08d30327801040c8a0247059e80924177a066701028092c048206590321819d40c960af503768039c038a01c100e18048c0cb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x645009ec0cf40e1d0119804183a540cca0de50272833741945002b800a8091c0106002700008001c0752006707288196c1d2a0665012482ef40012064d011a8028401a60c2d032e81e040cea0de50321819640c960855024e8125c005a024b00da8199c02c2075502b181a040056016700ee8077c18ca09ef053c8296c09b6066d046e8072403a2) (ReplayFast.packedGroup 0 0xe107a03dd002281c64075e0037078d8000c11ba))))
def a19 : List (Nat × Nat) := [(1,0x4602000fd07c83b01cc0e406103041780b805b82c0144098049022810007c030816009204000c8058028013), (10,0x7e03c01b0013), (18,0xf405f82f01700b705a829c148034), (20,0x2e00f003e8124052013), (21,0x1710780360132013), (22,0x17107803600fa013), (51,0x780360052013), (71,0x35c19e0b70530244110087), (80,0x2300a90448124032013), (105,0x1ec0f006c0354110013), (115,0x3541820b704400d0050013), (131,0x7a03041780b805b82d41600a70520280080034), (139,0x33c1920af0530258110087), (140,0x5802000fd05a82000f805802a8140032013), (143,0x5841f808003e81e80e805c), (145,0xb083f010007d03d01cc0b8055), (150,0x35c1920b7047022010e027), (158,0x6d03041740a104f024812208a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b3032780ed406960ac101ee401b6005600150014819341d2a0665033380b3402c200030004800040106000701d4837941a76066f032c8190c0cea067f03258194c00da00c1005d819b40ca2075103928211c1bf2076905db812740a3a051705be826bc19ba078901be81acc0422020903a280dcc0c9e07610539822ec0dda0af503308095c1bc1002b800a800a40c9a0e9503328199c059a06e100b080024000601bd00008020c000e03a9032c8190c0cea064b040981f3c013e00a105eb819140ca601eb00cb80a04176e004105a181f9c133e0661022d811b40a5e066302af833e2002b000900008020c000e03a906f2808d4010a064d0050800540cb60e51044a8009e0ca600bb0328400560012023500428193401420007001381d540106056301238000c000203a9074a819941bca06590321819d40c960015007a821540a2e002b0616819740f02016902a08032c090e083d005780f72005700f5074a819940cce01610004808d4010a064d00508001c004e075500418158c0496000101d48379401ce00d30065800aa01eb0015004281934000e002703aa8020c0ac6024700048000407520e950332837940c860675033f8192c0ca600c1005d820f407ba0651038c81c9409ca0a8f01be802ac0e22080503a2819740e1e0545023f830b2002b0e9503328199c02c20009011a802140c9a00a100038009c0eaa008302b18092c059a00150069803d2010b002700b3808d41d2a066500048000c037a000100418001c07520de5033d819f4002200d5001b80c94107900278123808d41d2a066500048000c037a000100418001c07520de5033d819f40cd60015001380284010a065b023b83944094a00cf0008803540ca2003703a881c94167a095d00228041a021f038101ef40216001202350013802840cd60015074a819940cce02cd012580924000601bd00008020c000e03a906f2819640c860675032580584010a0855028e803d408da00d3022481cfc0e6e073d032f80d84069a06ed008780774038a01c3051a81972021f0e950332837940cb20643033a8192c008a004104518191201eb024b01238020c1d2a066506f281984028a087d066e8194201a70e95033280024000601bd00008020c000e03a906f2811b401ce0663006580f5c009a004506a6819b2014306590321819d40c96085700508196a004f066b000a83a540cca066701668092c046a00090001806f4000e00010041819c40d0606730342819ec0cfa064d00678004401aa065103a8801340cda002700428196c08ee046f0239800dc0cc607f50022801040392017f00f340216000e001500008002401aa00cf032881d44009a066d033381ae4002206e1012383a540cca000300de837940cb206710341819cc0d0a0643033a8192c02c20085033081fd4185a0811045b81974008a0041032f8017c0c890085874a819940cce0161004180024000601bd012381944167a000703a880b3404960249011a8000407520de5032c819ec0cfa0643033a8192c08ea046d03f2800dc0cc60449037680114008201c9032f8191403ce0a0505f44009e000e066b000a800040012064d006a8033c0ca207510026819b40cce06b9000881b84048e0241011c808d41d2a06650001806f4010603a906f2834ec0cde0659033881a0c0ce60685033d819f40c860675032580c9c006e004500208234c07be0645032780eec0fc60219032d80584040a01290013819840fea0c2d00858368c116e065d01268197c0e120437017980b9c12e200850033c1a4413550027874a819940012000300de819d40c960643032c800040c9a0011011a819ec0cfa0327001b801040c8a07e3032d809040cce020500b0804ac0b76012902d8819ac002a000706f280354010603a90067819440ea2004501ef80eec0b46004d03368234c0c9e021904708164c0af6058902c281fc40bce0247059e817540b4e057302cb8030c0b3600dd02ed81ae40b1e024905a181764059a05e903708178c058605c502d0817441a76066f0340816f40afe0581033f81654195a0cab023681f940b860663022481bb403920837008e8046c0b6e06f502e68206c056e01c500e1816b40af205bf0144835b40b9605b302ef8043c0b56056c800ac3a540cca066701668092c0492024700048000c037a000100418001c07520de503438190c0cea067f03258194c018200bb00618027c0ca2064d044a837e40ea20725059e82a3c0cb6051d01ee80df402c203d7066e81c64100a0745038881f9c03ba01df01b981c3c0cc201c500e181e1c08da065d0331811240396065f020c811ea0007000900008020c000e03a9033383a540cca0de5032c8190c0cea064b0013800540ac607550033819341ca2065b00b08034c0006013f00a0803d410aa0bb7011482d3c135e06ad00b48032c02eb0eb701ee819b4076a0bea80b4c020c0c9a067506f28190c0cb2064b042a81274092e0673032881c9416ca082f059b81bb40ede0b03049f4059e0012000100418001c07520e9503328379401e6015d8022820f202af04e3055d403d6027e0e9503328199c0106002700008001c0752006707288196c02c2064d0004819640c860675032581f3c001a00a1007a81914007e06a903c740506027e00d3000183a540cca066700418009c0002000701d48019c1ca2065b00b0819341bca06590321819d40c9606e105be803d4176e0854809fc001c002a075500418158c004e000101d48199c1bca00f10359837b407b900f580698020c004e0001000380ea400ce0e51032d81934002a0563000483a540cca06590321819d40c960813005082f5c032e028105db82ef40a5100d38003800540eaa00270016c0004010603a9033383a540cca0de5007a800ae058e0eb703364000e0056001501238020c004e0001000380ea400ce0e51032d83a540cca024905de800240c9a023500508034c185a065d03c0819840cea0de50321819640c960855024e8125c005a024b00da8199c02c2075502b1819ec0cfa011903288032c0005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47f03ad8211c040e0c9d061d80b1c0dd6066d053180d6200db00070014819ac0eaa008302b183a540cca066700b0800540012000101d483794018600d501028194c07ba0eb701da819b40c9e002b816382e3a00530e9503328199c02c200150001800040106000701d4837940cb20643033a8192c0052064d0015801b410aa0bb7028e82df401e2) (ReplayFast.packedGroup 0 0x42c1974100a074501b980d240e1e054503af81eec0f9e))))
def a20 : List (Nat × Nat) := [(1,0x3c01b0013), (10,0x5c41e0013), (19,0xb605a00e4032013), (20,0x7801f4092013), (21,0xb803c00fe07103401840a002f), (22,0x3f41e00c105e02dc102013), (51,0xe06072033019005e02b), (54,0x780124052013), (66,0x8003f41e80e006603081820bf05e02e016c0b505982a41440a104f027013009504902280f8071030812406e03401900a0040013), (80,0x1180548224032013), (135,0xc105e02e016e0b3058029c140040), (171,0x4001fa0f906a833417807c), (174,0xfd07c83041700b00308100042019), (179,0x7e83c0042013), (180,0x8003f41d80bc05c02dc11007c02600d0050013), (186,0x4001fa0c105e02e016e0b003881bc080013)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67d00ee837841a9e024b00f9807ec054a004507138095c049a00fb06cd819b418d60b3b032f812d4176e0551021a812440fb201910370837240462011b0042c1b5c1355004783238000c1d2a0665032c8190c0cea064b0023837a40c8a07ab04c283b8c0cba009d032f401ee000206550064819440d6a00d7004180eb400060e950332837940cb2064b00068016c02c2015500978056c02ca065f05c0819740926077b0268812ac0f8a00738495801b609de0820802dc020c1d2a066500268389c09d20de08026c020c000203ad000183a540cca0821055480fe40cc500098335819540d860003004183a540cca0659033881a0c0ce606850321819d40c96055d03368002408f20471023a8198c0cc207f500e480114102a01e300aa8058c1bd2065f032281eac1dc50045874a819940cc601c90338819cc0d0a066b034181fd40cc20d3b033781a040cf6067d00fc807ec054a017906d18063c0216024d01348285c007f0d6d014b400260006008302ae819b4094e0001032a803240ca206b50361802fc01ae03ad074a819941bca06590321819d40c960009039f800fc02c2015500b1805940cbe06450269821dc0f5604b102558193c0f8a00e304108345c033a0bbc801fc00240e6606550328800340006008302ae819b4094e000101d683a540cca0de5032c8192c1b7a0dbb032782cec007e0975072d8198c096604ad00d28353c008307c50410400fe0ca20083000080eb400060e950332800fc1bc20e27072f82082007f0651004180004075a0ae902748397a0013008300018129c0ca20e950332837940cb20643033a8192c0012016100aa8056c02c60165032f819740c8a077b03d581c2409a602f50258812ac05be07c506ae400260caa065100068020c000604a7000080eb41d2a066506de836ec0c9e0009033083784035607e70713807ec006f0b43041040026010600030253819440cb2064b068782ba40012072d04c5400360106000101d683a540cca06590321819d40c960047060383592001300030041815740cda04a7032880004075a0de5068782ba409d20731072f8396a000f008300008191c075a0003074a819941bca065903258194c017200c5005f819440caa056700048196c093e0477000380b34058a0e5503364001e010606470001800040ca600bf032a8159c0012065b024f8031410d6067503258190c0cb207a5023b819c40ce60685034183a540cca00b9032881d441bca03ad01ee8001c0fea0661045280cfc0c8a033501a1801bc0cfa000d0442839540cba066d0372819dc04e20ce700f88050c0f2207a900e681f340cbd000d80418000c00020653005f819540ace065b024f8031410d6067503258190c0cb207a5005c819440ea20de501d680f74000e0661045280d0c00de0823074a81994001a066d01388339c03e202bf04f28289c1e0606628006c020c0006049f02b3800d409be086b023b80004075a0de5032c8192c104e045702a7825dc0cc60cfd026b4002600020653005f819540172065103a883794010603ad00018159c07ba08a5006283a540cca0659033a819fc0c96000d039281284001202cd0162819b407660e55018e820a20013000d00008194c017200c5005f819540ca2075106f28020c075a000302b380f74000e0661045280d0c00de0e950332837840012031d04684003600020653005c80314017e0655032881d441bca008301d68000c0ace03dd000382294067e034300378016c10460e950332819640cea067f032580034059a02c5033680efc07660037072a80c741052073b026a812a4095e054f03e2814ba006f064f074a819940cc201ab0322800140d6e0003004183794176e049f060a819741df6065f0009800b613420029803980056011200118482801aa001b00010329802fc0caa00030041802e40ca20751045280cfc0c8a0005006283794075a056701ee8001c0cc206b701a1801bc1d2a066506f0800240fce0e27023880c7403da01f101bd8198c19ce068f013982a9c176e052e8003c020c08ea00068004c198400020653005f81954018a0003004183a540cca0de103f38389c03e20821003d8339a000f008300018159c0ca20675033f8192c1a1a0c1d05464000e00020083074a819940cf6067d000380ea40012000300de800340cb60477020b800a401ba00c3006780044002a06530328819ac09ca056300b3814bc18ba00368014c00340cb6000900008020c000e03a906f28394418de0026800ac00a41d2a0665033380b340006008300068196c08e6066102378198c08ee000900de8001c0002067b033e8030c019e0011006a8194c0ca207510026819b40392001500af805fc008a003700f58292a002b00030041800340cb6046f033183a540cca000700008002401860653006a8033c0ca207510026819b403920667035c819c40ce60685023981a0c0fea02cd033080054037a0d3b033781a040cf60b7d03c98079c03fa01ff04d5807e4049a01768014c3a540cca066701668000c0106000d032d811cc0cc204770004806f4000e0001032c819ec0cfa0643033a8192c10ae07e30326819140022004100af800dc004301eb043e40036002a000100418001c07520667074a819941bca06590321819d40c9601610014819ac0ac607550036819340042002d000682154176e09af00ba819d41bca002103218196400da064d00008020c000e03a90325800b4001a085505db800a40cd6075502b18005400120667074a8199401e200cb05ec82d3c0d5a01688016c0084000e0029033581d540059000d8041800a40cd6000702b181d541d2a0665033a801b40c9a064b0321819640f9e0167032280024001a0667035f80284007e0a77032e8055c0cc2078100b08007c0d4a06a1004c807ac000601bd033d819fc03ba011906328378a0043006d0326800a40cd60167000381d540106056300048000407520667074a819941bca06590321819d40cfe064b03298030401760021041e80f740ca20719039281394151e00ab01be81c440109) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a8004c19ac000e064700018000401060e950332837940ce20683033981a140caa00d7006481b0c0d6a06510004801ec08f20471023a8198c0fea00470103819740ef6008902208058402aa04d1032f812d40cda004504864022600060e9503328081c0cba077b0338819cc0d0a066b034181fd40cc20663032a81b0c01060de5069d819bc0d02) (ReplayFast.packedGroup 1 0x2ae05060ee7006881adc000a085d027480bfc1a1e09d7032f81f440e76065d004fc10d4013b0419004cc11f4084900898001801bc010605670000803cc01ae))))
def a21 : List (Nat × Nat) := [(1,0x1e0013), (3,0xb603e80a4030013), (4,0x3f018008002480a4030013), (6,0x36016e0b504c8104042013), (8,0x9704a015c0a803400f806002f014809801c008), (10,0x94044415c0a803400f806002f014809801c008), (16,0x11907002000fa06102a8140040019), (20,0x44415c0a803400f806002f014809801c008), (22,0x15c0a804801a00a003e01800bc052026010004401c008), (27,0x5581f20f407883601700b703c01840b0013), (31,0x1c0c2f80fc04001fc0fa06c03301900b803c), (32,0x3e41ec0f107503981b00c205c02d4144078), (34,0x2c20fc06b035010007f02c0124078013), (35,0x16a0490208084030013), (38,0x4001e80d805b82641000780280124040013), (45,0x80036016e0b504c82000fa0780280124040013), (54,0x7c83d01e60f106c02e016e078), (57,0x3e41e80f107503a41b00c205c02dc144078), (61,0x2000d806002dc13208003e8124052013), (66,0xe0607b03901bc0cc064), (68,0x3601820b705a826410007d0248104052013), (76,0x76036c1aa0d0066832811804c), (78,0x76036c1aa0d0067833411804c), (79,0x7883b01b60d5067833411804c), (85,0x1f20f1070036c1780b805a826412008003f81f40f2061028012407202f0148080026011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xbc9057880abc132e033b0336800dc0cc207f5001c800d410d6000f063b400e6000200830141807da006f000303238049c0106000101d680abc00de0567033a8192c0c860659032d81e9408ee049f0449833840212091e800fc000c0c8e006f00418159c08ee049f000380004075a0e950332819c40d0606730342803cc01ae00c904c7800d410d60651001c819b409fe066103fa8003c0cc50013833a8192c0c8e0643032c8196c0f4a0083023b8000c093e0007000080eb41d2a0665033881a0c0ce60685032a8035c01920c5905f78263c0ca200390025819b40cc207f500098068c039201e300fc807ec167a00368009c19541d2a06650025819d40c9606470321819640cb607a500418000c093e066306c182b14088602fb049e81bb2001f0083074a81994034609e500fc82cf200130ac5018780de40729000583358001c01060001032380eb400060e950332837940cf60643033a819fc001202cb016780b44058a06550336801bc132e0a1901dc813dc0d56075103a981d340686033f019a819440e1e064503448273c000a04b5025b8197c0c9e001304d08025c02f6009100d08389c1041000983358001c0c8e0083033d819fc0012000f023c811c408ea0661000f819440d1201a103628011604b60b7e800fc000c00de001f03308020c0ace000101d6819ac1d2a066506f281d441792099701a180cfc0cda07e70322807a4008a06b70002838ca003f066103318020c000605670335800041d2a066506f2803cc01de0d4f010381f9c0cba01fb0152801141b36066d032f80ee41df607bf031b83722001f000303238002400de008302b3819ac000e000101d683a540cca0de5032c819ec0c860675033f8192c00b606510064803440d1206c5000780d0c067e0335019d801340c8a0e27035b800141bc2009100448137409ce0097014f8124c0a0e092b04bb8291c003e09a1032e819e40d520881014c8071400a60289003280f740e9a070f020e828a4099204248032c197400060643033a80ebc076a070f0327810740026056902124014e0106000302b3819640c8606750325819b407720a6d02548155a001f064700038016c0ca206c503448000401a200c90001801bc0106056701d6837940cf60643033a819fc10e60a0904e6827e40e7e073d03a981d340cda064f01db80eec0e1e00ab07138003c00ca00908007c1abc0ca206890000802e401a200c900038020c0c8e03ad000183a540cca06590321819d40c960e1904be8307c001e008905db813740a0e0c210495807bc0136019900358014c072606f7018781bb40cc6044904d8806940392065f00f38107c038a01c30729402ae0cda065103628020c000203ad000183a540cca067b033f820841552050305de8198c03f602c100cc8069403920ee500484022601060e9506118199200b7000300378020c0ace000101d683a540cca0de50321819d40ea2008905e482bc4132e03dd01a180cfc0676066d01d780ed400b606450387802ac0c9d) (ReplayFast.packedGroup 3 0x660800fc020c0006064d02508190c0cb206750325800040c8e03ad0409821840c9e0de506638194c06ba0737030a81944016e065502b380f7401d208a5019d802f410de0c3b039382f840cf6067d033f82a0c0a52030700cf802d41b7200a48002c020c0002064701d6819ac00060e9503328001c000a065b024f811dc001e02cb0162835c2001f000303238004c00de008302b3819d40c960643032c8196c0f4a0477024f8001c000203ad074a819940cf6067f000f8003c0ca200d1034481b14131e00350435819b41c4e04ff00488198c03de019900e4835a40cc2089304be81974068607ae8007c000c0c8e012700378020c0ace065b024f80004075a0e950332837940ce20683033981a140ea2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x65b024f821ac19be0c768002c19ac000600010041837940cb2067b0321819d40cfe064b032380eb4000a064d030a812841026065101ae81b140d1e001f023a80684008a) (ReplayFast.packedGroup 0 0xde0106001f84398159c06c600dd003780c9400b6))))
def a22 : List (Nat × Nat) := [(2,0x3f0030013), (4,0x7c83d81ea0d705f02e016e0b504c822006c018), (7,0x10007d02400a4030013), (9,0x18007d02400a4030013), (15,0x7c83c41c00c105e02e016e0b504c82000fa04001c80a4032013), (27,0x3c41c00c105e02e016e0b504c82000fa04001c80a4032013), (45,0x1b00c105b82d413208003e8124052013), (85,0x4001fc0f406c02dc16809904001f40f005002480f8048013)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<1949 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<1949 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<1949 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<192) : outRef i%2≠0 ∧ outRef i/2<1949 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
  · have h := routePg0 ⟨i-0,by omega⟩
    rw [show 0+(i-0)=i by omega] at h
    exact h
  · by_cases he1_2 : i<128
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<192 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<192 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<192 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<192 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<192 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<192 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<192 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<192 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<192 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<192 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<192 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<192 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<192 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<192 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<192 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<192 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<192 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<192 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<192 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<192 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<192 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<192 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<192 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<192 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<192 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<192 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<192 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<192 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<192 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<192 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 29, newAt (1920+i.val)<192 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6NewBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1949) : newAt i<192 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
