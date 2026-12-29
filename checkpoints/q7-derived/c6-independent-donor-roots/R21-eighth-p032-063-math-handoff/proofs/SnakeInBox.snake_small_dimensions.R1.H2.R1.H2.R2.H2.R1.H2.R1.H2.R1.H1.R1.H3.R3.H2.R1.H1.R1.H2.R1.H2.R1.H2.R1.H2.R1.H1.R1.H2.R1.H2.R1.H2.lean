import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x195c62d196865918b9c6e23283020c103190c348d1232c7b81ec07ae204c7a571f9c6b20581dc20441da1f387cc03e40f103b47b71ecc7b2039c0e603907ac038868219e026609a8271114027f19e4520146853706f81ba147c51c14601b606d41b40eb43b10ea00ad02ac0aa029c0a6 else (if page < 2 then 0x302ce057289c721fd47f22d8dca17235c711d747661f1cb227204d7735edca071c0b2c13504e714d852e14b453414cc52c722dc6f315cc120cf43400d043490eecc132fc8b1d2c6cb542c5cb1671b4b592d401eb2d2c1ea2d29c7f2b648302b2c68019dc673233c8cc18d463418cc658 else 0x80d1090809104720d0ce047811c04690e20464118045d0da04590d7434c115433dcbd72bdca37239c732838a0f3494a1b2b30aba2af8abb2b08abc3f00fb73b3ccf93ee89d533ec9cf3b38ec833d0f5133e1c9a20dc8ef23b893424ccc1130388ed2468bff23a8e1138409192ff88eb)) else (if page < 4 then 0x1cc072a1c046ff47286fd47187151c4c7121bd11b046bc7201c7c6fc46f11bb1c4129946b5ca671d92fb13d44fa150c53d14f05411501cdd7349cca7295c754ad447d11f848843910e34851cd172f9ca4723dc74479837642e83780dec37c0e34384471510843290c87221103081d10a else (if page < 5 then 0x50454104bf544572249ac4ad12a64a8d46426ed2b226dd2af4ee89b94edd2a24a8544425f496547a896350bc97a479496247893b125c51d147413ae473c97725d91de25d540c47753a947393a87381cd543e88031ff07ff209882a20a482544650c01e5c7dc4eec7db439d3ad1f6135d else 0x7311ca97255c7a3524d56352cd164c50d053438d143411574344d31254b555930d51f630d0c3231411f230bcc4c47bcc3031391f173e5cef73a5ce17359cc372d1ca87251c795434a934c98aa92a6ca962b5d3402b4d4302b48ad52b449c94c29413276d2fe4c0940f52149dd4c21306))) else (if page < 9 then (if page < 7 then 0x72adc7c3dccf7051b146b51256ef3d594485571d0273f5cfb73c5ceb738dcd87315cb672a9c9671ed41f3c58f143c28f113c3d4333ca8f29552d5485958ee45060ee3505ced75050ee1505952f7214da338bce2e39293c938b53bf5910e434f1152739093c273f1cf673c1cea7389cd7 else (if page < 8 then 0x62445e4184c5e764c454761a854964b992c64ac54661958646301084423507d424507f42214f953ed6df42395015835095543108342314fd423d503583d09354216dd741dd0473fdced7395cda72b1c7d51e0f9d3e70f9b3e5cf943f0d48a522d48d55ddd06740dcfe73b1ce47365cc6 else 0x2b7cade672194565119ec652194766fd9be65099fc6529949670d9c2650d9c9627488922288b5222c89c22489a026598bf267c99e671c99462f099866198ba264c99b62e598220b587320bd9ab20b187261c59a8669d870662d9891f987e21f858221f947e466287e0608181f6615984)) else (if page < 10 then 0x6c79abe6c08f173c68f393cd59ce3d00f386758f3d6a3d9cd3cd99d26a359cb6bb59d16a319cf3a7cea53b9dae166c99793780dfd3784de53945add6b78d896b6ccc83328cd364d9a8064dd8a72f14be72f18bc931d1a6931c8c7169ecb7069fcb6f2dccb7261f4ab22b80add2b7194b else (if page < 11 then 0x4ba92e564f9b9d645d26c49e92746e65b986e218ac4611186463518a480120e4831207482920948151226229125622512062218876dcd8866dc1b6f6d550f343c983643dd83543c50f660cd8326d49a104189054414109d428109a426da19427da016af4fd26b059fe3f55b046801abc else 0x6e359db6fb5b896fb1c0350213f54ff13f750699b966d59b7506d41c6fc5bee660138e4e5938f4e41392666d3d36651b606669bef6d75bde4d9dbe26f81bdf4cb132d4d21350658134c656534b6561b87657134d656dba96e0db824d3d95f6ef5b856e1195a6e9dba66e05bbe4bc12e2)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x5465a25687dbcc5441a275451a206f39517688dc0f545551a6f35bbf5259a0b5249a066821c086f01c1e514d47367d19f651c5bad51d99f851c99f36ec14746fd1bac6ebdbab7059bae6fc94265089424508d9da50e143f67819d96e3d9dd50e99d76e2d9dc6fc1b8a677d9d86779c04 else (if page < 14 then 0x5989c097035664716d64b593564f6be1afa6fddaf76be5afe6fe9afc6fe5afb7165ad057e95f257d95f4587161e588961d71055686b15ac76b11aca6f25ac66f19ac86f1dc486a55551554da945555a9b6e51b916a5db9070bda936e4da9970dda1753cd4e453b54e953a14e65459a22 else 0x6cf97d05f4db3f6d09c285f457d46d01b4370a5b4570adc546d057d86d11c2a6d19c2c6d1dc2d7159c635ed97c25f0db347091b265dd17715dcdb2b6cb9c4f7081c4e71816eb5bc56f36c8dc1a6c95c4b71756da5b456cb5b356e35b916e75b95b185b99c45594d6636c2dc0c5981b08)) else (if page < 16 then 0x18ec62b71a57ca71a17845bb5c627185655717963a582d56c70f953b53d5c225201c1c703942a700940a6fad3a76f753554cd1bbc4bc9ba56e59b80469db6e4319b3d419db313ea5b113c6db013ad4e046b65ab33391a8869d9a1822e19a6203d981650192a0e79d0b5f197ce5f3d7d2 else (if page < 17 then 0x387cd80318cc5c3128c4830e4c3630a8c233074acf2614967259892b24a8929248c922247c912244090f240890023fc8f71f547441cf873b1c6470f1c287081bec6ef1b986e51b906e31b886e11b7c6de1b746c71b106c01afc6a41a8069e1a706991a586551950650193864b18fc63c else 0x418cfd83a14e8239fce7939d8e7139b0e6b399ce633ac0e5b3964da43658d8d32b4ca83238b7c5704b06416cb043ab4b03214083f56dce9922cc5a21668599161857915d95a4111ce9710f8bdf10ec44d54094fc4b0d2b94aad1df47351b646d51b4422508241d506e41b4f253c88e31))) else (if page < 21 then (if page < 19 then 0x678d9e17595d5574edd537545d3974d99a566919a36681d64757dd477541d4e74d5d3374c5d637549d3874ddd4f7535d3474c9d3065a5968659d9647589d5d7515d4c7529d2f7585d5474e9d4b7525d2e74b5d2a74a5d26567559c563949c4f713724b55243450160042d12ef4058fee else (if page < 20 then 0x12a00bd12900b807d01e2077c1bc06e01b7067410b03c80bc02e40ae02b00a9083012907f41e700edc017001bfd6fedbdc6f65bbb6ee1bb57579d467571d5a7511d426db5b6c6dadb68759dd607521d59755dd4174fdd3d7599d5b750dd587559d4074f9d3c68b9a2d68a9a29679d9e6 else 0x4b0555f5494b652db0b6b447152458c95284d84e1c3e009b5386cf503854f4f3208f521af8d5d1af4bf31a34bf11ab8cee2fb15633e24d6812ccf8812c0b2912b0b2735984af3564b2112b8c832c7cc8a31f0b2a0424b1c0420b1914a881a149c7bc1ee944a3d689df3d4c9dc274c4b4)) else (if page < 22 then 0x6cb192669c592269b9ad76495ad269b1ab2648daae69adaa86a9da6d60b5a6a60b1a6868119ae66b59fb64c192166419ed647d8dc6c89a0a68099f767bd9e96481819605d91d646d815620987661d186b61a5866617585c616182e608d80a60257db60c582a5f9cd8658b162a4b09526 else (if page < 23 then 0xe5ca39199d5e8336435541712936b95ae86fa9ae77171c5a6ed1c336ecdc4d70c9c476ac5ba46ac1ba36a15c3b6a11c3870d9a6f6d95a5170d1c316e85be77065be66e7dbe570559f26bc99ee6c9d9f06bc5b1d6bbdae46c7dae26555ad36551a8b6541a8a6ae19526adda896449927 else 0x294831c60f8f0840ec5e9414ce1d65e835a3c3035c4b702cd0e098f25b4144c5bc0f6b32cd8b30aa54d74c592f349c4dca0a68a6b62c8a6d57bcdd258258b11219a59012da3e3eb1a3a637cccd17c4e0337b58b063818b407603833bc88c30d2cf033e3435863895cc2a3d5ec63cce32))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x1754de846711614129045333cbd25724a1c2eb5190353894217a160552f06b6376c64174915c65394c8f57ed91822f4f77379da4e49e582711a8322415cd235dd4bd0463d68b52f464a1ba94c81a498ec2ed4bb017a98b55db18e10e317820c908990c218ce0b758aa2f3d4e72848281 else (if page < 26 then 0x65899632c3c04631d446911b047012fc158054c05301300520144057016404e01340562704afd00901313d090664194f4d3d30eb33ac90ae42b1441510dd277495d237485d20747dd1e74713510b7127f031990b18514ce1a4163f0ac4b7f037529d55881c33be86f647d503f4568927 else 0x5dc941921a07ef4f04bee1805a442240f056359a5045c8ed55d0176e4631713411c9645a850d93cd1bfe6ffdbda6f6dbb96ee9b696da9a2b68b19e467959a16689965659999d6d89b5a6631bfc6ea99616535bd86f5db5b6575bb66edd9976d9db66672994e662198d65199e2667d99e)) else (if page < 28 then 0x216da403bfcdcc56d5a5c5fdc5745c5d39761217112850ca52278a7b57d5756606c56a13dcd6157cca7c297d7cc3ef53de5fccfbc6a7d5eb57453913af4b554550a8229c5052695c7826949a48162d5b14554e6f16b5a4531908914aa92b05fa1a56570cc904aa1c64698c774332da4c else (if page < 29 then 0x4a35328296084f5dbc67d0a98a990d6539a4fec7e86d212373dd4dbb36e0f9a6e54f3a18018394335164696913d5350364517d5f032916033d18800412cb46229d8a956c1afd1fc50ee3c197f8573cdfc590448121a975540ad8ed639d8003d149fb60516831634a151314a8a21705ff else 0x46758f120e503c61345ed075d75e4e4c5d9170884d036007c06a105840e4e3818548b15df01952a3028509e82614afc3a503357ac5ec023b29c91ac5fe806a0c745fe36a825457615b222c03f2538422e623c1870cb4bae3e4d5f10e843100e8c42868c87df4bd0e352b192e7351505e))) else (if page < 33 then (if page < 31 then 0xb48293230831856e0ca30f853d90e2cbdb5ffd7f9696d8a544fd7593e0d7a328bc0df1294de24ea86ee0f883a22799a9d27bc48b1be0a4d2298aac2f602d05feccba617d37e383d7520a30eec4fe560a56b01116ca0bdc64354de34a43e7410105a40f55e44c8867e035c84a40e9038 else (if page < 32 then 0x289c0de5da522e457515b0740d3909544243ad820f315436f018128f34c82bb5d7431e63a4a2c0d44de323840725b5d4f659fc3470cf96d35c2c1fe591c66e0ab40db37a89ed5a98807457d5840e817582a489c0625c36e284489b223057a5da177e07800fb03e8cb9047d80e0b510ad else 0x289125045408e811517532824c411af0a042931af434e05ca5ce4489693cd3d20e889749d407309bc691012827c0e903c64a0832e0cc47400fe8e2937390361ac488060342560b882b81e6487b4a0c091691ca640c308c55d7175b45649e5231007159ed5ee5d8c1215de4564462d760)) else (if page < 34 then 0x58f863a53194c341255223c046b90cbcbd10bf54d845ecd3b17759c463bd4a034a16a261ed11e537c6ba58f54d33a515345b78df537e16461a6967c1a617705770b1851a0ae428d969a62816cc37dd0372295044631ce0e389035d3710bef4144b450b1c5b25d9d23b0e5104d0c157ef else (if page < 35 then 0x511343567c47b37c4e6910198eb02251e03bf4a2622d03d20bc0f9e3a8596a106c4171048404001040804e413700b07a6600524e114d198043cd6b3ac576a123d68a28a17120c8c8ae22a4990627d5de287d2771455803413d76b5c686fa5ccc2cc0aac6365c8dab40ad13a436d86b4 else 0x9ec8c05364cb012ec5023a342f30bf14da394d239228c51d2cb54c20e692db4a4165a03313c513353c7633cd3533c4d4c62350901d3471444d41a60ad522d492c3932918a0549f8e7334b04d846e867a68f50ab1cbcd4339c9aeb0a88e891acce6633a006b0a0129762783aa05842e1)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x10884656289842045139d4e6c2ff4ba0d2245e40da01ed5d619d814021b559a21d95ed3c2559402115f80b68b334b507f34dc538952656fb560cede6284ec45cd0eb752a95b619b5ac268e50aa4dfd97c084c0e042504555268a6c1bdd9c04524dcf36cd1fa61380fe01e9598131c290 else (if page < 38 then 0x572c11d2a980ce33a94a31e3d89a3a040c9167c1b33de42b71fc09244e1d39507246c94df467c66f002f10d83e040bc3e50b983f163b80d90a2539c0fbc60c64512b1007c4cc49645de6bc190f3a285eb27e49a317d597b004d6fa362ccf25cd853a537038912314c0124d745624c42e else 0x18c476b027d84963ed6586704a3a028d6570fcd7fe01e0080527414a347412703014f704981251dbd9f95cf08715d9890c5c78e8c020485602c077d0b280be2ea170c5c247cb08b03d53721320408cbe44db85c463f94ba05e05974c8424f0f982e033f57046348d64120185155855d3)) else (if page < 40 then 0x1fd71b30410cc0248d371c9517f2e7428a02502f10bd836c2e8c2ac060c79c2e48291182c1d6391cbe219ac1c40ba93254e19a4107280c11cb422a5c20fab041c1201d642844a30f9145297de4b18be33e655045d3047211a1188429ca5e5ced5a80da528a39209b02708eb410154ae else (if page < 41 then 0x30f836330ac0d63c2c8065c718251ef442b57a402a28a949801795bd0a086f239a0e5a67e87783da80832c3925a56543910310063018823a627082b08e43e86ae8ebe01845c13bf07be27ad60757207e958c5722391828809e567839115c7392402e23ccd21023083604e84a64e34042 else 0x24b17e535b9aa43ab15ff2b60c592b3400763fd65b3c84d6f560543134f828e295c88433008af22149f1242862941ac8f63718a6846c94cd46dd5ab6249a144aa40d504d013b04f003104d54be643861d69895fe203986144a52102d010c235c450d144c80a1e6db3c6cecc6a0608143))) else (if page < 45 then (if page < 43 then 0xd3516d092c21201b57f50c3c246093010e087c32037cd5c50d6c01219ed84c625172d13f5273021407e1ff8d4106a558908040342bed67d1b147a70fa8646083410306308d308c559901c0c5806a8c60512c9a207a13b84c8c65b112c85843bc6065e4d7210da8c6c30513524d4d7e6 else (if page < 44 then 0x878219684458f2a2013005fc85516c47a863c02e5294422763d42341c6827e25d02350910243342d031090824008f422529a5484173c3fd49f0f923d98b7a173842c0f7cb8606881f93bc008d09d95e62b298f65d0c2f40f351aa1030d2002c42a40ad8f023ae89360824ef917182ec else 0x8e086016440ff09246280ac8d3400944cb04c8354623989856cd89b3bbc217633434e1ab500b095c110471d30b0a483fb459442a21657a90c540981040407099012c10802331fd0021089061159d8f722995acd108525349542260884a313c491f301bd59756883c73bd825909606e8)) else (if page < 47 then (if page < 46 then 0x11851672b0017657f4f1e04303d149748381d203f9521cd514df023c0914be92ea8a592aa0171135c12e097512f0fb8c3128755d754c825b0040fed09718f70d78fcd1b5d4b700601733760a5c026941e18dcfaa527971900f83f52a382410fdc2631024a665e848c723255b40db42f5 else 0x7f11ed17cd9f9f7b15fe07ce5ec87ed5f307f99ed07f0dfc276f5e697681ddc79d5d9e77e1e6e791dd727655db07775e99770dda379bdd717a09d9776b1ea275dddeb7aa4c8505d0d6a0cecb416838c1510cd735156807d1bb41a1139483c0fadaa62ed80a45cb8a2536f9acb08c022f) else (if page < 48 then 0x80da05e810e08d8116051844606780fa11080fe053827e08b82ba09d81920e180ce05980ea02c818609e816a02480860aa811a10f849a10e80c605b83ea02881aa05882920a882be0a782e2080822a04f819a0b27bedf587b95f847be5f737e39f627ff9ed97dd1f9c8001ed87d25ee3 else 0x84a6029822202b80aa0ee8212085849205681560fb83b6057834e081))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x1a21ee10703b03e1560ea0e22150581640c42b120801a0241f40e53b300112012d25f0660690c52ef05b0622a001d0b51770422270590c728b1b51b70fa00d0e101f2490f704f15a13312125e2252aa0782c43641f214337309110214a004020 else 0x761601120d921c29701702e1ad1410bb2f42f221b07c17902c17d2e32f62db0891802af2540a60b41761c714e12219009538037f06f25c20004e12a00f0d826a1730ae2ea31a00a0fe1472a813d24c0a02a71542682dc1e907905306816e153) else (if page < 3 then 0x490f822a10e1c426401314609800513413b1091441781bd35731f0b01bc2f028a1d827f35a0810752010f10ff07018516f04014818f16606307732410b28e2903400852ed22012f13f37b1fc3c406b13800e07126f0510c122c23839c33c34b else (if page < 4 then 0xac0df00001e28d0b32890af2a209709e17b1f60d31991961300a50fc06c0d610d1371551130022d22e002129d2ba3283413502fd0410e627128117009c03f2391e81390300330542b32da14c2b236014527d35305614b24609017418c07d018 else 0x8c0a92820062f816702724a3b828505d39719a11514f28038f3a408f0d721814011727a1a710404d21f21028633633205e37910131721425900b33935c0090c924f0120a106701905705f0f21d606506e17e0b90521e004712e0db2de36601b))) else (if page < 7 then (if page < 6 then 0x18224702f04804615f07304a1362f32e90831e303d35108402a0ed0c300305a05c27713a09b0f629310c1972a42e58651fa2792d32c706031c2940922cc16a06134d0820150b80ec0230b709628f28328729a09f3843bd2660451310871dd17f else 0x4c2701e50e80bc1860ee04b0c61611591510c82a302617126908a29f13526d34627c1102671051eb18408e19834c2d42b03492350720cd0800322d611c10839a0b23b020c2d930e0aa1ed2e229638e1fd36708820417533a0c00990a33a500c) else (if page < 8 then 0x1b20bf16805040207e19c1571691030a716c11112b1630a211800801608608b1881271290fd18106a02911925a2fc2730373be1ef03c0be1ce0dd1252b40250da2952c30f40ef11e1ff07418b0071061a51e12d018318a02b1c11873002b5011 else (if page < 9 then 0x22906411d0f92cf20f2982e12113b925b0ba12c17a0ca1950ce0943270ab1c61c91931c31002020fb03110a01409d19b1b919f1d302d22d0930de07b3981dc15c25d11403411b4330d219d0e024217c1cf0a414d22639913e3353930b62ee1cc else 0x1b61e413201c2f51c520526311610f07f08d17203815001016d2452a938326509a3862e72df07a0551f52281db34e31518e2c62f12fa044337))))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3583b5c9dc0f26699a5877e6699a1234599890d25f4788706f7156f792664e5b17583053e6638c00050fc0866240031440c01e5ed54a222e5137025615c890598046450459ee7313c2d8015b0e60b0fd else (if page < 2 then 0x96dfa304718624c1100a2647f295ce5e59c220a11710a998ec22de509c424442842e3e268235555b4391f4d56a0916b0703643cc792cd010d07219fc04459495bf6e1782fd7c4157b512419981e3709e else 0x7f9db999bb1d6344215153a02080653e994998ad3e053998ff8b18f4fa667d4663ba09609f04484a520f5884d759e5060cb73d94d17e2e86958010c44b5a39693f7adae1a988509ec24d705d1532999a)) else (if page < 4 then 0x2884f79ced894178f0be04966999d29990d28e66745b95b95099839999bc998db0ba66998380560d3fa197666640dd51f0564b0eb99a663ca0f99a6699a2f66e6699a31455b306db7098345b66621584 else (if page < 5 then 0x23e05132662d16834c8a3a5776b0b503e6350cef241040aa337c8587a2667a66676266998610382b999d08f5978466678def4a65d4ca1339c7d7cda8970bc3a96425e232cd960f5cb699267d80347627 else 0x501091ba0b3d2321c0b107c64618c3152596c0d827c41955f4999567ddfd4e89b998357c6666d87e5ea6699a15998106d6667e03a3a048102666d2574c462820cd318029989d138b8328b201a661d92a))) else (if page < 9 then (if page < 7 then 0x99a662c0ac99a6687e660626506666999ff99a6699a661de6699a6699a6649e6672a669983f99a6687a66839f9881333c5a258cf08c2668a6669986027245998c2735c6999ea70dba281a471d7f79869 else (if page < 8 then 0x73e666288d9995f99a66998f39282f9980799a667743e63a6669666114d499a666f6645ce667250699a665061692266998a99990c99a668766699a66829da99a0099a668aa6618e2b980bb8a26671266 else 0x99a6699a6699a663548399a666766699a6699a6699a6686c84998bd8fe49076070326699a6699891492669987b1ca669992b99a660dd1b99a668dd238ea669999299a669983299a6697d8799a262905a)) else (if page < 10 then 0x2a266325a99992857a665a66699a6678266369be21e666ae66998556bc4769d45944ba97a6699a660a40d8505b8d5e246a6699a669986799a6699a66452669984b9993804e665f8c59526699a0c99a66 else (if page < 11 then 0x99a6699a66998e199a6699a66705d733ccc0cd9f1a26699a669980b94c4d12666999626c8f7998226b66638a669994999a391e98c751595966699895530963ee66068aa3e666529224da6652d3d36530 else 0x99a66375e199a429993b9986c984745d87390cab0960124a66998525d66693a66586661b58d8e0e493502998461acce6466699998999a0574e5999c88ee669995799a6699a66572449980974e6699a66)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x99a6699881999854626690121812669992099a6699a6699a6699a66998e08b6669989899a6699a662ba669995a9985199a664726691a6699a6699a669999099a6699a6699a6699a6699a6699a66999c2 else (if page < 14 then 0x1766699a6623a6647a6699a6699a660166699a6699a6699a6699a6699a66625019980899a66998cb99a6699917998a799a662be6699a66322665c4de99a47551a12026667a66999aa99a6699a6637c94 else 0x999de51a6699a668d93799a6699a660b6669999399a6699a6699a6699a6699a666052e99a6699a6699a66998829999581a174d26699a6680e6699a664bd8b99a6699a6699a6699a4f9994794a669985e)) else (if page < 16 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a669988c99a6699a66 else (if page < 17 then 0x99a6699a6699a6699a6699a6699a668426699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66999fb99a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66))) else (if page < 21 then (if page < 19 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 20 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66)) else (if page < 22 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 23 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 26 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66)) else (if page < 28 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 29 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66))) else (if page < 33 then (if page < 31 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 32 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66)) else (if page < 34 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a665826699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 35 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 38 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66)) else (if page < 40 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 41 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66))) else (if page < 45 then (if page < 43 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else (if page < 44 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66)) else (if page < 47 then (if page < 46 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66) else (if page < 48 then 0x99a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a6699a66 else 0x99a6699a6699a6699a6699a6699a6699a6699a66))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x10404201d008c201d00c80470808403e0118202100f8046100f806402319088c101c80840331802c00e004001900b00500111804c00e004001900b00500111804c016007002000c80580111804c016007002000c80500113205901080666407202100ccc816403201599010806402bc808403201599010806402f3201900b80562e1158b843e5c0ae01900bd700c805c00f5c03e01900bfc032017003da825406a0159502a80d402b2a05500a80165406a015002d501a805400b2a05500c80565406a01900ad501a806402b2a01900a8016a806402a005d4032015002ea01d00c8057a01900a801684122021008e102880840231002800c004001100700300111004800c00400110070030011100480140060011007003001110048014006002000880380191004801400600200088030011220510108046440a2011007c8808402200f8f02780bc01f1e04f007801e780bc01e0078f027804401f3c05e011007cf00f804401f1e011007801e7804401e007bc02200f003d1024804401324052019004d20190088026480a4012005920190048016900c802400b48044012005c8044012005,0xd250cf70cca0c9c0c6e0c410c2b0bfd0b990b350ad10a6d0a3e0a0f09e009b1098409550926091008fa08cb089d086f0843081407e507b607870759072a06fb06cd069e06700643061605ea05bb058d052904c5046103fd0399036a033b030c02dd02ae02800251022301f501c60198016b013d010f00e200b400860059002c0000) else (if page < 2 then (0x8203901b80a6080e406e0359b84a66e1119b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016ee03f01b809e6a1299a84666a1119a01d007803801a80c80480149a02d00e803c01c00d4048014f407203500af2035019809666115b505980d40676603b01b80ce5e1299784465c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003b780fc05e00fde02f013803ff017809c01fbc05e02b007fe02f015803ef015809c01f2908cca4223d20a903480a7c81a40720299401a007003001480980480089402a007003001480980480089402a00d003001480980480089402a00d003801800a4048008a903480a40135206901c80a6a40d2031014d481a4052025a901c80a404b52069014809f480a404e025e4052027012c9c21f520a7014809e9c06e029013ee029013801f380bc052027bc052027003ee02f014809e42115e1050818404320050018008002100f0070031420610208086840c2021008d08104042011c204101080468408202100ce102080840334202100c8047080840320118202100c80470808403a011,0xcf00cc20c940c7e0c680c040ba00b720b5c0b460b300acc0a680a3b0a0e09f809c9099a0984096e090a08a60842081407e607b9078b075e0731071b070506d606a8064405e0057c051804e904ba048b045c042d03fe03d003a3038d035e032f030202d402a7027a0264023501d101a201730144011600e700b9008a005c002e0000) else (0x57024811c00f9c0ae049023cf024811c00f5c09e049023d1422b4409a049022e2815408a005c5026811400b9409a045002e2815409a045aa04d022801714092045002e5024811400b8a0550248116a812408a005ca05502481171409a049022cd024811400b5409a049022d0426b41097d042534108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203c01c00c004182081020808604082031010e081040720218203d01c80860408203f010c101f80e4043820bf02080fe040fe04101fdf81fc07e037fe03f01d80befc0fe04101fff02080fc03ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b80bff810407e03b8203f01d80be721219c02e00f004001c80d8068018b901c80a4033e407202900cdc8104072019f204101c8066e4082039014f902080e40530407202900cf901c80d4033e4072035014f20350148066e408203901af902080e406b0407203500cc101c80d4053c80dc052019,0xbf70bc90b9b0b6d0b3f0b290afb0acc0a9d0a6f0a400a1209e309b509860958092a08fb08cd089f08890873085d0847083107cd0769070506a106720643061405e605b70589055a052b04fc04ce049f04710443041503e603b8038a035c032e031802b402850257022801fa01cb019d016f0141011300e600b70089005b002d0000))) else (if page < 4 then (0x1a20610288047881840a2011d10288124023c40a2049008e881840a2049c20510248047881840a2049d10288134023c40a204d008e102881340234409a049008f10288134093840a204d024f1028813c023840a204f008d10278124023c40a204f024e1028813c0934409e04d008e1028813c09b4409e04d024d3c2534f088f1037814409f4e06701b80a004f025011801d4e06701b80bc050027811801dbc0be04f007ef027811c01f7c09e047007ef027812c01f7c09e04b007d342934d0a0d3426f4d094d34223ba0cd02e81369806c02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0220033340ba04d022ed02e813408b6c09e04d025d242834909ad242534908cd24223e40d2059024d200d0058028012408c04400452019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c012408c04400452019006802c014009204600452019006802c01400920440046902c8144093a40a2049023e4812408e045b204902381168e117a204f024811f1c09e047003e3815c092047,0xcd90caa0c7c0c4d0c1f0bf00bc20b940b650b370b090adb0aad0a7f0a510a2309f509c70999096b093d090f08f908e308b5085107ed07bf079107630735070706f106db06c506af0699066a060605a2053e050f04e104b3049d04870471045b0445041703b3034f02eb0287022301bf015b012d00ff00d000a2008c005e002f0000) else (if page < 5 then (0x1be06102f815ff81840be057c205f02b813ff81840be05bae845eb80dc03e01740b40540260073740fa05d026ee81740aa04dfa05d02a8137740fa06102efd030817403bba06102e81370817409a01dfa06102e8137740c205d02ae102e815403bf40c205d02ae102e815409b740b6055026fd03081740b7b207902c8067640b204900cec81e40b2049f20590248067640f206102cf90308164033b206102c812708164092019f206102c8127640f205902af902c8154033b205902a8127c81640aa049f206102c8157081640aa049d902c815c033e40b205700cf902c815c093840b205700cf903081640af840b2057024f902c815c0ab640ae055024e102c815c0ab570a4d5c2835606b01d80bc05802b814808d5606b01d80bc05802b814802d5606b01d80b0057029011802d5606b01d80bc05802b811802ddc0ae04700beb817c0ae017ee05f02b805ef815c08e017ee05f02b811ea80d403a01700b00550290112a80d403a01700b00550290053540ba05500aea81d40ba055ea05d02a8057a81740aa045d502e81640abd40aa05300ae9816c0ae053,0xcc50c960c680c3a0c0c0bf60b920b630b340b060ad70aa90a7a0a4c0a1e09ef09c1099309650937090908da08ab087c084e081f07f107c2079407660737070906da06ac067e0650062105f305c505970569053b050d04df04b1049b0485042103bd035902f502c70298026a023c020e01aa0146011700e800ba008c005d002f0000) else (0xb884d6e2129b88466e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c010007103601a00a0030ef03f81bc05fde07f037813ff81bc09e02ffe06f03380bfbc0e206f017f1037813c05fde07f03881bff81c40de02ffe071037813ff81c40de067fe07103781afa40d2049014f481e40d2049f206902480a7881a4092029f207103480a7c81c40d2049d206502480a7c81a40ca029f206903281274819c092029f206903380a7c81a40ce049b0855ec214fb08536c2149b08506c2135b084bec2129b08466c2111808384102061b002000c205e02e01600a0020b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01600a0020b0038010006102e01600a0020e10408184043c20810308147840c2059010f082040c2059810308164043c206102e8087081740b2021af03780fc05f02d015809c01edf03f817c09fbe07f02f815ff817c0ae01ffe05f02b813ff817c0b604ffe05f02d815f7c0fe06102fff030817c03fbe06102f813ff81840be04f,0xc280c120bfc0be60bd00b6c0b080aa40a750a460a1809ea09bb098d095e0930090208d408a608770848081a07ec07be079007620734070606d806aa067c06660650063a0624060e05f805e205cc05b605a00570050c04a8044403e0037c034d031e02ef02c002910262023401d001a101720144011600e800ba008b005d002e0000)))) else (if page < 9 then (if page < 7 then (0x17d094df42237c07e02000fa07a03601700797c07e02000fa0740360170079fa07d03a8177e81ec0ea05dfb03f81ec0b7f607f03e81eff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc855ef214fbc8536f2149bc8506f2135bc84bef2129bc8466f2111bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a40b30207903480e7c81dc0d20398103c81dc0d3e40ee075034c081fc0f2077f703f81dc06fee07f03b815fdc0f207701bfb81e40ee057f207702b80dfc81dc0ce057fe07903b80dff81e40ee057fe07903b819eea115ba03d00f807503901900a8034f503a815406bf40ea05501afa81e40ea035f503c81d40abe40ea05501af903a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065fa07503980d7c81d40e6055b88586e2155b8853ee214db88526e2141,0xb7d0b670b510aed0a890a5a0a2c09fd09ce09a009720944092e0918090208ec08d608c008aa0894087e08680852083c07d80774071006ac064805e405b505860558052904fb04cc049d046e043f041003e203b403860358032a031402b002810253022401f501c70199016a013c010e00e000b20084006e00580042002c00160000) else (if page < 8 then (0xd0058028012208e0460223401600910470230110010d0058028012208e0460043401600a00488230110010cf057827c11f5e08f043803f3c15e08f043e7824411e00fcf057824411f9e09f048823ebc13e091047c8823c10e00fcf048823c10f5e091047821f64192099044c04102061020c04102071020c081c40c20418082040f20418103c8184083020790388106040f2071030c081f40e20618082040fa0798103e81e40830207d03c8186040fa079038c0410207f020c0410207f030c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa079bf85e6fe171bf8586fe14dbf8526fe141bf84a6fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efe07702f80fff81dc0de05ffe07b037817ff81ec0ee05ffe07b03b81befa179be85c6fa161be8536fa149be8506fa135,0xc240bce0b780b220acc0a9d0a6e0a3f0a1009e109b209830954092508f608c7089708670838080807d907aa077b074c071c06ed06be068f065f062f060005d105a205730544051504e604b704880472045c04460430041a040403ee03d80374031002ac024801e401800152012400f600c8009a0084006e00580042002c00160000) else (0x1c20a104c808704142099010f08304142099e10508264123820a104c8247841820a104ef0828413a091c10508274123c20a104e82670414209d04cd08274132091e1060828413fc20a104f82470414209f048f0828413e099c1050827c1334209f04c8247841b20a104cec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20b904c80676413208900cec82e4132089d90508264033720a104c8067641720a104cd08264112019b905082641134209904a8066e414209904ad0826412a0899904b82240334209904b80666412e095044d0826412e095d704b821c02fae09f04b821f5c13209700beb82dc1320979904b821c02fae09904b821edc132097043eb827c132097b704f826412f3e09904b821f641aa09904adc82d4132095d505a825402baa0950428056d412a08500aea82d412a085d504c825402b6a09904a80575416a09904acc825410a015d504c825410b6a09904a82175413a09904ada8274132095,0xcd10ca20c730c440c150be60bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b20983092d08d70881082b07d5077f072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 10 then (0x3fc1820bf05de082fc1760afc105f82ec16f800b905b02d015009801c7c03001720b605a0260071f20b904c80e6e415209901cfc82e4152099f906082e4073820b904c80e7e41820b904ce082e4152039f906082e4153820b90548266e416a09901cfc82e416a099f905c82d4153720b50548267e41820b905ae082e416a099c105c82d4153720b705a8266f81700b7059029812c036f605f02e016e0a604b00dafc16e09701bfb82fc16e0b3bf05b82cc12fe80bc05c02d41640a404a5e02e016a0b20520250069e80bc05c02d41640a401a7a02f016a0b20520250069e80bc05c02d414809401a7a82e416a035f505c82d4167e60bb05a82cedc16a0b3019dd82dc16a0b3be05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbbc15e0a7047f782fc15e0a7bf05782ac11fd00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051d00b805802a41480880147482e4152029e905c82a414bd20a905380a6e41520a7014f482e41520a7af053821c04fce0b7057829ea414e087013db82a414e027af054829c04f5e0a9053821f8014209e04e0260120020e10608284043c20a1048808704142091010f08304142091,0xe7e0e4f0e200df10d9b0d450d160ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a550a2609d0097a094b091c08ed0897084107eb0795073f071006e106b20683065405fe05a80552052304f404c5046f041903c3036d031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (if page < 11 then (0x7703781a00cf063023809ddc0de067832818c08e02777833c19608fef06f833c197d80dc06803341940c404676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099d60cf066832f6c19e0cd065f883a41a20c9e806c03401920c60620223601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c4044012364192089024f48364192049d90688324093b20c90628127641920c7024e8832418e049c90638314093ae0c7043811f9c19e0c7043eb833c18e047d7067831c10f920c7043811f9c1920c7043eb832418e087e706b832418f9e0c9063821f9c19e0c9063eb833c1920c7d906a832418baa0c504281173418a085022f2833418a085d5066831408baa0cd06282172418a085022ea832418a045d5064831410b9a0c906282175419a0c9062c001820be05e02e01600a080030417c0bc05c02c00810006082f81780b00500102000c105e02e01600a00204041820a1020c041820b9020e082e4142041c105e8284083820bf05882870417e0b9020ff82fc16e09fff05f82dc15f820bf05780fffc1820bf057e082fc15e09fc105f82dc07ffe0c105f82df0417e0b704fe082fc16e0af,0xe0f0db90d630d340d050caf0c590c030bad0b7e0b4f0b200aca0a740a1e09c809720943091408e508b608870858082907fa07cb079c076d073e070f06e006b106820653062405f505c6059705680539050a04db04ac047d044e041f03c80371031a02c3029302630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3841b20d7064ec835c1aa099f906c835c1abb20d706a8327841b20d706af0837c1b20d7f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056df06b825c0afee0df06b825f7c1ae0c704bef835c1a6097d906b831c0afbe0d906b815fe41ea0d906af083741b20d5f406e03601aa0d20620253701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054f506c835412bb20d50628157641aa0c504afa83641aa0c5dd06c835412bea0dd06c8357741aa0d3062ec835c1aa0d3db06a834c0a7e60db06a834fcc1ae0d5069ed835c1aa0d3e006883381980c80480143c01a20ce0660320120050e106882440a3e20e10688147c41c20d1048f88344192051f10688324123c20d10648147841a20c9048f883841a20c9f10688334123c20d10668147841a20cd048f883841a20cdf10688334193c20d10668327c41a20cf028f8834419e091f1070834419fe20d10678327841a20cf064e8833c19a091f1068833c19bc20d106783374419e0cd064f883bc1a20cfee06f034019e0ca063013b781a00cf065031811c04e,0xde20db30d840d550d260cf70cc80c720c1c0bc60b700b410b120ae30ab40a850a560a2709f809a2094c08f608a0084a07f407c5079607670738070906da06ab067c064d061e05ef05c0056a051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2020e106c8186020e106c8287841b20d1050c041c20d9068f083741420618083841ba0a1e106e83440c3c20dd0688286020e106e8347841ba0d9030f083741b20a18083841ba0d9e106f83440c3c20df06e8187841be0dd068ef836c1ae0cfff070837c0bffe0e106f827f841be0cf02ff0837c19e09fe106f835c13ffe0e106f835f841be0d7067c041fa0e106efe03801ba0da06602700b9fa0dd0668177f41ba0cd04efe83741aa09ddd06a83340bbfa0dd06a8337f41c20dd02efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05dfd07083741abc20dd06a8337f41ba0db066ee836c1aa0cdfd07083741b7c20dd06d8337841ba0db06afc03801b20d606a03200b1f00d906b035019009802c7c03801b20d606402600b1f00e006c835019009802c7c8364192099e106c82640b3f20e106c8167e41c20d904cf08364192099f90708364193f20d906a8267641aa0c902cec8354192099f906c8354193c20d906a8267e41c20d906af083641aa0c9f906c835c133b20d70648267841b20d704cfc83841b20d7,0xc8a0c5a0c2a0bfb0bcb0b9c0b6c0b3d0b0e0ade0aaf0a800a500a2109f209c3099409650936090708d808a9087a084b081b07c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a60477042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 14 then (0x3e41ee0e703bfc83dc1ce0d7ff07c83dc1aff20f707981dffc1f20f7079fa835416a075fd07a82d40ebfa0f506a81d7f41ea0d505afe83d41ca0b5fd07a83941abf20f506a82d7e41ea0e505afe83e41ea0b5fd07c83d41abfa0f507982d7f41ea0f306afc83d41e60b5fd07c83d41e70007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00387883441620718083c41620718083c41a2071f107482c40e30107883bc1d3fc0ef075039819c0ae0377f83bc19e0afff077839c15fe20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833fc41de0eb057f883bc1d60cfff07883bc1d7f20e906482a7c41d20a9034f883a4192069f10748324153f20f107481a7e41e20e9054fc83c41d20c9f90748394193e20e907282a7c41d20e5064fc83c41d20e5e90738324153f20e90738327c41d20e7054fc83c41d20e78003841bc0dc06c03401410007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841a20618083841a20a1,0xdca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d09f6099f094908f2089b086c083c080c07dd07ad0757072806f906ca069b066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c00269021201bc0165010e00b7006000300000) else (0x2020f10708306020f90608206020f90708206020f90708306020f90788306020f90788386020fd0608206020fd0708206020fd0708306020fd0788306020fd0788386020fd07c8306020fd07c8386020fd07c83c6020ff0708306020ff0788206020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07b03b81bc0be03f7f83ec17e07fff07d837c0fffe0fb06f82fffc1f60ef06fc001fa0fa07a03b01b80bc8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f41ba0bd8083f41ea0bd8083f41ea0edfd07d83d41bbfa0fb07a83b6020fd07d83d7f81f60f2075036817407afd07d82ec0f7fa0fb07581eff41f60eb05dfe83ec1e60dbff07e83ec177fe0fd07d83affc1fa0fb079c001f20f607a03a01b00788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f40740360170078f906c82e40f3f20e906c81e6020f906c81e7e41ea0d903cfc83d41d20b9f907b83640f30107c83dc1d3fc0f807b83c81cc0b603b7f83dc1ce077ff07b839c16ffe0f7079835fe41ee0d703bfc83dc1ae0b7,0xd920d620d320d020cd20ca20c720c420c120be20bb20b820b520b220af20ac20a920a620a320a0209d209a209720942091208bb088c085d082e07ff07a8075106fb06a406740644061405e505b605860530050104d204a304740445041603e70390033902e3028c025d022e01fe01cf01a00171014100eb00bc008d005e002f0000))) else (if page < 16 then (0x15209904880a4032011cb04b8244096017008c02100804101ff07f7f40f9fb03d7e41f1f707b7dc0edf507a7d40e9f10387bc0dde90747a40d1e103077c1bddf02f7741b9d906c7640b1d706b75c0add506a7540a9d306974c0a5d102873c19dcf027734199cb065724191c902471c18dc5022704181c10206fc17dbf01f6e4171b901c6dc16db701b6d4069b30596bc15daf0176a4151a70536841419900c65c12d9700b6541299104863c11d890044001fe0fe07e83f01f60fa07b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07803801800808083841820818083c41820818083c41c2081,0x859081007c707b007990783076d07570741072b071506ff06e906d306bd06a70691067b0665064f06390623060d05f705e105cb05b5059f05890573055d05470531051b050504ef04d904c304ad04970481046b0455043f0429041303fd03e703d103bb03a5038f03790363034d03370321030b02f502df00e70090006000300000) else (if page < 17 then (0x1c20c105a8184082035e106082cc0c2041019fe83e415207d03c80a7e41e20a903c81c4053fa0e105481f40c2029f106e82a40e205d014fc832415207902480a7c41920a903881240539a0c90548134092029f106082a40e2041014e4830415204902080a7c419a0a10388134043f20e104c81e40c2019e106482640c204900cee832413205d0248066020b504c820406a019f905a82640f203500cf082d413206101a80674c16a09902980d4033a20b504c814406a019c905a826409203500cf782cc13206f01980674416609902880cc033920b304c8124066019f905482640f202900cfa82a41320750148067c415209903880a4033920a904c8124052019f106482540e204900afc83c41220790388047f41c209103e8184023e20e104881c40c2011e106682440c204d008fd832c12207b0258047c41920910388124023c20c90488184092011cd064824409a049008f083141220610228047e418209103c8104023e20c104881c4082011e906082440d2041008f0830412206102080477c18209102f8104023ba0c10488174082011cd060824409a041008e483041220490208047141820910228104023c20b5048818406a011c105a8244082035008fd82cc12207b01980475416609102a80cc023e20a904881c4052011d305482440a6029008e682a412204d01480472415209102480a40238a0a90488114052011c10548244082029008fe826412207d00c8047e413209103c8064023c20990488184032011d304c82440a6019008e4826412204900c8046d413209101a80640236609904880cc032011,0x124111f811af1166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x618300081800430207f02d80fc036fc05b01f006df00b603c00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006d860b601b5b010c06d800b602000db5016805401a6002d0080034b605a00d8069fc0ae03f00bbc015c0700175b02b806c02eb605400d8051e00a30387801c0047800a30206001000476c0a301b5b00d8047c00980300062d813003600c78024c0e16c09301b4c024c031a809002a00433812004e008660240098010c004801000216c09001b0042b812002e00878022c0e1e0070005db022c06d6c036005d4022c05150028005c9802ff41f20e103e81e40c3fa0f107081f40e2061f507883340ea071026f8838419a0710308137c41b20cd038816409bc20d706481840ae049e106983240c2053024f8833419207102681278419a0c90308134093be0cd064817c09a049f907883040f2071020fe838418207d0308107f419a0c103e8134083e20c906081c4092041e106483040c2049020f8832417207102480e7341920b90268124073fa0d505a81f40aa035,0xc830c610c3f0c100be10bb20b830b540b250af60ac70a980a690a470a2509f609c709980969093a090b08dc08ad088b086908470825080307e107b207830761073f071d06ee06bf069006610632060305e105bf059d057b05590537052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 21 then (if page < 19 then (0x724b8f4133a92d3d04cc126083041724c105a93049720f24b906092d41d496a0c1f6082095f7d7a082579f5c82095d7d6a082560fb03d81eb9f607ad7d83eb8f79f5c7b07d69efbeb4f75f5a7b04181ec0f5c8303d6a0f9eb506082e3de4171ec105a7be82d3dd4169ec1e6092091f797a482479e5c92091d796a482460f303981cb9e6072d7983cb8e79e5c7307969cc126073039724c0e5a9304971cf24b8e6092d39d4969cf02377eee36dec4358ff03c00fc070fc07801f00e1f00f003c01c3c01c00700307803580e0056f006a01c00a9e00ce038013bc01980700267803200e0048f006181c3c00e0043ce061813bc0180070020660300098040,0x7e707c1079b07810767074d0733071a070006e706c0069a0674064e0634061a060005e605cd05b3059a05810567054d0533051a050004e704cd04b4049b0474044e0428040203e803ce03b4039a03810367034d0333031902ff02e602cc02b3029b0283026b023c020d01de01af01800151012200f300c400a20080005e002f0000) else (if page < 20 then (0x4d00e80366803400b3402200d8803400b1c04e0078e017003ce017003c7007801e7007801ee00f003ce009003c501280162805400b1401a005a803400b1401200594012005a802400b0e00785002c3003c6007e005836c0f41abedaf3d06af36b8f41abadad3d06ac1d60720d1e7571c83460f306d066f3cb9b419baf2d6d066c1d5cf30756bcc1e5cebcf2e7583cb5d75e5aeb07d83a8317df5eea0c5e7d73a83175f5aea0c583ec1b60dae7d836b5f60fae6de7d736c1f5adbefad6dd7d6b6c1d60db06d73ac1b5aeb075736f3ab9b60ead6df756b6ebab5b6083039050fa0bce4143c82e39050ea0b4e414304981e8267d25e7a099,0x7b30792077107500731071006ef06cf06ae068e066f064f062e060d05ec05cd05ac058c056d05580543052f051c050c04e504bf04990473044c042603ff03d903b30399037f0365034c0332031902f202cc02a602800266024c0232021801ff01e501cc01b30199017f0165014b0132011800ff00e600bf00990073004d00260000) else (0xe206d026fd03881b7881b40cb9c08e027ee067013ef033809f7819c08fd40d2065f3039f28197d816c0a7f407a035fa04101ec101e8076080f406bf407a03bf40760358203d01dfb01d80afd80fc077c4062011e2041018c10188047880c4053880a402304062029c405e01182031017e202f014f681b6f407b62031da00dda03df401bb404b28037d012ed018e200df406388096b006fa02bac04b5602bec05e02ba5012ea025002e501480969012801750148096f807c01f7c03e0178403e00fba01d00ac201d00aed816eec0773e01fb603bb601fec03f1a00d,0x6d806b70696067506540633061205f105d005bb05a60585056405430522050104e004c0049f047e045d043c041b03fa03d903b903980378035703370322030d02f802e402d002bd02a902960283026f025c024902360223021001fd01e801c801b30193017201520132011100f000d000af008f007a00650050003c002800150000))) else (if page < 22 then (0x7682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608dbd055d58297ac15e0abbb05782af9416a0a5b50528217941520a5a90528216d41520a5df05f827f7c13e097bf04f825efc14209fa104f823f7413a08ddd04e82577414209da104e82376817409e04e0248115b60bbdb04fdd827f6c13b7609d9f04ee6827411b9a08d042ce823410b9a091046ce824411b2208d042e3829c10f8e097043d3825c10f8e08f043d3823c10f2e08f043e3822410f4e089043c7822410f8a0a5042e2825410b8a089042d2822410b840a2049022810c084c3042d182161c10bd40e6033f6075039f703a81cfe81b409bf40da065,0x7ab07960781076c07570742072d0718070306ee06d906c406af069a067806560634061205f005ce05ac058a056805460524050204e004be049c047a0431041c040703f203dd03c803b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b501930171014f012d00e400cf00ba00a500840063004200210000) else (if page < 23 then (0x14806401e40d0057028013c092008a003000fe07d02080f806002088024009e04d01780800230007883a01c20cd05801c3b81b40be05802bc14c09e04e024805d2805401a00700290130022000c105f02d4152040dc06803341940c402679834c167f60f3059fd83cc1a7ee0f3059fd83dc1e7f60f5079fe83b419bfa0ed072f883b419bfa0f1076f883b41cbfa0ed075fd83ac157f60eb065f783ac157de0eb065f7839c14fee0ef073f4839c14fee0e9073f783a41cfca0c5052fa839418be40ea07303901840a2f3072f58397ec1b60cbfb06d834fec1be0dbdf06d834f741b60cbdd06d834f7c1ba0dbfd05e8277f417a0b5bd05a8277f41820bdc105e82770417a0b5fd05e82eef41760b5fb05d82cfec17e0bbbf05d82cfc4162091f106082c704162091f105882a6c4152091c105882a7c41620afb10578247041620afb105782a7b01780b00550290119da08d,0xa810a1009ac095508fe0881082a07e00797077507530731070f06ed06cb06a9068706650643062105ff05dd05bb0599057705550533051104ef04cd04ab04890440042b041603f403d203b0038e036c034a0328030602e402c202a0027e025c023a021801f601d401b20190016e014c012a010800e600c400a20080005e00150000) else (0x2800c0040010407c038010460130061024810407001900b00231814c096047022010f2907c01e40ec07403401600710006082d41600a004c8103c41c20a00488230110010fd07c83041700b00500102000c105c02c014003d01afa03041700b50590290129f00a804001e40e806802c00d40600290044a41f008003c81d00d005801c4a015007903400d406002900477037819e0ca044821c09d9009003401840aa04d02480c004001100452019006802b81400920440047083741aa0ba04f0248115f20f607a03c41b00b803c5f01f808003e81e80e805cfd07d827813809204501eef80fc04001f40f406c02a80f3b817c0af047022410e02ec2054828813209204502265011005402400d005001800a404c0110070022000e106f036019a0a00307f03c01de0ed07303380e204fb0038010006102e015c0aa050027f6037019e0cd0620230099e80bc05c02d413208501a4a015006801800a404c00d0045801c008003e81840aa0500248083241840a20490244114089b0038010007f030815c0a00490107c83c41dc0ec06c8340160070f405c02d412808d01a4001e20ee07403400e1840a9051024812208a044d3019606c02e014009a0440067e83e41ea0ea0730308145a808403a01700b0055022009002800c0040017e41ea0ea073030816a0a28003041780b8057810007fe40f107783901840af0517e83ec1d609e04e0248115dc0be057829811c02ed0050024411c0880087d83d01ca0bc05d82e016a034f405c02d416409401a6102881320920488228113fe0fb075827813809204564830814409904902281133605b01d807c03801b80a402c0079483200d00580280124088008fe07c02000fe07903b01b80d005e02c00f80716007002000c20550280134040019b882a00d003801800a4048008bc03e010007903b01a00aa038bf03f810007f03d01b80c204f01f4a015006801c00d40600290047f83f41f609e04e02481150007883b019e0cd05802bc0e16007002000c205e02a81400410007883b81d80e106782c00e1fa0e106e82e813c0920456a02d013809504902100aa035,0x181a17c31752170916a5164e15f815a2154b14f5146b140713a3134d12c3125f120911b3115c110610a2104c0ff60f5e0f070ea40e330ddd0d870d230cb20c5c0beb0b880b3f0af50a9f0a3b09e5094e08f808a1084b07f507ac0763070006b70661060b05b5054404e0044903d803740310029f023b01e50181011d00b900630000)))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then (0x19e0c2058028814009204882301140880087c83d01780b50548250069f20e806783341920c2051026412408a0247403601a00c9062021c0910007f83041780af0500103e41c20c105e02a4140040ee07682bc14c08e0177c832416a0b00548220051f20f10708334152070a4830010004101e00e0060020e805782a414808804380a3e41e20d50668324110048b803c010007d03881a00a0030b0038010006102e014009204100cf8832414009104602200210007f83c41d00d006781c3fc1e20e106e035c1400990305c01e008003881b00d00490180047d01780b50548264128034a0030010004101e00e0032011d60689f107703b01a00c905481c3fc1c20dc06c0340140060fe06002e816c0b005782a814c09e04700f805d0007883a01a00bd0387603701aa0d0066832819208ca0020008203e01e00c005202000cdf01f20f506a82000fa06c02e00f3d01780b805a82a4128034ff07b83a81c80d7061028bc41b80d5066832411804ce106a82f014009d042ca40d803c01800a804800c8c02600c205501c00d40400190047c83c41820bc05c0280081f00c004001e40ec07402c010407c03c01c00c3f41f40f4076038417807ce805c02a414c0880147883a01b00d506683241100488003e41ec0e806483041320788003fc1c20dc06b8280132060a403200f206802b813c092019008d3019806c02e0134092044008c001fa0e106c03341920a00307c02a010007903a015c0920350148047fc1c20df05d027012408ae806102e015e0a905102481140880147402e01600a9052021c051a00cf05782441180880086483081520a204902281130007e83e81c20cd05e01f3fc1f60f304f027012408a9483200d0058028012408c0088003f41f40f406e01f2500a803400d406002900c80236016a0a004c8258110018b404c01d00b003c01c00d404802000c8050011fe0fd07d8384142092048822af20c004802000a004101c0080022008f907882d41520a60446082d41520a604400a3f41c20de06c0340140060e006002000c205c02c014008203c01c00c00411007083441920300100044018008,0x183117a7175116c71671161a15c4157b152514dc1478142213cc136812f712a1124a11e71176112010bc10a4104e0ff80f610f170eb40e430dd20d7c0d260cd00c870c300bbf0b690ad20a7c0a3309d0096c09080897083307cf075206fc067f062905d3057d052604d0046c042203be036802d1026e01f001a7015e010800710000) else (if page < 26 then (0x40e1e70e4971c34e012303879c39e5c70d38048d841c807403601a00ca0440125d02100f404401f00f0076032015009002800c0040016220ba03d00f807803b01900aa2206c01e00c00540240065040d803c01800a804800cb881b007803001500900194104f017807c02000f805801d4d043011804c016007002000f29043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b410420110048014006002000b790420110048014006002000b7f0420110048014006002000b290420110048014006002000b190420110048014006002000b710420110048014006002000b748b4e0a204f008803d740b4e0a20115540450210014004aa808a043002800d980c6a0c005d0100075980c6e0c002065e31a8300081988c720ba01d66031b82e80758e0c1e0b601b63630682d806da28cc20c202168832f8308085bb8d8a0da02d6db06d016b6d1acf591a2f3018e71b183f1a183707174f061746d315ff781b40d806b835018c0c204b02480ac052c004802000da05002080e00400110047283701aa0d006682300991804c01600700350100064022005dc05a828013a09904668033c15e0a00488230021c20dc06c035c19e0cd0500182500a803401240700350148046f01700b505202500fa07903ae0026010005802080f007001900a0044011f00e806002d01600a9052026011003801452019006802c01540a004900880179604f026f803300fa06d8c02600b005701c0080032011003de01f008003e81e40d005502480e2980cc03601700aa04d0248046000f107603401600790348127e41e20c105e0280132040e806b83541920c4044021c0917807c02000fa079034016006a019,0x13fb13ad135f12fb124a11e6118f113810e1107d10190fb50f510eed0e890e250dc10d5d0cf90c950c310be50bb30b740b350ae90ab70a850a530a2109ef09bd098b09590927090208ea08d208ba08a2088a0872085a084207b8073b06e50674062b05d50572050e04ab042103970326030302d4026301f2018e012a00d400710000) else (0xff07e83d01d80dc05e01f3ee07902beb832414009904a022010e018f805b02000f207603a016007c03801b809802de00bc05c026410a07903a81c00aba701780a7b41a00a00488220021e40f107503a41920c20516c02dc14009904a02200317807c02000fe07903401840ae038fd07d83981c80c205102781380920457e83ec1cc0e406d8308145ae0d006783241880990440122fc0fe04001fc0f206e02f010406f0007e83bc1d80e607203701840bc05101f2000fd07d03b01aa0bc03e7403541a00c90630220091fe0fd078835417809e04e024811407cc105e02dc16a0af0500103e01a80590248066000f907403841aa0b805a81e3701a00cd0588154092045c105c81e407307c79eb9f01ab07c7b6b9f01ab07879cb9e01a30787bab9e01a30747b6b9d019b0747bcb9d019b06c7bab9b018b06c7beb9b018b04879cb9201430487a0b92014304079eb9001330407a4b90013303c7a0b8f012b03c7beb8f012b0387a4b8e01230387bcb8e012307c81e3df1cf8d7c69e035412b07c8363df1cf8d7c6b6035418b07c83a3df1ee8e7c73a35f1ae80d506683160f90407be3d01cf8e406be35001aa09904ac1f1ef8e7c71eb5f01ab07883a3de1cf0d786ba034419b07881c3de1cf0d7869c03441230788243de1e90e7872435e1a900d105082460f0f7873c39d5af00d183c3de1cf0e396bc03460e906c7ba39d1ae8d6c06683160e90387ba3ce1ce8e386ba34e01a20cd048c1d1ee8e74736b5d019b0747ba39e5ce8d74066c1b2078f6c79e39b1c78d6c69e035418a0958363db1cfae6c6b603160d8f6c73ab9b1ad80c58244101e90e486a4350014209982440e1e90e486a434e014209182440f1e90f3c72438f1a90d3c050826412b04081e3d01c80d4069e026412b04081c3d01e70e4071c3501a700a104c8246080f40724b901a8009981e3cf1cfae3c69e0256078f3c720b8f1a78095,0x15b81562153f14dc144513d513b21369131312bd124c11cf1179111610a5101a0fc30f6d0ef00e9a0e5e0dfa0da40d750d410d0d0cd90ca50c710c3d0c090bd50ba10b6d0b390b050ad10a9d0a690a3509cd096508d6084707f907910729069a064c05fe0596050704b9046b03dc038e034002d8027001e1017900ea009c004e0000))) else (if page < 28 then (0x1b00c105a82801320880428063f41f60ef07303901840bb0515e01f008003f81e40e805702a80e3f41f20b504c8214069fe0fd078833c122070f907903c41d40e9061028b1016a099048822010be20d006782f815e09104400b80210007f83f41e80d505e827813809204501f3d01b80db06c035c1aa09402a6b833c14c096048822010f0007e83e41d80d505f82f013c09c04902280f9c00c004001840bc05c02801040780380180083c01dc0be05302380e002ef906c035416a09904b02200316007002000fe079030815c09a020fd07c83c41d00d005801c2000fd076036c1aa0bc05a81f3b01780b505802a8122085e806802e01600a9048822010e02800853819c06e02f013c09a04600753019805c0280134088031ff07883b01d00d005801c2c00e004001840bc0580268083e01c008003f81e40d006102b8134070020fe07c0380180081fe05b02b808203ffe07c03981bc0d806b831816c09603b015b1016a094048822010bfc0ee06382d810e04101ffd03b81d80eb06502abfc1fa0f1068033c160070ff07e83c41a00b005781c3f41b60d806b835418809402a5e01f008003c81a00c205701c00dfc014e08703800a404fd00d806783241220880438122c00e004001e40c2057028013c0416007002000f206102a814009a020fd07883041700b00500103fc1fa0fb07883bc1c80c20516a033016807402e01600aa050026811007803801a8053fc1fa0fb07303901840a2fd07c83d41e20ef073033c1840a2e806c03401920a0048822010e0480084001e20ec0740324122070e806c0324188097044021c091e009904b81c00ac0368003c41d00d005002441100700087c83c81d40e90648308145f00f507483981900a803c80a75c1700a004c8250110018e406a03301900c5061015409bfa0f406c0354188094030817409b880a404a0230110085ff07903c41de0e4061028a000ff07883b01ce0b005481c3f81dc0c005b02c015e0a604f023807c02ef506a033018a0c2042015409b0007f83f81f80fb07d03e01e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c706201f5e80ec07403941880a49a02d00e803c01c00d4052014ff05802bc1540a604700bbf41ea0ea07303541840a2,0x1a3d19da1977190618bd1874181e17d5176516da16771621158914f2149c143913c81372130e12b8123b11d71180112a10c6103c10000fc40f3a0ef10e9b0e520dfc0da60d430cd20c890c260bb50b440aee0a8b09da098409140897084007dd0794072306cd066a061405b1054104f804a2043e03b403510159011000ac00560000) else (if page < 29 then (0x37019e0cd06202ac0997007802000e206e0340143801980c003c81840aa05002681240820380107c03801a80c805c028013209404401600310007e83d01d80db05e01f2000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280082500a803c812406a0300148023e41b80d506202d4132054dd06d83601ae0c604b015a6c0b603f81d8070037017809802d98c185f80ec07003501a00cd062027011805c0265f01f20f505a82000fa06c02e00f3e41d00d806a82e016e0b504c825c0f00348003e41e80d805c02dc16a09704a01e00697d07f02000fe07a037017807df40de06e036c1a40caf806002d8150039f10668280122088008714192085e806c03541920c6044012008bd00d5067832414409904902441140880247903c41da0e6061028bc01b00d4068033c19808804381c00910007083601aa0d006682800c12805401a007a0380148023c41aa0cd06482300fa06102efe83c41d00e106802c00e1e20ee074034015e0a604701c005dfe0f107403841a00cf038639061016808403abc83580ec05e02c015c08c016ff07e830415e0a00204001fe0fe07e83f01f60fa07c03d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406803301960ca064031c1880136c03541820b50500264110018e805c02d41600a90530223f41e20e80708324122070d983cc16b2905b01d807c03801b809802daa0a404c8230110085022de01f008003c81d00d005701c6a832416a0910440217fc1e20ec07083401600af0386a82f01700b50590290069700b505902500fa07903ad3019806c02e013c09a0440066c02dc16a09904a022010e0188003f41d80d506682f016a07c8003fc1b40c105e02c01380990490228081fe0da06082fc1380920456d030417e0af04e02481159a0c905a8264110085c6e0da06102e80b404201d7f03bc18008003f81d80bc04101c00bc041fa0ec06a834019a0ca0460216000ff07c83d01b00b704c81e3a01b00cd06483081600a204902441140880240043e018008003c81d00d005802080f00700300106002b810006e02080f8070030017809804000eb0038010006102e016009e020f906c02d41400990440214031a00bd0500244110010,0x19f219a9195218bb183117da1769171216ae164a15f4159e152d1515148b141a1390130512a11258121c11d311b0114d10c3107a0ffd0f990f420edf0e890e190dc30d840d200cd70adf0a7c0a2609d009ad094908f3088f084607e3078d073706d30670060c0581052b04d5048c043303a9034602e2023e01a7011000ac00490000) else (0x3a01ae0d006683241840a204c8248114048fd06e833417409e049022bf41f00e006402f01700b5050026411008502c00d0031fa0f906082c01400990206783341600a0048822010fc20d0060824411808800846013005801c0080032014003c001fa0ec070835416a07cf907a03841b80d506202500a9a00c205782881400920488228110010d005802801220880428043d81bc0d806b83081700a2050026412c0920450158031980c803601a00b80580280134092011002d3412a04401a80300100058802400a004901800bc02200c003c001820be05c0280081820be05a82c01400990205f01f808003e81e40d805c01af0833c15e0a00488230021ae0c906102e016a0a2050026412408a00c7e83e41e80ec06e03040f94806401a00c20570280124010007b002000fe06102e015c0aa0500104400c2050027810406002f008803001110028013c06002f0100044018008aa814806402280d0058028013c09a04900500238181c80da066026d54045012405200a004c4012005002480c0040011002ff83d81e20e106782f80fd0007f83e81ec0e106b82f80fd5502900c804501a00b005002781340920110050022c00e003e81e40c205802801340414806401a00ae055028013c09a049c405882501100858882100880350120064018008002db02a00ec03e01c00dc060029013009002c008e106682c01400910440043c01780b8059025010a07001a55409402a011406801c00bc05200a0044001e20ec070833c15e0708003e41e20ec06482440e1b00c205c029c1440a004c825812408a00c55407a03701b00d506482280a803500c80540150007083781aa0d00500182aa044012008a028013c0600200088028011c20c9058028012208e0460222c20a804c01600700300148090040019004001ea010004101e00dc06a02f0148080011700b0054829011e0870147f03f010007f03e81e80e806e02f017007d0007883b01ce0d005801c2aa02280520110050026300a104c01e40c203800c805001155011402900c80280135501520a704500bc04e00af207883a81d20c2054828b541920a4046022010a015b0038010007d030815c0aa050027de01f008003c81d80d005801ac001f20c10558264080021ee06f033c19a0c6047013ae00f003e81c40d006102800c3fc1fa0c105e02e015e040,0x1a8a1a0019aa18f918a3184d17f71793173c16d9165c1606155514cb1474140313b9136312ff12a9121f11c9115810e710690ff80f5e0f1f0ed30e6f0e190db50d0e0c9d0c2c0bf00b7f0ae80a920a2f09af09580901087707dd078606f9069605fe0581052b04a1044a03fe038d034102e80292023c01cb0167011000ba00560000)))) else (if page < 33 then (if page < 31 then (0x22009002781340600200088022aa04401e009004781c00600200060022800c003e81e408203001000663009802a80e004001900b0023fc1e00e105082640e1fe0f005802a814c08e03800baaa033012008a03601700aa04d02480c00400110057b03c01bc0d8067826410e07002b52019006802a81400920460047c83241840af054828813209204500a35419a0a904c822010baa0cd0548250110085fd07903b41cc0c20517402d41600a90530264111e00e806c034018c0990380123f41f40e507082f016a07c8003f41f40ec06e010407b0007f83e81ec0de05781fa800c003e81e40820380180082900c803c81a00aa050024804400be00cc038004401b760b805b82d414809401a5e01f008003f81e40e806802b8156980f006601f40c204d0220046aa044012008a0278124060020008802aaa02280920110050026800c0040010406a0300148083e817c0bc05d82dc16a0aaa0030010007f02080dc052020a603c019807d030814009a04400653019806c030815409a049008fc030010007f03c81d00b004101b8083541920c105a828013208800c70035419a0c0054828413c0880428083a01840a9053029014409204882280511004801340920300100044011aa0c90588250110085ee05f02c015e0a9048821c05d9e0cd06102a41440a00490244114087f406e03601aa0c905a82140a97807c02000fa07903b0160070035fd07d03d01b80b103e44012006102481040600110060023f01f008003e81e80f207603a01b00b003c01c7b03781ae0d506302580adc0c1e0070ff07883b01c20af04881c2680b403a015407803801a8017e81dc0eb06502f7c41920c205c02a41480a20490228051c20dc06a82f013a0990464001c20dc06c033c140060f807802000f207603881b00d005802800e00615502200cf057823c114050024808002200a8003fc1820bc0578264081fa0f106082f8140040ff07e830416e0a004c8102000f107703b01920b00385801c008003e81e40c205e02a8143f41e20c105c02c01320610108046e206c01e00d406002a0088017d01b80d806a83081700a205002641280920450150031fe0c105a82c01400990206082f016e0b00578280132040,0x192a18c6184617e2177e173516d2162b15bb155714da1491144813ff13a9134612f01299124211de116d113110db106a10060f860f3a0ed60e800e1c0dab0d470cca0c670bea0b6d0b090ac00a5d09e0097d090c08c3085207bb0765074006ea0686064a05cd05770520048903fc03a5035c030602af023e01ce016a00b900630000) else (if page < 32 then (0x5c02800f006002000e2068028010407003001052019006803081540a00490088016000fd07a035419a0bc03e7803b01c00dc06683201880900460140099d00e106c033c1920880438123601aa0cf066832411008702444012004d02480c005e011003dc01e007103701a00a004d0185540bc82a011406801c00bc05200a0045501ec0e4066032010807402e01580880157807c02000f206802b8124070037aa8110048022809e030010004401800a0046a83401920c604401e40d2029f806402000f207403401600a004902200e00115008403401100700300148050018008002f0835419a0c90588132e00f003c81c409a04902080c30015009004001a00a004101c00c00520200088023f41e20ec070835416a07ca403200ee06802c015c09204400b8023841be0cf05d027012408aa003000fa06102080e00600209402a007a03801800a404c008f405e02dc16a0a404a00d2500f005401c00d00410120066a010806802200d406002900c8030010005ff07e83e41d00d806b83540f1f20f407803601ae0c105c02040fa0780380186000f907a03601ae0b704c81e2500a803400dc06002901200228206801c00c00520260120023e41ec0f407403601820788003f41f20ec05f82f016a09e04e024811407ca403200d00580280124088007ff07e83b01b80d505a81f00eb6007002000f206102b813c0400118803841820a1028004401c008a403200d00580268124022005f406082d415209401a50018007f030810406e0290104001f20f606c03541820b503c5b026012e092047821802dd00e106b83401920880438123d41e00b503c81d40e15501140190088028013fa0f907603841b80bc05a81f2c00e004001840b6058028008330169c1b60a201d008803dc20cd058028012208e0444a01e00a803801a007a03800470030010006102e015c0a004101e00e0060020d505c028013209604400636018209904b02501100189c03c81c00c205901c0043f41f40f406a833417807cff07e83e81e80ec06081f25c0ae03700f806002f00b801e3009802a812407002000c80163009802c00e004001900b0016f81600af055029812208701778035418a0700228017341920c205a82881320920450216200900308134060020008802362197c184042,0x19fb196318f2189b181117ae174b16e71683160315791508147b1418138112f712ae124a11a6115010d2107c10180fb40f5e0efa0e700e0d0d760d120cae0c4a0bf40b5c0af80a950a2409c0095c091308af084b07f50792074906fd069a063605dd05870523048c043603e0038a033402de027a021601b2014f0106009600320000) else (0x7803000fa07103401840a004101c00c0041d80e106a83341220850267403601aa0d0064822010a0489402a00f204901a80c0052019980480184092038018006402c0110064001fa0f406e02c40f94006002000f204101a80c00417007801e40e206102680a6e00f003e81c40d00610180047e018008003c81a00b005502080d4060020f806002000fe07903401600820370107e83d01d00e506a832416b7008003c41d80e806802c010007103601a009e04d0186802bc12208c044021c021fe0fd07c83c81cc0e406102d414407cb883300d805c028013408800cfd07c83dc1da0e606b83081457007802000fe071036014009e030f907802140f807001a0063e41c20c104c8250110018fd070834019a0c40460132a010806802a81340700300148064018008002c400c204902080c002200e0060022500a803401240820350148047200d0058028012408802400a00300100058803401600a004602200a00300100044018008aa808a0248064014009aa814105402280d005001c00a4040011006002bb01c20d5066831012204cc005402000d004101c00d40600290100023c01800a804001c40d005002080e00600290100022000e106082e016a0910308046aa04a015008a034010406002901200640157c07e01f40e206102a80d7e41aa0bc05c02d410a034c105b82d416009f04c8102e00f004001c40d004f0178047841ae0c205c02d41440a004c824811408800c6683241840a9051025012408a042d5409402a011406801c00dc06002900500222009003881340400110044401a00b0050022010a0500128080022008df06e036c1b00d506202d013008702a0053601700a004c825010e018ec06e03341940c904881325208402681240480140040017c81e20ef072033c1840a2b003800fa06102a814009204101046013005701c00800320140045801c007d03881840aa0500100067f41f20e106682d40f90007e83d01d80e106682d40f9b00cf06683241880880438122800c0038818408203501800a40416007002000c2057028013c0400198883141080550120064018008002c001f20e8070835416a09903c4001e20ec074033c1600708003f41f40f907602d40f94c06601f40c204f026812400bfa0f907603701aa0c103e7403601a00c905802a41220880438120050010e806c03341920c60440123f41f20ec070837016a07c,0x1b171a8d1a3719d4197018f318a9184517ee178a17001683162d157b152514a8144413e11370131a12c4126e11d71166110210780fe00f940efa0ea40e1a0d760d120c850c2e0bd80b820b1e0a870a17098a093308a8081e07c80772070e06b8064705e30572052904c5046203f10380030f02ab025401fd0199014300ac00560000))) else (if page < 34 then (0x4001fa0ec06e02f00f807903ac641800a804001a00820380148064023fa0e106c03541a00c10500183f41c20d806683241820a00307f83841820bc0578280081fa0e8072832416a0a40428192f00f804001fc0fa07902b81540717004001c40dc06802680c00234009402a010006802080f80700300148080011d00c105a82c015208801452019006802c015409a0490088023f41e20e106c0334140060e8070835c19e0c904c8220091c0c2e008003901c40d8068032014009e030e106783081600a2050024812208a0440043fc1c20c105a82c015e0a004cff83f41f60e106f827012408a8003fc1fa0ec07083701b00bf05e02800f8060a003000fa07102080f8070030fd07c83a01c20d805c02d40f1c20cf06082dc13e087cf053025811c088043811ffc1e20e106c033c140060b803c01000710340134060011ff07e83b01b80bc03e01e40ebfe0fd070833c19a0a00307b02f81700b7057826410e036f007483981900b505281a3041780b8058028010207d03cfc83541780b50520264069f20d505a82c8132034fd07a81e40ebe00c804001c40d8058028012408c029008c001f20e806a82d4132078a403200d006102c0124088029008fe83e41e80f1076037017807cff07e83c41d00af0387402e01600a904400a004bfa0dd0308177d00f807503901a80cc06402a0108068022b805001e00c004001c40dc05002080f8060020fd07c83d81e80f105c02a40f1aa0c905c02d414009904b0223fc1f20f40740360170078fd06a82d415209901a7e83c41c20c10548280132040e106a82e016a0a004c8220031fa0e106082e01520a00207f83f41f60e106e035417809e04c824811808abc03e00fa07903401840b003801adf01f807d03c818409a035f807802a010007903a01c40d005802800e00600290047e83e41c20d505a82640f8034b803c00f207103601840a0030014fe83841820b805802800818e0b6057029c144026cc04801b00b805002681100600200088023e41e20e106102a41440a004902441140700087e83d01e20e106a833417807cec070836419a0c404601840994806401a00c205502681240110007c830416a0b005001028209801c008003201600a0023541920b504c8230110085,0x198b192718a9184617e3178d172a16b9165515bd156714f614a0143d13b0132612c3126011c81164110110b81062100c0fa80f450eef0e8c0e360dd30d7d0d340d050c7b0c240bb30b500b070ab10a8209f8096008fd089a084407fb0798073506df064805d7058004cf046c03fb03a5035c02d2023b01d80175011100ba00560000) else (if page < 35 then (0x88024006002f0100044018008003f883b01d00cf05781c00a3e008604201c3f019807d03c81540a004d0248104019ee0f305c02d4128034de068032818c0b6047013806dfc0fa07b032015c092047021008803c01c00570837c1ae0ba04e024811590090034016009a0490180080022008002de01f008003f81e40e806802b8126f00f806b035010007d03c81d00d004901c78030010007d03c81c40d005002080e0060020d805c028013209300c554045021804e00f0054401c20a104c81340920300088022fc0fe07b82000fe07a03c81b807df60bb05c02dc16a0a604b00dabf15541257502d00e803c01c0055140b403a00f00700151702d00e803c01c0057203501980c805a02100e804401e00e002abe042011002800c004fe07d03d81980c8042011007803800a8b02580ac03600f005c00d1604b015803c01800b801a2809402a00d003801500245012805401a0070030015d506682d4132088042f603701a00cd04482140994c06601bc0d8050027813408800f0067403841b00cd064830816a0a204c825c12408a0244a015006802480e0060029002fa03841b00d505d02d816609e04e02501140540196382e982d806d0007e83e41aa0cd05e01f2980e806c033c1920c404401b00b8055028013409000c8003e41e80e80648304132078b083c018008003881a00a004101c00c00410007e83d01d80bf05e027813809204501f2500b504c81a006a0300148064011f20d706102d41440a004c824812208a00c7c835416a0a004c8220031f20d505e02d414809903c80675c1aa0b805b82801320940447f83c419e0cd06082c00e1c00c004001f40c205802801340820380180083b01be0dc06d833418808c026678334160091046022002000fd506682d4152088042ff83041780b80580280081fa0fa07a037019a0bc03e7f83f41e80ec060827813809204501f2980cc03e815409a049008c001fe0fd07603981b80c205e02d414407cc804801a00b0055026812406002000880232012006802c01540a004d02480c002200e0044001f20e106082d416002100c8046000fd07c83b01c20dd05f82f016a09e04902280f90007883b01d00e106782c015f40088030012008002801040700300100064022008f407983701b00d706a83100a9aa0bc05c02d410a07501a7c03c010007d03c81c40d005502480e0060011,0x1adc1a6b1a1519e61969192018bd182717d1174716d6164b15b4156b151f14ae143d13da13b5136b132112d7124e12041188113110da1083102c0fe30f8d0f0f0e6b0e070d630d310cda0c280bc40b390aae0a3d09b3095d08fa0897084107aa074706e4069b064505ef0572051b04900406036f02fe025901f5015000ed00970000) else (0x4401e20e104c822010a050018008002200c0047c03000fa07903a01a009204101800800330007e83c41c20d806682800c15c08604200ba9c0ce03f81b80ae04f024804401d4e06701fc0dc057028013c09200eaa80e605b02b81520a7045021806d980c805b01f40d005802a812406c0110046603200fa06802c015409a0490088022000fd07883841bc0cd050018307830816c05a02100e806d0007603841b60d0066826411806002670835c16e0b50500264110018ce043021005e011007cb81e20ef05701fc08203001780a804d0007083781b80d004c8182900c803b81a00be05802b8140092008ce043021009dc20db067833416204cf705b81e40ef9009003c81a00aa05002480c0040011002fe82e016a09904281e40ea055f006002b810007f03881a0082030017808001d780b805a82c814807903a8157841b40ba050826412408ab803c00fa0710340140082030f0070837c19e0b603c81a00a004101b00bee00f003e81e40e206802800c3841920a904c824411c08c04478038414209904081e40839c0ae04f024011e08a008f803380a204d008f803a01c00d806603241880900440140091100480140060020008803000ffa0e004c81f40f206102c014009a0300100064022008f007603801b80cd064024011208502801333010c0840265201fa0f406c035419009403401840ba0580280134092008f807002000fe07903401840b005702680d4041f00c004001f40f206803081600820350180083d41d80d906a834019a08c02677033418c0b604701fc0c205f01b7e03c010007d03a01c40d005c02800f00612e05701fc06002f015009801dc80d4066032018a0c20268127e01c00d406402e013209404401840b0021008fe83d41e40ea073030816a0a2db4639061010bc01900610288047e01e008003e81e40ec07103401600aa0500187c035016c06102c80db660b705ae401a00b0055026812406002000880380116c08604200dab812e090047822810c02f008f603701a00c405b0230098036f806002000fe07903a01600ae04101e00e006002fa082100880350120064018008002c4019e08f04380c00400110060023e81dc0eb06e034019e0cd0267083601700b704f82641280888b00c804401311043015c08c02600c8038010007f004802000e20680268080022008,0x1a7b19e3195918f518c6185517e4177116e7166a160615ad152f14cc1483140513ae1330130112b8128911ff119c110510a2104c0fe80f5e0efa0e970e410deb0daf0d250cc10c100b860b570a980a01096a09070897080d07a9074606af064c061a05de054704fe04db0451042203bf035c02b8024701d60173011000e100700000))))) else (if page < 42 then (if page < 39 then (if page < 37 then (0x2a80e4066032012c08403a01700ac04400ae006602000d806102e01600a004d0220080019f20d505c02d414009904b02235c19e0a604c8238110087ec06e033c19a08c026012408a005fd06a83341920b504c8153f41b00d5066832416a09902a780320100079038815409a0490088023fc1e20e1067833418c08e0277c030010007f03c81d00b004101e00dc061d00e106a83341920990440122820c8034016009a04900880168208402a811006a00c0040017fc1e20e106682bc0e10007083701b00d004c8104042011aa80c804802280d0055028013c0920300100044014008003f0836016a09f04c822010e018f9078038419a0b503e01c3601840b80538288140099049022810e018ff07e83c41c20cf05801c2920f803c81d80e806802c00e2000fd07883901c20cd06102f01600a203e01c35019808403a01700b005502681240280110040017f41e20ee0740384160070c0048020009a04902080f80700200088023c01800ae04001c40dc06c028010407c03801800bc04de20ee07603841b20cf06302c011c0700274d816c07f03c810406e02600b7e83c01c20d806482d41280850380153f41c20d806a831016a09402a7f83f41e00e106783241320700307e83c41d20e106682d41520a204281f3c01780b805a829013207d03c81d40e1e00e1063026412c07903b81c006fc20d505c02d414009904b0222fc0fe04001fc0f407902f00f806ffe0fd073038419a0c205a82880f97807c02000f206802b8154070037e106e03601a00cf05d02801380920450182000f107703b01c209103870033010007d030815409a0490100046000f107603a01c20cf057c001e40f107603a01c80d006102bc1458e418407f03e81ec085e80e106c035419a0b50428153d01760b805b82d4148094aa80c805a826412a08a03401600a0049022009001800a00478032010007103701a00c2055024804400be00e004081f40831005a82640a004901a80c00400190088033fc1f20f0070833c19a0990380182c00e003f81f40c205702801240414c06601c40b80550268124023c20cd05a8274133900860420123f41aa0b805a8214069f80f807483501780b805a826410a07401a4001f00f107603401900c505802a00f2070024f8833c19a0a0048822010f41042013409203500c80175010807902e01600aa04401a80300100058003f41e20e406e03401840bc05802880f8070c005702000fe04f02080f006002f013008001d1007082841320500180044018008,0x1c761bec1b551af21a9c1a2c19d6197318f61893180917a6174216de169516241563150014aa142013ca136612ce122a11d4114a1099100f0fab0f2e0ecb0e5b0dde0d610cf10c8e0c1d0bad0b3c0ab20a5b09de0987090908bd085a0804074306b9067d05f20582051104ad0471044203f9036f02d70281022a01a0010800710000) else (if page < 38 then (0x3c41d00cf06682c015e070e806c032418c08802a811400bf00e003f81f40f2068030815c0aa0208003841900c105c02d40d006102c0154092030010004400b7004001fc0fa071034014006002f8003fc1c20d0066830417e09c04c821c0c14906a01d00b805802a8110029e20cd060828012208e04478835419a0c105b02d40f8036c804801a00b004d02480c0040011002f0828012208e0440144021fe0f005f02c015e0aa03800b802200f003df01c20dd06a82000fa07403600f3c012008003881a009a04100c8044011f00b604001fc0f207402c00f8070037013005af00f804001e40d005501a8067d01e60dc06c035416609402a7a03601aa0d206682500a948088032012006802c0140092020008801f601aa0c105a826412208801a8047f41b80d506482d413208502a7f830416a0b004c8184042011fd06682f016a0a004e8266d814409c0490228108036002554045021810800aaa811004802280a004902380c00400110054001fe0fd07d83041700a004e0248114040aa80e0066024011407d03c81b00c20580280134060020008802a920f004802000e20680280080022008aa80f0064022810007103401600a004d024811002200aff07e83ec1820bf04e0248115e00c804001c40d00580268124022005f004802000e206c028013c05e0110060023e41b80d5066832416a09902a554078033012008a04001fc0e205c026812405e0110057083341840c105102801320920488228021d60cd05e02c015e0a40464001fa0f407602f00c205d026d5407a02f01700b504c822806800a00270030015c08003f81b80c2058028013c082030017808001dfa0ec068033c19a0ba04f027012408c0450133c419e0c2051028012409104502200210007e83e81d80dc06a82f016bfa0cd05a82c01540a40466b030816c0a204f027012e092045021806de20cf05782441180880087c030010007903a01a00b004101e00e005e020f0061028813809204501c00b403a0110078039e20cd058024411c0880087e83541700b505902901294806402200d0058028012408804201400880300100050013f41f40f406682d41660b004f024410a07cb605a82a413207c02a00d806940060020008203c01c00dc05f0007e83e81cc0dc06102d414407ca603300b8050027813408e044007c001e20e106c035c19e0a00305201900c5034014009a0490230022980cc03e81840a004d0220033fc1e20e106e034019e09903053019807d02a814009a0490067f83f41e80f107303901840bc05101f34019e0af0500244118088aa80b504c8244114088026812408a00a,0x1dae1d581cf51c781bb91b481abd1a591a0319a0192318cd184317d2175516be165a15f715a1151614a6144313e0138a132712e8125b11d0110210840fd00f6d0ef00e660e030d4f0cc50c6f0c0b0b8b0acd0a3609b9095508ff0875081f078806f1069b0645058604fc0499043503c4035302ef027e021a01b7015300d600800000) else (0x1550220090045014006002f0100064023f00b403e81e40d006102c00e006a02400a7c032016808003c81d00d0058028012407803801a8090010005c605782a412c091044021ffc1fa0dd06a830417e0920456b02d80fe07903bea833418209d04cd7e088024010e05002480c00414806401a00b005002681240100059904b821810807f03c81deaa022810803500c8054015880a404e8264110085a682100aa04401a8090018008002dc41080440120050022008002c001fa0e106c03341820bf050027012408a03e01829a0c804801a00aa05002480c002200c004001fe01e008003e81e40e206802c01400700350185301ba0cc03601540a004d002e401a00b005002481100480140088017e01e00e006082f01700b005002040e0061a603300d806102a814009a005a603300d805c02a814009a0059a02d00f207402080f006a02400a7f02fc1740b6057027bfc1fa0ec07303901b80c206082f014407cd706482e0140099044021c031fa0fa07c83d01d80c105e01f3e016808003c81a00b005501a80c4033fe0fd066830417e09c04902280f9cc0b605702a414e0a204e024811408601b6401a00b00550280124048014008802000b7e0b80538280132094044021003155012008a042014008803501800800320110050017e01e00b404001e40e807103401600a003801a80c0029c009004001840aa050026812406002000880224010805502801240600240100050022005e806082a41320850147f83f419a0c105d027813809204501f3f41f20ec07303701840c1051027813809204501f3601700a004c82200aa03500ad540a4044019009004501a00b005002480c00400110050022aa035011408403a01700b005502480900280110055a0218108034f807002000fe07d03c81a00c205702a8143f01f00f007003041780b80580280100040b504c80a2000e106e03601ae0d5062028012e0940300153c41c20a0048822010a010fb05702ac1150007883841aa0cd05002640c19009002c014009e0490220080022008003f883301840a205002481140880308144092010be05e02c00fc07c038010007f03e81e40e806803081700b00550285e41f80c804001fc0fa07403401700b0055028012404401e00e00280115501980c804802280d006102e01600aa04d024808002200acc06402400d006102e01600aa04d02480800220088003041780b805801fc07e02f8003f41e20ec07483701840bc05a82a414409e04e024811407cfd07d83c81e20e906102a414409e04e02481157c07e02000fa07402e00c78019808003e81840bc058027813408800cd706a82e014009904a022010f0007883a01a00b003e81b7fc1e20ec074030415e070,0x1ebd1e3d1db31ce81c921c2f1bf31bb71b511ae01a8a1a3119e819771913186e17d6173f16db165e15d41570150c149b145213c81365130212851215118b110110910fea0f390ea20e180dcf0d520cae0c4b0b8a0ae30ab40a2a09a0097e08e60890086107fd077306dc0603051d045c03b80354028801f1019a011000ad00560000))) else (if page < 40 then (0x1e00cc04802100e2068028013c09a04401800900280110040016000ff07e83e41c20d504f027012408a03e5b02d0082039014fc83601aa0c906302a4110048022dc410804d0248090028008002dc01e008003881a009a0490186f834411e0860278047c41c20d806483181520880247c030415209904001e405110048014009e02f00880300119006802c014009a04901a8050010005f806402000f206802a813409203801a8044011f80c804001f40e806802c015409a04901e0044011f00c804001e40d0055028013409203801a80230415209904402000519009003401600aa04d02480c002200e00452019006802c013c092011004001f5016809c04a8210029820a904c818405110048018409204100880300115f81e20e106102881320920460228021f00c804001fc0f207403401840ae049008801e000fd07603841aa0bc03c81d406bc00c10548264051c00cc04001f40c20580280134088020008d202200c803681a00b005002480c0040011003d7024010007103601a00a004f01f00bc022008fc07002000fa07a03a01840bc05c02c0142000fd07603a81cc0e406e03601aa0c205e02881280548003f41f40ec07503981b80d506102f01456106402400d00580280124040011003cd41080490220090028011002c001e20ec07402c00c2051008d540880240114050017808002200a0047e83c41cc0e406a83081820a204f027012408a03e4001820bf05e02e013c04001ffc02d010007903401600aa04101a809000b4806401a00b0050024811800b6808003c81d008203e01e00d4060024010005220090037814006002f0138044018008d506803341940a50265f81fc0d605b02000fe07903701840ae03ee807203601a80c9063028813c09c044021c108048d405a028813c09c04a821c109c80d4066031414409e04e021c10804df006082a4132028bf03f81ac0b604001fc0f206e02f00fbf01e008103c8187f41ee0f306e035414a07cb881b007603501800bc04800cb881f40d803501800a804800ce806c033c1920c404401231a83681840ba03f81f40f6066032010be01c008003f81e40e806102c015c09a0380107f83f41d80e607203541840c105e02880f90007803841aa0d106703301900a004c82400e1e00c804001f40e206802c01400920440180023841aa0cf066831014a04c8003f41d80dc05e01e40ea035b4c09c00e5d0051027804401ec680b601b5f81fc08003f81f40ec06e033019008403e011007803800a8003fc1c20d806a830417e0a004e0248114060,0x1ced1c221b971b5b1aeb1a871a2319da1977192118bd184017a91705166e1625159b152a14e114a5144113c1132a12b9127d11f3115b10c4103a0f880efd0e7f0e1b0db70d370c930c2f0ba50b410aaa0a2c09e3095808b4085107d40798071a06de0688062405c0056a04ea045303c90331029a024401e001bb017c015700980000) else (if page < 41 then (0x38415209902480a7f01f00c805a01f40f207102a81400920350148022e007f03e81c40a004f02480a7e010807f03c8154092035014804400b7807c01fc0f20740340160071c20df067830417e09c04b821402dfe0fd07603841820bf05c02c014009c04902280f9fa0e104e826410bb00b805002641100850108056aa052019008503401540a004f02480a4015fe0f107603841a00cf05801c2401080100027c03000fa07903401600aa04101c00c00410007f83f41e20e106683081600a2050024811407c03801822208402a8134048014006002000b0007b83c81e20e806803081600a20384401e20e106880c00400110060023c01b00d40680330110087038014409a048008f0833416c0a003f01f00c004e01b5f01f80cc05b01e40aa04101b7f037c1b40d6067027a680b403c81540820350148052f80ff07c83a01c20d8068033c1700b504001f40f006c02a80f28208402200a40280110040016680d805c02d014009904401d00aa03c01c00d4049fa0ec068033c19a0bd04f027012408c0450133f41e20e106683081780b005101f00e148034015c0aa0500278134092008b882100aa0490148050022005b882100aa0490148050018008002dc41080440148050018008002d5407c032011408003c81d80d005702a814009203800880280119e0cd0578280122088f004c825c0e0017aa814104502100aa04901a8044014008aa80b404502100e805502480f00700350120044015fa0fa05f02ec1640afbc03e00fe07d03c81d00d003801bda02100fa07902200d4052014006002000be20e104c82441100850085e01f007f03c81d80d006102480e3601aa0b8050026410e02100ad0018007f02080d4052020ff07883a01c20cf0387e83c41c20c905481c30016c08003f81e408203c01c00dc06002600b7883bc1c80c205782880e70007e83d01d80e607203701840a204f024811407c8003f41d80df06e027812408a03c81d406bde0ce04801780a004f026811805e0110060022200e106a832418c08803c81a40600290100044018008f907a03c41c20d805482640f10007f83f41b809e04e024811407903a80d7fc1e20ec07083241520708003f41f40dc03c81d406b6808701a0012900c803c81a00a004902200a4033fc0c004001fc0f407902f010407c03c01c00dc06120068028013c07003701800bc0520110040017601520a7050026410e02900c5301c80d4066032010806c02e013808800d980870088037701b60d806a832c18809402a4802100a004401800900280110070030010005,0x1d0e1cd21c2e1bca1b4d1ae91a7919d51999193618a918461817178d16ce165d15df156e14d71467140313ba1356128a1226118110ea106d0ffc0f980f270ec30df50dac0d700cf00c490c000b8f0b050aaf0a3e09db0984093b08f2085b0805076006d5063e058c0529049e044803f103c2035102ad021601b3012900fa00970000) else (0xb5054826406a019cc04e024011a084f205d02d8166032ea05982b81575fc16c09c01b57f07803080e1420910308087c01d2069014d08244082021aa800a0030013bc17e0ab0457f03dc0f2077f905c8104073f60b605980cbc41de06fd904c81840b3fc0fd07a03c01c00cd05e027813809204501fc0f807603881a00c205802780c29011006402400d004f02581240880300088030011c00cc06002000e206102e016009a04402080e0041ae0d506102e01440a004c824811408800c77033c1840be05a82c015e0a5049022805db00d706102e016a0a2050026412208a00c6c035c1840b805a82881400990450220031e00e003e81c40c205502480a40414006001e40c204101f00c00331804c018409203800c80580237007801e40e206c02801240837807c02000f207402480a40330007e83dc1e60b805a81f00696007002000c205502681240416007002000c205e02a8134093c20d706a833c19a0a00307203301900c50420134093e20ec074033c15e0910387883841400910470230111e20e106082f81780b80507203501980c5042015409b2805401a005202600880161c08e027007802000f00349814c06601b00b804e006a303180cc056027011c00d4406201900a804c02280121c08e02700b803c00f0037c83841b80d006082640c1c20d505a828013a08cd005482741320910087c83c41ca0d50620293f41e20e806803040e1a60c705b027812e016d7064829813208e043f4036019e0c30260123a81b40cc0658308095cc0b6054029c10c026e4066032018a0840224c816407201d00d00679c0ae04f023c10c00ece057027812008f0076b02d813c097043005b5013809804a82100290107f03f01f00e00604041fc0f80780380181c20c0054826405398090036017009e04d02200c0022008003c802180ae05002780c004c0160088030010007,0x154c151014d4149814691437140513d613a713781346131712e812b9128a12681239113a10950ff10f670edd0e530dc90d590cf50c910c2d0bc90b650b010a9d0a4709f1099b094508ef0899084207eb0794073d06e6068f063905f005a7055e051504cc0483043a03f103a8035f031502cc0283023a01f101a7015d012100970000)))) else (if page < 45 then (if page < 43 then (0x128057829c10e03801800a4048008f907403841920c6048822009155023208a04201340880350120064014008aa814d045021008803500c8030014008b082100aa0440120064018008002ea8324152099048822010b7904c016007002000c80500115502f20a804c01a00b005502480e005202000c80280115501f00a804502000f207402480bc0520190050023e015008003c81d80d005802480e0060029002d54094822810805502200a40320110050022a013006802c015406a0300148080032008f405e02d41640a404c80d2000f1076033c1920a90387c02a010007d03c81a00b003501800a401155004e00f0050013541920b805a82641100610108047c419a0af0500244110087e106782bc1400910460223fc1fa0f4076028413a07ca703c41de0ce02f014009e0460077e83541a00cd06202300993008402c01100700350100064022008002cc01600a003801800800320160088038010005ab03580f207302c015c0aa04600b7c03c01c008003c81d00e206c03401840b805802b814c0a00309782400a004901800bc02200c003c001f20f107403601a00c205c02c01440780386c03401920c4044013c090047003ea02100a8004cc05a705d028813c05b0117e83e41d00e105a82640f1f80cc03e81e40c204d02200d4023b00d405c0288140099044021c10801800ad54094038413208a03400e006e03001480440154006001f40f204100c8047c41de0cf06102d81520a70510278138092045001f8019808003601840b80580280134092020002c441900a803401600a004901800a4048008003e802c012208c0440184042019aa80a8042815c09e04601c00dc05202400880280110007e83c41d20dc06803081780b005101f00e129042015409a02400c8030010005e906481a40535f822009002800c004000c003fe83c41820b805482800e2029a483f017a08003e81d00d805cddc0c2051016808403a011007803928034011c070030014809000ffa0d0066831011806102e8156c00e004001f40c205b02c015c0a16007001f40c205802b814003e011920430210017f20d505c02a41400990430214031aa0a904c8244110085022d7e06783341600a00440042000ff07d03d813e08f03f4001fa0f4073039019a0c2051027812408a03e78032010007103401840aa04d02480c0011c20a904c80a7c01b00c1050026411008703c81c0072029f206d03501a6052f206d03581a6052e405a02a014a084,0x1bf51b841b211a941a1419a3194d18e91835178e16f7166a15e0158a153314a9146a13fa13a4134e12f81287123111a71110109f0fd40f630ecb0e5b0e2c0dd30d7d0d0d0c830be90b920aee0a5709bf095c08b5081d07ac077d071706b4065005dd0579051604a5043404050395033f02e6028f01f7016d013e00b40078003c0000) else (if page < 44 then (0x5540a482a0114068028012408202900c8044014008aa80c804c01a00aa04d02480e006002000c8044014008fd070830417c0b80580282bf03c41d00d806483081440a004902281100480085801c007f03e81840b80500278082aa0134092045005001a5011005402400d006102801240820300148044010007f706c035019c0c706102e016809e04e02641140880420062bf03e41e20e807082801100700086c02e01440a004c822010e01800afe83e81d60e106e82f81780b204f02481157008803c012008003881a00a00200088022800c003f81e408203e01c0082aa050415009003400e005202000880280110007e83d01cc0e407083341840c1051028412408aaa80f0054024010007d03881a00a00380148044014008b803c00f207103701340231007883341920c2051028012408a02800c004001100600235016809c04c02540aa019aa817105402400d005001c00a402200a0045540b882a013006802c00e00600290100064014008aa811105402600d005801c00c005202000c80280117007801fc0f2071034014005f0006f83681820b8058028012408a0205540b882a013006802c0124070030014808003200a0045540940460150098034016009203801800a40400190050022aa04a015006802480e006002900b80280115502e20a804801a00a004901800a40400110050022c00e003e81e40c204d0248083d81ae0d506302580fe06102fe802a412208e046021c0215502900c8045015c0a0049023011003200aeb06e034019e0cd0460132fc0fe04001fc0f4079030815c07d7c07e02000fa07a03081340793203401457e078833c19a0b0044021c0215f8aa80c00480228100061026812408203e01c002aaa044012008a030812405e020008802bc41d00d006683241840a90520288132092045022010a0480145540600228100061026812408203e01c00bc02200a003d7e0600240100061026810407c038018001f0014209904882000c205e02c014008203e01c57e088024009e0490178044010005d006002c014008c04401f40f205002080c00320110060023c41dc0e80708334160070f106682441100610208087fc1fa0e106e82fc15e0920457f83f41f20e606e03081780a203e70828413207f03c813409204101b804401155019009004501a00b004f0268124060011007002ba41b80d406803341940c806102340aa04c024fa01f00ea07203201680a803a01a007803800aa0030010004101d80e006e030aa817106c03201700a2050026411408804381a009a049012004401400588014009a030010004401c0088802a4132061028013406002900c80440117807c01f40f206803081540717807c02000fe0790340154070037e805802a414808703c80e40334806401c40d005802a8134092007bc03e00fa07903881a00aa04901c57e078833c15e08804280432012005702a814009e04d02480bc022008,0x210720601fac1f561eaf1e3e1df21d401c821c0f1b9f1b151a8a1a26199918f4184017e9172a16d4164715a014f914951417136312a21215116e110a10a710510fc40f6e0efd0e990e770e110d6a0cea0c1f0b6b0ade0a4709d4091608c0086a08070797070d066605cf053804d403ec038802fd0299022801c5015400e3008a0000) else (0xaa8148088032012006802c014009a0490180044014008d805c02801320960428063a01b00d006483081600a2050024812208a0240042d013809804a8210032005aa811804c015c0aa0380100064014008b603f81f40ec04101c00dc06002600c80580231804c015c08203800c8050022008b803c00fa071034013c082030aa80c4052025011808a0440028009c00c005702000fe06e030816009e04902080c005e020007554067824411e08a005001a920f004001c40d005001c00a404c008d0060826412208e0460223341920c1050024411c088f107703a019a09103878833414009104702230014209904882000fe06102c015c0a004101f00e2aa04a015006802480e00600290078028011b40ba05082641240910454a01500a7051021c0d003001480900117007801c40d806802780c005e011f907083601a00c105c02c014009204501800815502500a804501e40d003701800a4014008a482a00d004901c00c0052005afc0f1061028814009904902281100610288126e00f003f81c40d0061027c401a00b0050024411808802800c004000c00455409402a011407903400bc0520190057403841b00cd06483081600a2050024812208a0440122aa04a015008a04201a009203801800a4015f20d506082641220880428062000ff07b03b81ae0cf05f01faa013006802c00e0052026010006402c008a804c01a00b004902280e00600290100064010005d203901680a805301d007803800abf03f810007f03e81d80dc066032017808402200f00700155502900c803401840b005702a814009200a00457e2aa02a012008a03401400920300148098040011005001abf15501c00c8048022810007d03401840aa05002480c004000aaa80a80480228100071034014009e03801780a402200a0047f83581a00b6057828013c097048822005c016aa8057024811c014004afc5540a482a012008a03401840a004902080c005202000880280115f81e20cd06102881400990490228021fa0f9078835415209903c5f02000f907403601aa0b804001f40f006c02e00f2c00e003e81840b00500268104041fe0fd07883a01a00cf05857e2aa038019009004502000d006102e01600a00490180080015d80dc06783341880850267603701aa0d006682140995502e20a804801a00a0030014808002200a00455408802400a0030013808002200a0045001fa0bd04001040700300105e01fa0f506a82000f206802c00e2000fd07883901b80d006102f01600a203e01e40d204988815409202400c8030010005fd07883841b80d006102f01600a203e01c2000f1070833c15e0a004882200e155029011006401a00b005002681240600200088030015f80f806e81f40f206c034015409204101c5540b8832015006802c014009203801800a4014008aa8148094032015006802c014009203801800a4014008ea06d03381960c20608244082011,0x210c205820021f5e1f081e881df11d801d1c1ca91beb1b921b141abe1a681a1f19d6193218a5184f17d1176016c9163c15d8153e14e7144f13cf131e1291122e11ca1140109c102c0f6d0ed30e120d440c830bec0ba00ac50a4509ef094a08d9088307b5075f0709066f05ef058b051a04680404037a0309025501cb012400700000))) else (if page < 47 then (if page < 46 then (0x6603000fa061027813408804101c00c004000ce806b83541a00c9061028812408a0440122000e106082f01700b001c8086f20a804801400700290100044010007f107603a01c20d006081c2640f204101ccc809400b55011e08a008803c015fa0d006783341880ba04f027012408a0267e83e01c00cd06082641220880428160068018fd07c830413209103c8046aa035419a0c1054828013208f045022003000ae006f833c0c205fb803f41da08003881a00a0030fd07a03601aa0cd04a02140a95502900c803401600a004900b8054014008aa811105c82a013006802c00c005202000c8028011554150028e806802e01600a905002441100870144641f00e006002000fe07903401840b005002080e00416007002000fa07903081780aa0208802b815009003f81a006002f0148080022008003ca415c07f01800bc05402600755405c02c01520a404501e40d2049014002800d5501f00c804502000f207403401600a004f026812407000a0047403901b00d406803301920c602a813409155019009004501a00b004f026812406002f008802a000f907883601a00c205c02c014407003481240534003f81f408203e01c00c0041f20f1074038419e0af0384001f20f407803a41c80d806402e0150078034554078032010007d03881600ae055028012405200a0045540a403200d005802b814009200a0040013841b40cf06683041700b7058027813809204501300815f8aa8110048014009e04902380bc014008fd07083741820bf05b8248115f00f005402000f207603881a00b005001c00c0052008c105f81fc07ffc0f004001fc0ec071037017809a03e008c001c20dc06c027c12e060aa80cd06483081520a204902280aa01900a80280091006002a012008002801040700300148080022008003f0832416809101a50018007d03881040700208c02600f205501c0080032008002c001f00e106e03501a00c805002600c00588003041780b805800840320118003841820bc05c02c013c04001fc001fe0fd07d03b01c20dc06c034013809204501f00c1fe0fd076037018209e04e024811407caa80cc04502100d805c02a814009a02400c8028010005aa811806a8324152098048822811005801c00800320160055801fe0fd07a03b019a0bc04001f00c205802a81400415502c20a804c01a00b004901c00c005202000c802801155011408602b806402e00aaa814806401a00b0055028013c09200a0047d81fc0f6066032010804401e00e002ac00e003f81840b005002781040410007f83d81e20de06082bc0fd6007001fc0fa06102b8140040019b0038010007f03081700ae02000cc001e20e806682440e15f8180090040018409a04101e00e001180090040018409a04101e00e0022008,0x1f671ed01e461de21d641d0e1cdf1cbd1c711be71b501afa1a601a2419c0195d18d018291804178716d5166415bf155b14c113f3136912c2121d11b9116310cb10170f8a0ed90e4c0de90d380d090c7f0c280b810acf0a930a3c09cb094008dc086b07b9073c068805c7051504610408037b02fe028d022901b8014700fd007d0000) else (0x7f03ec1e40f0075036817407001df8026412a07000a8017e41920b7050026410e0188003c01820bc05c01c00800360177c82a00f207502200c0052014006002000b0007e83b01b80d006682f01760b004602140f804ce106483081700a2050026412c0920450062bf024010e08402681240600240100050022008002fe83941700b504a00d3e41aa0b8050026410e02100afe83e41e20e807003301900b004801c00a1700a7050026410e05500a80171b83000b404001d6002e415009901cd54064022810806802c01540a0049012005002200afd06a834019a08c02601173019006c03401840aa04d02480440115f819e0cd05482441100870087a83b01aa0d0066825411804ccc04801f40c205002681100600200088022700c20510268062f00f803f81f40f2074034015c0933207901c80de5204d02480d4032008002d540a403e41e20e9045016009e04d02480280114806401c40c20580248110052008f1066831c1220870084001e20ec0740384122070d406601f40f205802a814009a04900a00323007902c00a004001900b005001100078838419a0a903c81a40936102681240480140040016000f907983a01c20dc06c03541840a204a01e00a95502900c803401840aa04f024802801128070830013206801c00c00520240044001fe0fd07b03b81c20de057827012408a03f6c028013209604400d402a0059a02d00fa07901c00d4048014d506202d4122088042df01f808003e81d00b802ba482400d005001c00c0052020008802000fee0ba05c02d816a0b304a00d0065c00c804001a00c2057028013c0920200047482d81500a7043009a000f906082f816a0b00504001820be05402800f2039014d540a7052019c0c803c81b80d006102c015c0a004f024802a000fd07783b01cc0dc06102d414407cf1070037419a0c005802601220880100042e209502200d4018008002d3019807102e0134088011aa80d00580244114088017803c0140079702b80fe06e02080bc04c00ef9078832415209802080e406a018aa80c00480228100061026810406a029008802bbc1740ae055f4039c1700b0054828812408a04400a35019807403601700b00550280134018009002fe83e41e80cd06082740f94906002000e206e03401400820380180082000f907983a01780b805a82900f00348003c41dc0e8067833416155018009004502000a004f02080f80780200088028011550282090045014009e0300100044014008,0x1c1f1baf1b661b101a9f1a15197018e6183f17f61793170916a61667162b1584152e14b1144b13e8135e132212b11282122b1191112010d710800ff60f850f210eca0e250da50d270c8f0c2c0bc80b7f0b280a9d0a2d09a3095a0903089f07de076006d6067f062805a8054404d4043a040b038e02f702a1021601980141008d0000)) else (if page < 48 then (0x3a01b00cc064824011006c02e01540a004f026812006002600b0044010007f805402000f207403401600700300148090011e00b505001c0080029013801fc019c0b504c82140e0051008d5408802b815009002800f807002f014804401c00a0045402400fe04f02680f807003701780a4022008ff07e83841b00c105f82d413209204602280c11007e83e41e00b504c82140e0061010006402200c8803c019c07002680a4040011006001ffc1f20f0070836019e0c904c81c00c11008003fc1fa0f007083601920c005002641020790380180052020008803000f4807803200e006802c015409a0110047c03c01c00990380104052019f005a826410a0700308144023bb81840a203f81f40f60420110078039f00f004c82000e00410148066aa03e015008a04001e40e806802c00e005e02900c802bec1e80bc05d82d414809901a4401e00d0050024411808803801400600200088030010007a4830015008003401040700290100022500f005c82a013207002080f4070029004001f8019008003c81a00c20570278124040005a40320148094046022010a06802c015409204600478036413207002080a4033f00f006002a010007403801a00b004101c00c0040008a8034015409203801800a40320110040016aa04a411408402a81240520190088028010005f006a83041320700208066aa044012008a030813c0600200088028011f20f006a833c19a0c104c81c00c1c20d506082d41320960447f03c00f2077038015eaa035c132097045002800d5f822009003081340600200047803a01ae0cd05a82640e0048afc1100480140060029010003000bc00cc04001b00c205b02c014009a0440100032820f0074032413208704001c00c204100c8022800f0074032418009904001c00c204100cc441320610208066c00fd078038419209904302000e006102c014009a03f01d00d00520270100072220f104c8184082019a003fc1fa0ec06e02000f807903a81040700300106ee0b005001c00c2060028810006102c013408404101c0088032011b003800fa079030816009a020008f002400fa079030816009a03001000440115501140840148094015bb81840a202d010808203d011007a500f1074832407003001480900111106402640c204100cd5409402a00d004902380e00600290050022c00ff07e83c41d00c205e02d41600a204001f00e006102c0140041780b005201f00f107003201840b605782a413209104402000f807003081600a8050024810406c0350100022c00fd07883a01c00b605782440e006102c01400820360105e01fa0f807882d815e08003a01c00be05801f80e006c028b4e0c205b028813c05a02100e806c02200f4001fe0f107583a0160070aa803500c8054014006a003000e206102080f0070020f90788308152099049022810c028aaa0f003855404c8240114055028012406a0300100044014006f0054026412007d03801840a004902080e0052019afc5540a082a012008a02801240700300148080014008,0x2262217020d9207620131f5f1ec81e311d8c1d0e1c911b911b131ab01a4d19cd196a18b6185317941716167e15f4154f14f9144813be132412ce124111d1117b113210d9107310100f9d0f060e6e0de30da60ca60c5c0bb70adc0a6b09e10995092208b1086707da070105a604e70428039b034402f80294022401ff015800b40000) else (0x1bb8aa817807f03f41f00f407803541840c105e02e016a0a204c8250124090045021c10808003f81f00f2070030817c0ba05a02c01580a8050027013408403801800a404402000c8044014005fe07a03c01c00cc06082d413209103c81c00c20190088016020fc07c03c01c00c105a8264100070030816009a0400100046020f907803301820b504c81c00c20190088017c01980b504c82040e006100c804400b0006082d414a0a004c81022010007803041780b504c82440e00610268064023e00b504c81c00aa019008e783341840c10510264124091045021e500f006682d413208704081e40e006102000c00480190044a015003701800bc05202400c80236019a0c90620304132091044021c0910007c830416a0990488102500a801a80c005202600c8023c817e0b605980cbc01820b103c81c00d006102800a4032011,0x9fd079c06de0612057a04fd04a6040103ab032e026f01fe0181012a00c6008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3088 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8490+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8490 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8490 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8490 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8490 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8490 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8490 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8490 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8490 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8490 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8490 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8490 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8490 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8490 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8490 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8490 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8490 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8490 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8490 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8490 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8490 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8490 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8490 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8490 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8490 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8490 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8490 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8490 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8490 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8490 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8490 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8490 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8490 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8490 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8490 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8490 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8490 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8490 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8490 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8490 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8490 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 8490 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 8490 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 8490 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 8490 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val) < 8490 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val) < 8490 ∧ rawSeed (2880+i.val) = rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val) < 8490 ∧ rawSeed (2944+i.val) = rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 64, refAt (3008+i.val) < 8490 ∧ rawSeed (3008+i.val) = rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg48 : ∀ i : Fin 16, refAt (3072+i.val) < 8490 ∧ rawSeed (3072+i.val) = rootMask (refAt (3072+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 3088) : refAt (i) < 8490 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_24 : i < 1536
  · by_cases hp0_12 : i < 768
    · by_cases hp0_6 : i < 384
      · by_cases hp0_3 : i < 192
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hp1_2 : i < 128
            · have h := seedPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := seedPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hp3_4 : i < 256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hp4_5 : i < 320
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := seedPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hp6_9 : i < 576
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases hp10_11 : i < 704
            · have h := seedPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := seedPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases hp12_18 : i < 1152
      · by_cases hp12_15 : i < 960
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases hp18_21 : i < 1344
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases hp24_36 : i < 2304
    · by_cases hp24_30 : i < 1920
      · by_cases hp24_27 : i < 1728
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases hp30_33 : i < 2112
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases hp36_42 : i < 2688
      · by_cases hp36_39 : i < 2496
        · by_cases hp36_37 : i < 2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hp39_40 : i < 2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases hp42_45 : i < 2880
        · by_cases hp42_43 : i < 2752
          · have h := seedPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hp43_44 : i < 2816
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases hp45_47 : i < 3008
          · by_cases hp45_46 : i < 2944
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := seedPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases hp47_48 : i < 3072
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := seedPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8490, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3088) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8490, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3088
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9110be485e1c115e08b101358334c2fca0adf0a7680214264a090904618234c0236024d09d0848fc0eb60ba1040482ab41c5a13ce83adc4e841232090d01328323c115e1787045884c941d2e0a4f0484853d42f7a12c9006280df42a12047b01bc85fec1fa5070181a282c8c09b21811048885f242f0e08af0458809ac19a617e50a7680214264a0e9705278242429ea12110a7f8200c0eb6090d0bde80314300a009d005085de40ed2077303808245a0eb706ef020585b8c089611468380c093410ba14ff048884c94121214f50bde80ac4018a02a5083c809a425ae090a81a2c4c9412060701048c80d14122e03d90bf041c06120617b10992804442f0e08af0458809ac19a617e500428604412220e9705278242429ea08c3046983f54037e0701048683d442f7a05390386c2e841be507018992804441162090904618234c1f0a1147048582f541742178281a2c6044122206e90bd884c942fa217870457822c404d60cd300428102c2fe216e307ab409ae010a181104888102c264a0a4f04588242429ea178704618234c115e09d304fc83344068a070101358240c2fa217b10bdc82e84101208030bf38430c09c206e9040084b740e1a0919059583e4c163a14e5059c8596c0846127a8386c242429ea008504fc84c94149e18110488822c42f0e08af04e983344068a070101358240c2f6217b9040485f9c101606e9027081ffc2fa20111090f820341faa07870824853c421790701845882424118608d300fa8078c233e090f05ce8116e0c220ff48135c0d141162178704578274c19a209f90b798021430220911020584c941d2e0a4f04848230c11a6026b048582e740c220527093a8405c301209190487800a4056200c501a98116c122e011b012684e8404da05d1037a80d1c29e217bb0935816f61f7209128136c09b40c6a02a4822dc244424ea0919030884dcc164617c90992822c4118606e9095e809b40c6a06310afb8246c0eb60e19070d83c4c16e60aef046c844a430160e0d047a409ae09b21811048885f24068a08b10bc3822bc13a60cd104fc8021408161325074b8293c121214f504618234c049205bd048b818540dd212dd022d809ac2f72121d05d082c4c08ee10c3093d83b7c10020b6f02118600a04d70911048b818541162178704578274c19a216f304ec83c94124208d104848241c11a602b1006281c340ef2077d03ad81da41f4602a701528246c1232026d0135809f4050202870142839b41226090f0a9083e1c0b760f71050583ae40e0210c3047a8201601be14fa8386c185416461325085e83ebc29e20b490897843242189045b8c08824440b7a09170374809241646034504fc80214115e1787045884c941d2e0a4f04328215c100a12bd08618431400520863042882bec15de02b1015281df408b505bd859181364302209110be480d1413f200850205822bc2f0e08b1099283a5c149e09090a7a81c342f72080502de41c36264a02d7008d809241162178704578274c19a216f3006280d4c301a113f06ca8213c109a034682dec092405ae09090a7a802140b7a13b50c008046c1162178704578274c19a209f9074b8293c118608d30bdc800c4101207ff0c07811dc10161603048784d64056a068380e380a9a0b7b02d7008d827e4149e01a500d0844fc0ffe17b88282c0b5c281d045b848884dcc164604d90be48102c116208c305fb8148c088e0461058c84b74158a0b3902dc816f4166209130a7d81d140a0a09190b448246a068b09f9004284c94149e09090a7a8243403da0683038682c8c068a18130bdc40d162de6090d0c0b81a0c0e1a0345048b80934264a011b026c807b413f200850c0882444081608af0bc3822c41d2e090904618234c05620075006280d4c03720ddd037783ea4123214c90bd383d141216060d023d8279c173a045b0a1e801c21bbb16f304868605c0d06070d01a28245c049a1325008d86044122217c900f682764010a040b045785e1c11620e97052782424118608d306ca853c405ae090b05ce818441bba12d9042e84cfc02e211be86eec2c8c09b2040b045785e1c11621325074b8293c11860ba3026082bec15de0bf70291811dc08c2047b023682c642f4a0ac506ee824621b2b1325089783ecc01710345859181364302209110be480214081608af0bc3822c4264a0e9705278242429ea061503748601c2f7a02b1006280d14225e0c7d08618431402360101057783ebc11ea086782668148a068b1811048881ba40c2a01ed004284c9429e2071b01a28219c225217a7015282bec256a0918863ec4c940172112f063e41c360d0618170486807b413f216f30042860441222040b045785e1c11621325074b8293c1e4a092104688242429ea090704698240c022217d10bd885f842f72158f027081ba4101610bd04048200c0e3e0ba30a7882d2422ee080107e784124056a0fd500a485ea412320a43011983d9c12260d6107e3853920d0718170486807b41162178704578274c19a209f904ec8021430220911020584c941d2e0a4f0484853d40d060903008885f442f6217e10bdc8563c09c206e90405820241006078703a885dbc1236070d08dd80aec2f6a090b0a5f8365418c911bb846182424116208d305d084c9412060111048683c94124208d10bc38241c115e17b305ff8052412160131051e85e84250202490bdb41c36120608b10bc3822bc13a60cd104fc853c40e1a104905ff8432e1e8e01330097823d4219608d883c3c240c149e08b10bc3822bc1232078707ea842a429e210488341c243403da08b10bc3822bc13a60cd10b798021430220911099283a5c149e09090a7a86064122e011b08dd854240c1a080903b781a0c2f7a0919006285d640172015d00b8853c418f2090a88ddc6064122e024d09928046c164604d90c08824442f9218170486807b41162178704578274c19a209d900428102c1d2e0a4f07928248411a209090a7a8241c118608d30c0d81d5c0dde11bb048d860742f7a02b101a980a9c1f4602a506f080a04303d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17e5056f853b4010a1325074b8245c023613a1091f85be42991064f838082464068a0b23026c86044122217c90bc3822bc1162026b066985f9429da0085020584c941d2e0a4f0484853d4121a026503ad8245c0c2a06e9081d853fc1006085d0bac85ef40a7200c5073681754300a0b310bfd811b40c9d075b848681c04123203450591813643022) (ReplayFast.packedGroup 1 0x3bec2dbc056a150307e4809b20ee703b7048d41d6e1186090904588234c302209110bc3822bc04d60cd303278451c17420bd507c28242c0e02091901a282c8c09b2))))
def a0 : List (Nat × Nat) := [(309,0x7802d41320700308064022005), (310,0x2c00dd06a833410007d03081600a0020), (418,0x78030016a0990380184032011), (557,0x6a833c19a0c904c822010e048), (642,0xa403200f20500248110052019), (734,0x5801e00e006b02000f2070030813c040011), (807,0x78033016a0990380184032011), (833,0x2c00e004001840b0050027811c04000f), (896,0x7e83c016a0990380184032011), (902,0xc406102d41440990490244114085), (941,0x7c03c016a0990380184032011), (953,0x1fc0f004081f40e0061), (958,0x12907c83d01e00dd06d03601aa0d306683041700b303e81e00e006102c01480a0020), (1026,0x1e40ba05b02cc076037), (1075,0x10007b83041780b805b82cc160040), (1598,0x12807c83d01780b504c82500d00380180090032008), (2149,0x2800f6078030017009904382000fe07002080fc052020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111b076f8246c15a616b50038813ec09fa08f5046c80cb40883009b075b401c6122e011b0488822bc2f0e08b1074b8230c158a0be106f68244c06560237061380d34121603550754801c2067308b10c088244404d60915099280174043e0337048181364247603390a1e82c8c122e011b030685424081608af0bc383a5c149e0f250490823441212090704618234c17460bc90260845ec19a60aef057382884083a1305021182a84154e09f9088d83b7c122608f5048d82c642d6a032b075b82b14227a135105f08026c0ba205d7025983e1c166a085503468214c005203a5067384e8c07420037014785f8a067304d903068102c10060b1305de82e8c1dbe14a7040082c6409960ad3089e40cde122e03cf0bf04087e122e047b0481847142fc1005d8c088244404d60915030684c942a12040b045785e1c11620e9705278242429ea04e10374801740236085f040582ef4043e04410043810d408f6044b0481805442bca11c50a7880b5c0976090b04ed83fdc24d614ed048782434280a01db0bdc4087e09c21811048881ba40816005d042f82ef410161325008d809ac122a1509045785e1c11620e97052782424118608d3010f8240c01060a6701e783d6c0e0201510a7880b5c12160b9d0935842ac0976140505548506a043f17c9059181de4302a1128802ec6044122206e90270809ac122a060d02058017401060087048182c8c0ef20faf088683b8415de04c102648063601c2010185b480196099a1802802ec60441222026b048a81834264a1509045785e1c11620e9705278242429ea08c304698040416460b29058f8240c0222018d00a88017408820ba105ce8242c2f020f3900fd83d3c121a090f031a848ca00bb026b048a84c9402020b23048180444031a029103ac8246c0ef6022500a880554163e0afd0c08824440dd204e1030685424081608af0bc3822c41d2e0a4f046180ce4086a047908e7819d42bca0ded07778175c29e2091302df81c74066e04bb04ed82a2c29da16f304fc83e1c017a0f7d07f485144121e005d00328087c1b7210d4825dc4c94120601110c088244404d60915030685424115e1787045883a5c149e117b06688489c210216ad048680d1603d6090a819cc09ac122a1325008082c8c1206011100c680a440eb2077b00a882c7c16520afd057882ba4302209110374813840c1a15090205822bc2f0e08b1074b8293c1186127b01a28579429e2071d019c83984230e042305f082b1419a205d7059a85ab410b2068c819cc50f41236090300888293c116217870457823d4025203390b3a80284013600a3066882364083a0aa1062840d16302209110270849ec0dd2026b048a818340816132504018430c100203450a7881c741cc2172c81a2c0554264a01110135824542a1208af0bc3822c41d2e0fcf0758828dc143608d908248334c2ab617f88148c05543022091103748138404d60915030684c942a12040b045785e1c11620e97052782424118608d3085e853c42bca112f0a9d82e8408f208f5072f849ea031b1325008082c8c12060111058f82ca414861811048881ba404d60915030685424115e1787045883a5c149e090904618234c068a014d03bd804e4217a091b0a7883ddc1c1a0c25047a82f440d160687081882434191e02730062806ec13f601f100d8800a418020ba109408242a020304e101358245430220911045785e1c11621325074b8293c121214f5031582bbc15ce0a21056f845ec19a609f900c680a442f7200c500a88040408960441025d85f240ef20bf6825dc4c942a12090300888299c1f9e01490a7881dec201d044b8992848ec2f860f7704818246c02220a67009bc0ee4029101018374813840c1a13250a84822c42f0e08af021182a84154e08f50080840c4301614f1046c8403c215204b503bc8246c026e0b7d048140a4615be117b057082bbc15f21811048881ba409c2026b048a81834081608b104848230c11a60ba10401811e42186127b0a5384c14100204230550810741f3e0ea3089e8243412160ac3025d852fc0baa08070a81406360c560adf08bd82bbc15f204e101358245430220911045882424118608d302258430c031a0ba1023c816cc24f60aa101ff4063615be117b057781384302209110135824540c1a13250a84822bc2f0e08b1074b82424118608d300c6807c403d611c1048582e742fda0ff7048d853c40522090301dc8299c0e030111037fc579418b10291848a81834116208c30be4811ec2ca9018d8bc3822bc11620adf0669827e422f60ae1057c86044122206e90270809ac122a060d09928542408160e9705278242411a6090d031a84b740b4214a9077784af416de090307c38242c02220a6700f08243c243615bf048d82d040772054f00a480544044a15e50a2883df429e2018f00c6801740e3a06ff037e82d3412260e85014880872089717870457822c40c560adf0669827e422f60a2101358245430220911099283a5c149e010b0401829a400760859022583fa4121e0701079c824342f8a121b09c68240c12360f8701dc8338c18b1062b8c08824440dd204e1013582454081608af0bc3822c4264a0e9705278242429ea04c102648042c10060a690225818ac29da0cd104ec827e4007617b907f482164121e0701079c824342f8a0635090d8240c1dde091b01dc831641f0e14508380c27640c1a1509045882424118608d3048582e740a820ff702b3853c41f0e0fcc8315c200c302209110135824540c1a040b045785e1c11621325074b8293c121208c304698274c19a612270486827ec237a0f390bf7807c412160b9d029583cc41ace05d503158216c0c9f0b6f0a814112e264a0a19008581ba4081600c500a8831f429e2100f03bc82184068b01490481409ae302209110205822bc2f0e08b1099283a5c149e090904618234c010a026b0a768334c15be17e501a285f2409b20b230380824640c9e0f8508a3814c41216044b022082f54049217fb03ad81ba420761129073682fbc0baa180503188216c0ef9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x915002e8087c066e0903026c848ec16460917008d85424081608af0bc3822c41d2e0a4f0a5380ce414320a69018a801c415de0b0702648236401c2156f04858420422f60cd30211800ec11ea00eb00788602a00e3005d048b80c54264a0a190a1e80cdc12060b23026c809ac122a021f008d860441222060d0a848102c115e1787045883a5c149e) (ReplayFast.packedGroup 1 0x1c615e60af905de83b7c09920071058c8132c01c20acd096f853ea01d71811048884c9404d6))))
def a1 : List (Nat × Nat) := [(46,0x7c83c016a09903e81c0032011), (50,0xf707902fc166032), (56,0xf407803601aa0c105e02e016a0a004c825c12808d04001f40e00540200080032011), (117,0x7a03c016a099046022010007d0380080032011), (128,0x7b82fc166032), (155,0x14006001fc0fa04101e00e0060020), (198,0xf705f82d4166035), (271,0x7c03c01c20a104c81c0052019), (309,0x3c016a0990380184032011), (328,0xa084001f20f005a82640f007001c0080032011), (411,0x7c03c013207d0380104052019), (418,0x1e00c8038014409a011), (544,0x5b02a00ec03e01c00dc06002f014809002c008), (807,0xda06b034c166052), (895,0x15501800a804802000d004101e00e005202000c8044014008), (896,0xaa80c0054024010006802080f005202000c8044014008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143d056a845ec0ca6040506b78523200d30063048882464165608af0bc3822c4264a0e97052781cfc182a1075057d82c0416c60b6105ac8243413f60069010583c640c32034500514082e121a09fb048882cac115e1787045884c941d2e090904618234c08c6046f06b58082c02a200df01024082e08fe046f023c81174121a09fb0488822bc2f0e08b1074b8293c121208c304698458c24020f7d00178242c03e20b9d029f847841c9a16cd07eb83344168e0b4b058d800441bc9020587bb8246c08f60903023f84c94285602048034c243413f60b2b045785e1c11621325074b8293c238200a30034811ec1eee047f09008240c123601510a158037c040b04c107e88138411ea091708e283d1a01bf040d02028334c2de614628051c4c942a1208b10bc3822bc0c36061f030c8245c1216015b016b80644034a16530737823d409aa0fd105e485e8c244500698650824342382090f002e822c4121208c3046981a140d160b370051801a4182204190b58840d400e30b8b0a2b401a60d160ca1059580174264a08b10461801c408ae044f06b785ac409c208f505c582f6c122e0069048d4028e17420b9d02da401c6166e04d90afd82fbc1c2e04550bf982b5c163604cb09a84018e12320b2b002e84c94116208c3020581bbc0c1a063707fd83bc4182a107504868291415da0afb058082d641e360063078c81a140d16090f08e0801c42146045706b785ac411ea0bdb05c58246c22560917071b801a6115e1787045883a5c149e0903008a8240c166e074b014980efc00d20a6300948503200e308b104848230c11a60ba105ce84e4200d30903079282484116208d1048485e1c120e08c30469822bc09860fd105b682c7429ca08f50bbf82b140e620129050480dcc103a17a10950801fc2e0500638486827ec0c6e060d03778102c165608af0bc3822c4264a0e9705278230c08f6047907bb811fc1206091b00318473c16720b3702eb8176c0d1e016d00f884804211e015101028082c285610c507e88245c11ea11c507a04018e1eee091b023d8240c08fe047903778102c264a1509059585e1c16360b1d094e8130c021204e1026a8286414c6142b048b823d402aa015108e283a7c017a0f7d046c8017e014604b4802ec4c94302209110205809ac122a060d002e824640dde063702eb8017c010e047b07bb8087c1206091b084b81d9c10be01110148850aa00bf0915048c818dc0dde0b2b03068102c264a08b104618017c12060063039f81a2c182a0afb05808529c00d204e1048b85f84077e10df048d401a616d60b3502608132410b60b1d08b88540a00c7077103b385f8200bf0919031b81bbc2f9204d903b7841d42125005d8c088244404d60915030684c94116208c3002e8245c043e03370481813641646005f01e88431c076a0ee105798246c294e1380802fc4c9400ba0337048182c8c09b2026b048a8087c122e011b0c08824440c1a15090205822bc2f0e08b1074b8293c120e0909079282484123e0cb9065b8330411a208c30469801c400c6007d002f801dc00d20315018b848fc1c46110305de82bbc14420cd30a538446c1dbe09f909c48246c2d6a0b190bf1812e411ea032d075b8026c11b20e17028483e8401be113c825cc2c642f0e08af04588334c1206091103068102c120e0909079282484123e0cb9065b8330411a208c3046981404207204b9046c82f84158a05d107d083e1c14c200f18511833e200d30071003b8017c00fa0069003184c9400ba0337048182c8c09b2026b048a8087c122e011b0c08824440c1a15090205822bc2f0e08b1074b8293c1e4a0921046882424120e08c30469803c412160b9d0855813ec22360edf08498246c2d6a17e3025d845ec19a20adf08a385fec191e05b308938132c122604c70195829a41e5105b3848b84b8c11e904bb846182424116208d3048582e74122e08af0bc383a5c149e09db054584c1408460aa90a7684dd411ea16f304fc80d34086e0ce10a788394a00e31325002e80cdc12060b23026c809ac122a021f048b8046c2a12181104888102c115e1787045883a5c149e090904618234c00e206f500788242c173a10ab027d8446c123604bb04ed8108c29da08f504fc810dc29e205b2825dc12ec14d2132501358245400ba021f019b8240c149e08af0bc3822c41d2e181104888102c2a1204d9003881bd4164600f104858230c121208d305ce842ac09f60edf0a1e8183422f60cd108408451c188217fb050082434191e1805006280dfc180217ef0973851d40d1904bb8c08824441186090904588234c264a0a4f045785e1c1d2e026b048a8542400ba021f019b8240c16460071037a803c412160b9d026c842ac081604fb076f82b4c2236091b05fb850f40c1a04bb0a7884504121a09fb02d9845ec0a560eb302b0815940996066f0a4f817620b6708c30484822c411a6090b05ce8087c122e011b0306822bc2f0e0e97052784c1408460aa9048984dd41ec6023701a680d4c180104fb846182424116208d305ce8245c02361787045782c1c1e6e08d908bd8334c260a04230b798244c11ea023701988602c06ae034c825dc230c121208b1046984c94066e09030591803c412160b9d026c842ac122e011b020585e1c115e04bb058383cdc11b2117b0bef84c14099b02370489412ee12060b23026c8245c264a08b10bc3822bc22360edf048d810dc11ea042302658112e1d66117a821bc594c067303570a1a403c612060917045885e1c115e02d70ab78532411b20357058383c042ca608f48038c4c9400ba0337048182c8c09b2026b048a8087c122e011b0c08824440c1a15090205822bc2f0e08b1074b8293c121208c30469801c4086e0ba105ce8242c04a202d700758529c2ac60bc90260845ec19a60aef054f827e4227e156d09768446c018a14e9091e8243412360fe9047a84b740656090f086b85af4166a0f708075c2be4177a00e1864c82fb200e31325002e80cdc12060b23026c809ac122a021f0c08824440c1a040b091d801c401d5) (ReplayFast.packedGroup 2 0x14f1016b85504122d026b848682444264a1509002e822bc2f0e08b1074b8293c121208c3046982e740b1e0c11034382b540ca60fd701358276c15160aa9021184e9c1c9a14ed047a815a4191216f30a7880a4603760fc48135c50f422f6148d02028087e09aa12248105c243400ba08b104848230c11a601f100f58242c173a06190608839340d0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xafb05228243413f60911099285424165608af0bc3822c41d2e0a4f01058028c04d6090b00ad83224037601c1019b85fa4032e023f0bcd8245c09ea16c30aa040cde264a) (ReplayFast.packedGroup 0 0x68b040d0674409ae16c2))))
def a2 : List (Nat × Nat) := [(46,0x1e00b504c81c0032011), (47,0xbe05802bc15408e01b80b8052027), (49,0x2000f0070835416a09903e01c00c0011), (52,0x4001e80f0070837016a09903e01c00c0011), (56,0x1fa0fb06f83681ac0ce04f027012408a), (81,0x3d01e00e106c82f016a0a404c81c00aa05002680c0018008), (111,0x15502220b504c82541140550268030014008), (112,0x7c02f01700b5054029012808003e81e40d005801a80c0052008), (117,0x7c03d01780b805a82a012808d04001f40f206802c00c0052008), (120,0x17408403d011007c03c01d80c805e02400a0030010005), (258,0x5001e80f007082f016a0a40508264128070), (261,0x10007803841a80cf06602d414009903801800a2011), (271,0x3d01760b705a8290132094), (309,0x10007e83d01e00ed070835019e0cc05a828013809903801800b8011), (328,0xa682a00d003701800a4048008), (411,0x7e83c01c20b504c81c00d2049), (412,0x12907c01fc0fa07903a01a0070037), (418,0x29a0b504c82541080440120030010005), (539,0x15501f00a804501fc0fa07903a01a007003701800a4014008), (549,0x7802f01700b204a02180e0034), (614,0x1e00d603c81c00b2019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x907048483c941242091f065c832dc198208b104688230c11a60f4700a482ffc11ea0a65052e804bc02660131026a84e2411b20fa108e7812dc286e0d6b02498134c086204230225410e6122e0f77048d811ec120603bf0b7a811fc08f21509045785e1c11620e97052782424118608d301ae805442bca0dfb08b183dfc29e2091304858243c173a10e68120c245c1eee091b023d8240c077e16f5023f811e4264a1509045785e1c11620e97052782424118608d30a158411406ba01510a7880cdc1bf6090b048982e742f7610e704868028e1efe090e8034c018c122209190595822bc2f0e08b1099283a5c11860069031d818bc0c86090d04fd8028c08ba047b023c83ddc08fe067108e78240c1236018304ed82a2c29da016b012082914186e0b1d021c8499c2855043987bb8246c08f60903023f811e408ba090d002e822bc2f0e08b1099283a5c04d60439070f82e8c11ea04e302708245c238a159d0a2e8329a087308af0bc38276c29da16f30545811fc08f2045d0486827ec122208b1099283a5c149e09090a7a8103401be17710a2e8480204d70439021f82e8a0483090d0488822bc2f0e09db0a76805ac11620e97052782424118608d3084783dcc2382090b05ce8393204170b2b0a5b82d142fba0f6080c1c3ddc1236047b0481811fc08f213250a84824641656005d045785e1c11620e970527845ec19a20adf02028081402aa01510017827bc13da016d005e828d41432105b07e88245c11ea11c50a12405b6264a04e3008182f22014709190034818ec121a006300518082c238100a3848c82cac00c600690135830dc0c76090d04fd8190c0c82091109928542400ba08af0bc3822c41d2e0a4f04848230c11a6016d051c8090401460619029f8060c09c20e030227840d419a6040d0489805ac2eee022d05d94060e0306005d048c801a40c820b2b0031809ac186e0911031d8243402da0a3901208028c0a7e06190608827ec0c8608af0bc3822c4264a0e9705278230c11a605b504ed82a2c084a125f0554853b412260b8300b5808b4163a05bf0903853c42ace0ae109d5416d600ba0641029f818641822143d031d8243413f613250a84822bc2f0e08b1074b8293c1186117b0668810141bfe0d6f04818396411ea00a1005e8031401f61249048d8490c1716090f032e8004c180a052f82d3800b20307005d048c801a40c820b2b0031809ac186e0911031d8243402da0a3901208028c0a7e06190608850f413f60643099285424115e1787045883a5c149e015b019b8060c0b6a05bf08bd83344080a0dff06b78113c120608f501e88028401f601a50924806741236017b0297416fe182209190595830dc0c860641048884c942a1208b10bc38230c115e09db05458109424be04230a768244c17160b830898823d4240e091b058e83f142ea6156701ab848d415de03bf076f8240a0b6b090d04888056c13f6005d045785e1c11621325074b8293c11a604e10701845ec19a6153d0bbb8494a0a7f0619045882424118608d3048b855041c0606a1034b845ec0a03125f06b54060e1162090904618234c0456023f04898245c09c20ed88051c09041656005d045882424118608d3048580cdc014601830280808ac047e091308968245a0a03090b00ad827ec00ba08af0bc3822c4264a0e970bf48488c034a03d102274028e1216015b04fd84c942a12005d045785e1c11620e9705278187c014617e9091182b7c034a117b01e883f1408b20423047a4090613f613250a8482cac115e1787045883a5c149e090904618234c17420b9d048580cdc0306061b030f8028c089209170bf48444415de01a5005c8044c2df6090280c1c242c02b609fb002e822bc2f0e08b1099283a5c149e0183006280694005a167f00cb808fc13e209170a768334409c209d9081285df42051018384858056c13f613250a8480174115e1787045883a5c149e03d107e2802ec11ea018309118443c2052116480c1c08ac047e091307e38245a02db063b0486827ec0c860911002e822bc2f0e08b1099283a5c149e090904618234c0972016d05d082e7412160c89019b84d84037601c10bf48334407a202410814405b6115e1787045884c941d2e0911031d8190c121a09fb025c8542400ba0a4f00c1805ac02b6016d0a768334c12160ebb06f98276c15be0619027d830441ade044f06ff8380c15d6143d047a8240c122e00a10280814fc29e2172901e88031401f6002d092485bc4002205b387ba8246a0a7f090b0486827ec115e1787045883a5c149e11370bff8243a0a03090b030c822bc2f0e08b1099283a5c149e01bb00dc80f44005a14f10009806f62732090e80c1c22bc2f0e08b1099283a5c1222063b03218243413f604b9059580174149e01b100dd806f40a0209d9056f853b401460c1106b78113c1bfe0e030a1e823d407a20903048b8028429e202cd019b849241216091b087a8060c0a5f12430487414060c76090d04fd8190c036201bb045785e1c11621325074b824440972005d066985bcc26ce0501048580cdc1dce03d101208113a0a03117b032082cac00ba132504588230c11a6061906088113c24be0aa901e882e0c29e20337058e84eac0aca0b450261409ae0c76090d04fd8190c0c820911059580174115e1787045884c941d2e0a4f04848230c11a60a45057d82c0416c2026b04878470401460345048582e741822143d025c835bc089e08f50264806ec07a214f1027d8060c22f60aa9092f84eaa03070a4f04ec82a2c29da14830009802840b4e0ced00c185b3209f7016b00b6859ba0993135d00d88334c0977052f06c9412e6081a0405066985bcc02d60ce909aa40f46264a0a4f045885e1c115e04e3026a80f42068b063b04868190c264a1509002e822bc2f0e08b1074b8293c121208c3046983224066e01bb00e0851241226034505ce83b6423ce04e301e8c54ec11e9034580e0806ec02b609fb002e822bc2f0e08b1099283a5c149e17e900cb851b4047e179b08bd8334c122e04f5081485bcc0689) (ReplayFast.packedGroup 2 0xee1058384d8c11b20619075880cdc1215043f848b80cac045a1215048c822c411860dfb01df80d2c12060337026c83b841216061909b1410e6122e13250a84822bc2f0e08b1074b8293c08f6047907bb811fc1206091b0b7a80efc0482043101ae8579408720dfb0a7880cdc121a17bb0489410c61eee091b023d8240c08fe046f023182cac264a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x123705c5830bc121e065d04898078416fe01a501e88594c11ea051103838107c0e9e0b4f0268412de0c320c288249c1364242a13250a8482464116217870461822bc17ee) (ReplayFast.packedGroup 0 0x1346121208c304698246c219a))))
def a3 : List (Nat × Nat) := [(52,0x2000f4078038416a09903e01c00c0011), (81,0x2200f006702400e004d0180080022008), (182,0x3d01780b504c8214082039), (193,0x3d01e00e105a828413208603e01c002200c), (222,0xf007403601920c404401c009c048), (261,0x1fa0f407083501980c505d82d413208403e015409a034), (288,0x7e83e01e00e105a8284132074038015406a011), (309,0x3d016a0b20508264112034), (418,0x3f41e00e106e836016a0a004c81c00d8055028013c092011), (488,0x12807803841720b504c81c00d0011), (536,0x14007e83c01c80e105a828413208003800e0068030), (540,0x7e83e01e00e407082d414209903a01c00aa011), (543,0x17808003e01e00e106682d414009903f81f00e8070030015c0aa038), (585,0x4a02000f007083341820b505002640f80700300100070008), (603,0x8003f41c20cd0648280132060), (604,0xaa80cc05a826412a08a03601700aa0500268030014008), (605,0x324148094046022010a045), (612,0x5540a603741980c9052025011808a04401b00b8055028013401800a), (616,0x15502000fd07d83c01c20dc066832016a0a8050027013208a03f01f00f207003401800920300148044014008), (637,0xaa80a404a023011408802a813408a00a), (640,0x7e83ec1cc0e407083601840b50510270132092045022010e018), (663,0x2200e106883240a00300088038018008), (729,0x7802c01540a604701f80e002e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33585ce818641821012b848b824641656005d0992822c4121208c30469813542ee601f100898240c2d72051f057a81d0a01eb0911021c8245c1656005d0992822c4121208c30469803d411ea04d502118132c22f60adf02028131c021a01f105ce818640b7d00f58488810e4122e13250a84822bc2f0e08b1074b8293c121208c3046985d4c03e20b9d030c803d419a204250489808b4066200f90a7880cdc068900f985fc8594a01eb04cf0a1e82b4c13b6148d030185e1c115e08b104e98334c264a00a10ba98542400ba0e97052782424118608d30a69837fc1206012b007a803e42ca600fb09248246c0caa0c2f0ad08490c180a08d908e08169c002217f6807cc180c13f608af0bc3822c4264a0e970527853c4066e10e70487847040026002d02d381a1c0bce0562807ac240c264a00a10ba985424115e1787045883a5c149e00c5007c8054407a217d7007a80cfc029501f1848580cdc0b69013f810e827ec123200630488801a40dda06f30372810e41656005d045785e1c11621325074b8293c121208c30469810641836013f0a7880cdc12160b9d030c830440b7e143d047a80cd41226034504ed80284291a0ad50602807c40b1e05a70a408243a087f03bf0210c04a41af103458a768334413b20492819ac1b94122e08c30484822c411a60b9d030c816fc11ea03350608850f4264a1509021f81bb416561787045783b64084a0421026c812f419a20903005080d140bb703bf009485094146a0eb681a2c22c4121208c304698246c0bb60c2f0af583112027f04190992854241232006903728245c00c60911037681bcc0872043f010e827ec00ba08af0bc3822c41d2e0a4f04848230c11a60345048582e740c320c110a1e816fc11ea16530062803ec066a035701a580d3c045a0913076c8109409b20cd1048180284077e00f5048d804fc2fd50335819880cd41226032d02edc3b0c123505bf8608835bc0846040508bd40d1612320b2b020c8306c264a1509003481b94122e0063048881bb40de60439021f8087400ba08af0bc3822c41d2e0a4f04848230c11a6015b00f5808fc0b6a0b9d030c830440b7e05db02f480d2c068e033b048d8490c0caa090f048980d1406620743047a817ae15da0f4882f4c0d5c06be05e58bcd80672068b01eb00ad84c942a1208af0bc3822c41d2e0a4f01a2828e4017201a50a24806741226017b0bdf4176e0c3201eb00ad827ec264a1509045785e1c11620e970527830140d16058f02d38190c121e0345051c802e4018a01a500dd800b42522019c82dfc246400c60911003481bb40de606e5021c80174043a13250a848245c087e041902da818641186090904588234c173a0c1100f5822bc2f0e0e9702df830140d16058f05c18243c0842125f020f80d141226117b047a828e402f2152e82dfc245c047e09190595822c411860ad505c181d0c1e320b01048783284184a1171048d8244c065612570a24416d6122e023f00f58056c264a1509045785e1c11620e9705278230c09a20191048d8069406be0e6f01e88594c0172113f075880d2c11ea0a2106698236423b204050a3883d740a7f0f55061241066264a1509048c801a40dca09170031824440dda06f3021c810fc043a0b2b002e822bc2f0e08b1074b8293c121208c3046981cdc0e6a0419025f814fc1216015b00f5808fc09a20191048d8069406be1113089f83ac406960cd3046c81c2428e206c1061285ce20a7f13250a848245c087e005d045785e1c11620e97052782424118608d305ce8186418220f19034281a2c2d62090f08e08169c166e04d3056281d1c28e2040108bd8334c1ade0aa10553823d428160de4825fc2444264a08b104848230c11a614f1019b8242c173a0619025b830440d1616b1059b82b1428e2117b0249c52dc1b4504198034824640e6e07d90992854240dca09170031824440dda06f3021c810fc0f5607b1010e81e640fe207e903e781fec0fbe079d03fa801740f2e08af0bc3822c41d2e078b04848230c11a607e7056182aec157e0727058e81cbc1ad607f7048d81e8c0fe6049303e08134c29e2033703f181eec12160b9d030c830440fae0f19034281a2c287a07c50487847040b4e02930a2b81e4c192207c703c781f6c0bd60ed902a18479c084a05e902f281f4409b20419025f81ee40f5208f508bd8334427e607ef03e581ed41206079103d2804a42fea0e55005081e340f3e0e388269c246c122e08af0bc3822c4264a0e97026981344121504d3848d80174264a08b1048485e1c118608d3045782e740c320c11078c81a2c287a1457076c8479c084a04d901e8823d419a20903007d804a4065a0b9a8268c245c047e01eb00ad85fa41fca035f01b24124e043a091900318244400d206ed037981b9408720917045785e1c11621325074b812dc1216015b00f580cdc047e0fe500c880efc034a0493048140876123200630488801a40dda06f30372810e4122e13250a8482cac115e1787045883a5c1186090d090a818ec183604b7048580cdc047e04d1010e8244c0c060c9d05e881a14121e117102d082c6c2d22043f01ccc0d7c28ed0365819d80d2a043b090d02688246400d206e5048b8018c122206ed0379810e4096e090b011f80cdc16560c1b031d84854264a1509045785e1c11620e9705278230c0656039902888168403c2068508f08243c0c06065b07eb82c6c087e034b01b280d5c2b96179b010e410fe02261725048140e66121a04d1048c801a40dca091701958018c122206ed0379810e4096e090b019b82cac18361215099285424115e1787045883a5c149e08c300d280eac06be04d301e88594c087e0b8b05ed8044c12060bf70b9285de42d6a0b1b05628476c121e028d017680e620a23023f07ac85afa09a70919025b8242c066e09170992854241162178704578069406be1653021f823d402260903028185c9209a3091900318244400d206ed037981b94087204b7048580cdc16560c1b031d84854122e13250a84822bc2f0e08b1074b8293c09a1) (ReplayFast.packedGroup 2 0xadf0202851c4045a04c705c58043417d2091b01ab80cac069501f1848b84c942a12005d045785e1c11620e97052782424118608d30ba98594c034a012b030c80cd40d160ad3059b81d2409a5012b8485808fc2fd100f5809f80874123200630488801a40dda06f30372810e4122e0b2b002e822c4121208c304698306c01ea012b047a85d4c03e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7c106be81e22092708af0bc3822c41d2e0917009580694121604d107588246c0833050f046c40cfe09aa0917099285424165608b1046182b4c084604cb0214845ec1226) (ReplayFast.packedGroup 0 0x4bd848981e440fca))))
def a4 : List (Nat × Nat) := [(122,0x2000fa078038416a09903e01c00c0011), (124,0x15501f00a804501e40ec074034016007003701800a4014008), (149,0x2900f006401e40e006802a8134022008), (159,0x2000f007082f816a09903e01c00c0011), (248,0x2000fb07c03c01c20dc05f82d414009903a01c00d006002a813406e011), (270,0x2000f007082d413207c0380180098011), (410,0x3841920c205a828814009904b0248114018), (415,0x7e83ec1f00f007082fc16e0b504c825c0e80700340154060008), (418,0x15501d00e406c03501980c904b82281100550268120014006), (434,0x17807c02040fe07903a01a00b0038), (460,0xa483e00fe07903a01a00b0038), (524,0x1fe0f005f82dc0e002e), (528,0xf805b02000fe07903b01d00b004101c00dc04c016), (543,0x7c02d80fe07903b01d00b004101c00dc04c016), (585,0x1f00f006402fc16e0a803a01c00d005502680e0052011), (606,0x4001fe0fe07e83f01f40f407803bc1dc0ec07583a81d20e807383941c80e307103801be0dc06d83681b20d706a034c1a00cc065832018e0c403c01ac0cc04a01e40e006e), (607,0x10007e83ec1e00e407083701a80ba05a8280132070034818009a018), (616,0xf807803200fe07403801a00aa04d02480e0022008), (648,0x2aa0520190079034015c0aa0500248044014008), (671,0x7f83841be0b805b82d414809c04a0248114034), (735,0xf006c02dc16a0a004c82200e0018), (749,0x1800b605401fc0f207602080e006e030014809802c008), (754,0xaa814809402a00d0058028012408803801800a4014008), (756,0x5540bc82a00d0058028012408803801800a4014008), (757,0x3e81da0be05e02ec16e0b5)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90904618244411a6005d02058183412320637045881bbc1e0a04d5047a81384122e00170595822bc2f0e1325074b82e7424e612d7019a8243422f6042505548107413f6091301188016c1236075506bf830541602109e802dc0234149e0fb1083580544283500178992854240f3a091903fa801740f2e08af0bc3822c41d2e078b052783c94124208d104848241c118608d303f381f7c00c6076f03b881d9c0ca2075503da8240c0ff207f1048b81f640fee091b0b7a81eac015607cd04888102c0dde060d03c881fac0fae124502eb803d40f320f05026a81ea411ea032d009481fb40f5e006908bd8334c2de60f8703db8016c29e20337016380b340fc607bb048582e7424e6033506bd8497c1fee07c10486850f415520aa105538244c0f8a090f08e081e4c1d6e07b907f381e340f36028d064881f1c013605a703ed8005c0f3e08d903c78038c0296170301d4801fc0736039f017785a3c1e5a0d8c8071c1f4c14c617a103d282834040207c90a81838c416d60d88802dc018c0156091904888102c0c1a12450bc3822bc11620767048b81dbc120616f503b8803d4121208c30469801740ca206ef0782813540eaa091b047a80cb402520069066983e1c13f216f308bd8175c264a1509059583a5c149e0f25049082344120e0fe3005c803ec02aa035701d383d1c2b2a014b01a7801fc00f20a630bd084524141a005b007180c9c02560b9d019a835ec287a0913007b808041512064f0a49404ae122e091b047a80cb4069e09110bc3822bc11620cd307c3845ec13b6060d048c8242c1fd6091302128453401ee0a890192829b4292a0f93064e80dcc121e00a18145848e200d308f504888102c0c1a1245037782cac00ba13250bc3822bc13b21247054a853b412160c11005080cdc00d2143d0717403d61222060d03778102c264a1509045785e1c11620e970527811e408fe012b0af2803d4066e12470485404ae08fe0903059584c941e9604310570808120157091903b38245c0ede09030b7a81d541236065103b882cac264a0a4f079282484116208d104848241c118608d30055819f408f204630237811fc0d02012b021c80904167a0b3f05b081bb415c20f610ab382f6c163a0731050682cec03e201830545803d417fe0149009885e8203e30a0104fd815cc1219012b8055811fc08f2067d048c81d9c122e076f048185bd4264a1509045785e1c11620e97052782424118608d3018e804ac2bca00f5019b82a2c1216018307c283d5a0257091903b38245c0636047f02378118c0ede09030b7a81d5412360771059584c94120e0909079282484123e0cb9065b8330411a208d307a382ffc02920431047a804c414ca0ae107b0813542f42138908e882c742a8500f58bc3822bc11620cd304fc845ec264a1509074b8293c121208c30469805442bca0fe90a7880cdc121e090b05ce83fda0157091903b38245c0ede09030b7a81d5412360771007a804ac015601f101ab82e44065a032b06d0402ae287a0767048b81dbc120616f503aa8246c0ee213250a8480174115e1787045883a5c149e0f250490823441212090704618234c29e20337016380b3412160b9d030c816fc228208f5048680cb4025209fb010e80f44015600a10a768334413b2016b092f810941fee0913048784704045a028d000b8096c24da014b01128338c0407020301104096e02520a3d053285a3c2f421239012d80eb426a900178094801e4002e0cef07a3404ae01ea143d048c81d9c122e076f048185bd40eaa091b03b884c942a12005d045785e1c11620e97052783c94124208d104848241c118608d30095853c4066e090b05ce818640b7e1141047a8243413f6021d019f853b4014203d1805e828d42849033f848c81dbc12060755048d823d4025208c304848234c1162090b030c84504121a0b9d059583d840ece09170b7a819440ee213250a8485e1c115e09d304ec85bcc02d60cd101a2802f424be0425055082a9c1fee06ef004d8244c121e0f2d03a082364051a0d8d052280bbc1aca03ad066f808341c41021d80948293c01f6015500dd849241e8e159500a58028400fe0079051e853b419a2152107fb8096c238213548095c03d412320767048b81dbc120616f503aa8246c0ca20771059580174115e1787045884c941d2e090904618234c03e20357009582e740c3205bf0ac5823d203e30767048b81dbc120616f503aa8246c0ee213250a8482cac115e1787045883a5c149e0f250490823441212090704618234c07a2165305f485cec1f3a08f505108286c083e042906698244c080a147106bb808b406560f550be7830e4158a007f003c80494027f0a0d0a90403d612320767048b81dbc120616f503aa8246c0ca207710992854241656005d045785e1c11620e97052782424118608d3019a8242c066e00f5009580f44227e0069066981bcc0e7204050b3e8134408b2067908a282432025709170485808fc123201a501ab804ac068e090d018e8446201eb0767048b8234c11860909045880174066a090b011f80cdc0ede09030b7a81d5412360771059581ccc01ea090d090a801a406ae03490196853a4065608f50489813540c060ee907558457c22e10069899285424115e1787045883a5c149e0e6f0034403d612160917099285424115e1787045883a5c149e01eb009584f94034a006981e8844fc2565006383ef84c942a12079d048c82cac0fea005d03cb822bc2f0e08b1074b81e2c149e090904618234c0ff6006303e78244400d206ed037981b940fd207f1048b810e40f32021d04fd804fc01ea0737058d81f64097e07e100f881e9c11ea04d508cc81eb4067e0795019a81ef41216012b00ad807ac047e01a500d081edc0f8e07d5073781e940926011303d98240c1e1e177906ad8140c0a3e050703fb835d40f420af3058981ebc1942078f0b658443c1fe60bdb06b582b140f86090f0b78853b419a207f3059c82cdc16760f1903c685bcc296a054f03e581f740d1207bf03018488c01a207b902c481f4c0979) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83907ee401a6011a13250a84822bc2f0e08b1074b8293c1216119f011d80cdc1fba17d9084385cf403220c9304868243c106a0cd30031c2d8c0c76161c802dc005c011a13250a848246400ba08af0bc3822c41d2e0a4f04848230c11a60911007a8102c0dde060d031b83c14248a04e1048b8016c1216119f019b8091c1fba17d9041a8064200b7) (ReplayFast.packedGroup 0 0xf5846c819542c5d00e380468293c03ea))))
def a5 : List (Nat × Nat) := [(11,0x78038416a09903e01c00c0011), (45,0x7803841800b504c82000f807002a0104070011), (49,0x3f41c20cf066831010a04c), (52,0x1fa0f007083201800b504c82000e006102a8104070011), (80,0x2fc0fe04001fc0f407902d813c07c037), (85,0x101078038416a09903e01c00aa011), (113,0xe10648300150080034018409204101c00a4022008), (122,0x1fe0f0070837c1a00b6050027812e09104401c005c016), (159,0x6ee06d830814404201d008803c01c), (257,0x2ac0d603b01d40bc05802b815402c015)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b04a4825dc12f2098f04c682644133a09c10698826bc1a060d47068b826041a4609310686403fe01fe096504a88254c12c2096304c1808a4133e098f04c68264413820d2b0696834fc137209bb04e383484125a0d328114c03fc12a60d3b04c18274412c6096104a8825941a5e096b04d88350c1a0a099304ca8270c1a820d0f068e8351c12560923049e826dc1a3e0d06807fc03fc125e09290492825c412ea09430699808a41a12096b04c4834e419fa095d04af827341a960d2506948353c136a09bd04e08269c1a220d1a8114c250c12ea09710492824a4125e095904a38255c12b609cb0683834ac1a9a09a304d4826bc137e0d490689403fe01fe095904a38251412ae095b04e5825f404520d3b06828343a0453097304c3825a41a1e0d2f04a0834d41336099704e2824dc12720d26807fc03fc12e6094b04c3825a41a820d0104a78273c13020d51068782694134209ab04d9824ac1246093d06a2834441a660cfd068e826dc1a4900ff869d803fc12ba095f04e6825fc1a7e0d0904b78261412ce0d0d0694824dc1272093b04e48350c1a46099906a3403fe1a760d3d069b834e41a060d0904b78261412ce0d0b0698824b4124e093f067f82694134209ab04d9835341a2a09bb06a4403f601fa00ff0adc403d6166e0b2f03a1402ae16620b3903a140176077a1637002dc0d7c22d90017848c82cac00ba08af0bc3822c4264a0e9704618005c00b604e300558240c08f6076f07708147c15ea0af307788244401ea090b08cf80cdc04760229030d8180c0cda0917048981cfc0e860ca10b1b81bcc2586035f048d80ef41ea50229848c802ac1206076f05958016c09c6047b028f82bd41de20911000b801741dc200f50485808ec066e119f045885e1c118608af010e82b4c0452091703728442c1dad0229827184c942ea6010d047a816fc084604cb0110c10cc0895021d899283a5c2cfa04550102c334c081a16f309a1403d61232076f023d8138c16561325045882424118608d305ce81864066a0dff022782b4c22f604010a8383efc122d00ab802d8138c002e0919059580174115e1787045884c941d2e0909046985bd401fe010300468245c11ea105b084b81b9424ba0767030d855040e3e0fc70706845ec1222090d0a7882d24298e0913048d807b404ba0f67011480f141da60fa5015e819dc2ef617e8802dc005c12320b2b045785e1c11621325074b8293c121208d3002d80a8c054202af014e802ac120603d901e28245c123604e10372849740c361541038f83834121a14f105a481bdc11ea159f0831854ec0c6e06a100d285fa4122100ab89928542400ba08b1048485e1c118608d304578136408f6104100558242c066e00f5010282444081606ef030683c12040b1041074b8293c25f201f10b97853b20157047b026c84c942a12005d045785e1c11620e97052782424118608d305ce818641e7e033506ff8113c0b7e091108bd8334c081a08f5055485bcc13f2002900628339c206214f1097e4016e002e13250a84824641656005d045785e1c11620e97052782424118608d3002d8240c09b2047b03b783b840a3e1041057a82bcc160e0ef1046c824440156020505ce83b64066a0dff0227816fc1226143d05698334c080208f509dc85bcc1f7e009b075b80cc4122d0205899285424115e1787045883a5c149e090b08cf80cdc04760eb10062806942cfe10bb0b9e8243402ca090f0100c18ec179500ab848c8016c1206076f05958136408f6051f057a83bc412220af307708005c115e1787045884c941d2e08c3030d8180c0c32066d048b8244c1216119f03a183284066e12c30be08510200b70017099285424123208af0bc3822c41d2e0a4f0484853d4011a005b0416802ac0c1a061904888242c233e03370b15807c201570017002d820b408f604d9004684c942a120919002e822bc2f0e08b1074b8293c121214f504618234c0156090b08cf80cdc2c5600f500f882444081606ef0782407c61d2e0a4f011d83dbc02571603007dc0314259900f58485822bc2f0e08b1074b8293c0c760637048682f94122100ab843f811ec09b213250a8482464116209090bc38230c11a608af05ce83cfc110e0ed9019a837fc089e05bf04888244c22f60cd30200808a424be0aa90b79803d40156063b033982e0c121a020b02b3403d622f608d3037681bcc0dca13ab048b853c42ff900ab843f81dbc1656073f060a82bec098a0069843e8539200b70017048c8242411a6005b0055801a40c3200fb007a808f4045209170489813840dca10010aa081c7c0d2e105e807dc2464002e005b0034818641186090904588234c173a008d09928542400ba08af0bc383a5c149e0263031d818dc0ce60677048680cd403da00fb04ed82a2c24be0aa90a7682e0c02d6012b00c1c329c211d012b830c820841072056706c58082a01f701ed04fd8023400ba08af0bc3822c4264a0e9705278242429ea117b066881014089e00fb0bde82ab42fb500fb8062805442fae0148807ac2464002e005b0034818641186090904588234c173a00ab002e84c9401ea14f1019b803ec08f205a7019a816fc0d220f630a1e82b540bce0aa90a46403ee002e0919002d801a4264a00f50a7880cdc01f6008d0a84822bc2f0e08b1074b8293c121214f504618234c194e012b08bd833441f0a16ad048680ac4018a16830b89856b4146a0a65052e85ebc0179012b800b803ec0c3208c30484822c411a60b9d00558246400ba08af0bc384c941d2e0a4f04ed8497c1fee14ed048785f1c0372012709ab82432024f061905ce82cac16c61215060d8400c0e7e0b6505d58151c234500fb830c8230c121208b1046982e742fca01e308bd803de1fee090e807ac2464002e005b0034802ac011a13250a8482cac115e1787045883a5c149e00f507ee807b4121a0b63092e81cfc0de617ce807ac18641186090904588234c173a005d09928293c2f0e08af023c8169c066a05bf0348850f411ea0ad50a9d8055417fe0f470093803d41235) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x128b048040f260b720e5a81d6c2a84232503a784498409a073f0e45048140dce112e1504819fc19941132055302ac817c41cd605c3019f40d3e15420fac819fc22640aa6055906548225c0be1033187aa8237a065b0ba7045b40c9e0cbe027b03434026e01360e688157c0f341b7502a185cf830641ae1029d852780d5c06a600b905ba828dc14361561001640a2e1fee0561029584b3a004311c30a47822ec004208b2812dc00141f99024184fc827f41171022981e480ee4182900ff807f825e4129a097704a4825ec12aa098b04b6834dc0452022d06a7835441a620d0b04d3826b41a6a0d150499824d4138e099506a583462045b09a304d48340c139e0d128114c03fc12aa094d069b825b41316) (ReplayFast.packedGroup 1 0x211c374c1b9904018adc8100419a614ed054582a64152e001302518115c091a042b06764107e1b9a076106304100613a60ee506bd8334207a3))))
def a6 : List (Nat × Nat) := [(11,0x3c01c20b504c81f00e0011), (16,0x19c0ae04f024011e08a), (45,0x14907c02000fe07903a01a00ae049), (46,0x15501f00c803f81e40e806803081600ae0550280124014008), (52,0x3ec1c20c105b02cc0c2041), (77,0x13605b01fc0ec03801b80bc052016), (85,0x4001fa0ec06d834c17807c), (122,0x4001fa0ec06f836c17807c), (123,0x1e00e8070836019208804381c009c048), (125,0x15502520900450140092047018008002200a), (126,0x4c8104072037), (127,0x6a834419a0c5050826412a091), (147,0x10007e83a01c20dc06683241840b50510278132092045021c0f8048), (149,0xaa814806402a012008a03401600a004902380e00600290100044014008), (193,0x1980c004802000b805002681100820380180080022008), (248,0x2aa05201900a804802280d006102a8140092038014808002200a), (256,0x7e83b01c20cf066831011804c), (258,0x15501900b504c825411408403401600aa0500248044014008), (270,0x55406c03201700b5050026412c08a03401600aa050024806002200a), (272,0x1e00bc05c02c813209704482180e0034), (276,0x3f41f40f406e02040fe041), (278,0x81e39f5c78d6c69e035418a095), (288,0x66024001a005), (301,0x150084034011006a0300148064018005), (325,0x2aa03a01c20d806a834019e0c9045022009000a), (334,0x15502f20a804801a00a00380148044014008), (336,0x3fc1f60f107483241840a204f027012408a), (343,0x17807c01f40f2068030815c070037), (403,0x10007f83841b00d0050017c0ae04f), (406,0x3401800a00470220080010), (408,0x6002ec1700b70520250080034), (415,0x1c20dd06b832418a0c204b02480c2049), (423,0x16c09804b824811e016), (441,0x7903841b40d406983240c2049), (463,0x7e83a01c20d006002c00e0040), (467,0xec070837019a0ca06482440c2049), (470,0x2b812e090047822805e011), (484,0x3e81bc0dc06d835c1aa0ca), (488,0x14c06603000fa061028011008000c), (512,0x155029a0e806c035c1920c505802bc1520a004c822811004f02301100500180088030014008), (527,0xf807883a01c00d00678300102070), (529,0x1f00f107603a01c00d006002c0102070)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a900a8806fc19e60a2500d980ff416020c5506e98538c11f6028d09ba858e2036708eb00ed810e4006201b3046b8360c038a01c3025a823ec026613a28177c23a40a8a08f105558232c115a08c1047382f0c059e101f001d85aac05b704df071a40b3e115a08c104738232c177208e90abe82a940c2e05a70587812141b4e03ff004182bf418ea08e28156c05cc0a5a08ee80c7c00ec11d208ab046582304115a08e70abd8336c11d609f90705402de118a003b04568230411ce08cb05dc823a40b4e061702b0855f4154a0fab047882a2c161e08ab05bc81b442a9208eb05808139c02e215c30471855ec2ce500b1806182de411d609fd05458230429ee115d0722823e4260615090462802c4115a08e7046582ee4016e00b5045580b5c02ba08f7015680b24059e08dd001d855ec2af2006b00c7806c2059f015d05458030c2e920b01057d8313c016200b7005a85424181204df036e82a8c2d9204c10ae1818742af60ca28164c59e4007e04df06ab8522a055b02d7047b8030c16f208eb0722823e42a1208c504658239c04e6026f04778182c2d92173f026f859e204ab0a67058b822ac119608ad047382eb41b221023046b823ec11da1719009cc0ee424050129830581dd40dd20411039085cfc28c101258140804940559000d80068305c18250125816d80b5c05aa08f7047a81dd40b5e0b7906ef823ac00df0265047c4007e001a01110526823cc049201dd075085a32002b05af04e9804c40252012503ad82ab4025e08d705848232c11ce09d704ea8286414c6000d052683bac07fe155b000a823b403c2017b000f80b6c05ae02d5016780b241c8a08f7047c81dd426060b790ba482eec11d60aed05ad80bbc2846078a800fc05ec03c209d30098804a4024a075b05568286414c6000d0088829340272001f0822805242a120adb04098054c02aa01a9005f8065c13e608110037802f600860d92800fc0784025208c10092804c40eb2115d045680034101e081f0412857fc003e13df0128823da003f0a4d02d781dd4025208dd0082822ac115a08c10098804940eb2115d0825804bc11ae0b090099804e40f0e09d90556853b4003e0c13082280314034a0481077a820b4104a146d082684f7c11de09fb012a8392c11d5001f8094822ac11820131009281d6422ba01390097804cc11ba077503c38276429da017b055682a2c14320a4d02d780414115a104b05318235c161208e504648232c11ce02db016a80b3c059216c505dd85d242d0a06b901778291415da0e4f0475829bc09f21497005e812d402aa001f07a5812040f1504f984738235c05aa077502d780b6c177606b9046585d241c9e0a6f0b42823ac15da0a450b6280b24059e017b046e82864149a0105053182c24115608e50464827cc13de078b0240811e40f1204f9002085b240c1608ee83c5c0fe413f6164b00e9833d424fe01ce83c4c120408f2108300a441e1e14320a4d0082822ac115a08c103ac84574209608cb04738235c1522075b001d81e1c05b602d50ba485a1415da08eb03b0840942afd0787852680414182610450ba8812040efb155d047541dee08f2080905d341dc611e60495812485a3207eb01310094804940eb60009050d8232c11ce08c1045682a4413b60a4d03ac845741156012f046b804cc027208b509b8858d42c3200c500e9812540172103f00898045427f608f701fa823d41cfa02e5017082ea407e608ec81fac2314116a08d7057182afc15760ac304658239c118208ad054882c2c16ee04b5035f8538c07ea0aa1054d823b423ea08f103038378c08a608ef03b3c103426710761858483e220eb308e7073381d6429ed075b84738399c115608cb0460822b419a612d108ae81d66157607370664844ea0e9708c104568239c2f1208d4827ac299c025208c501c180e24119608c104568239c0272077703ba8052411e6102105e0813d411de07498a6c823c20e7308ab045680fbc1e2a0f3900fc807d411d608f305af81dd41d5d073784648232c195614f7055c8335a03cb01e5082e41cd6025e1295047d41cce21a6122d06e541cc6293609048397c459c117d0727872e82f620e3f0621030b8231a0e3b087901a4403ce14ee00f30a5841c26109613248383c2a3c151a0bad0b8841bde00da17450379c01042b7106e7850b827b4042e029588a980a520d8308a50a8b41a860ea610b705dd847e40d7611e4834bc0ac4057611068340c01d42f5a0c3c8339c07f422f60b1503bb819ca0cf30085081780ac41729067380fa819cc0d461212833ac22a40ce9000b8005846140ceb16dd045384b3a0ce701fd00f1807b422f611dd08db819be16be100c8336c19b4008206650995419b611c2003b0aa241996007a00410a0841946117a003d0a34418be1b0a10b500744123e091e00ad0252418ae1b5210ac82f8c53bc01060c7e82f3c295405f2015108574170e05ca02e9046d416fe0df6164082dcc05ec00260cea82dac0bf414fa02f702b3c0334187d055382c8815040ad1054f804e82f1c1dc505358466823f411fe08cf048f832e4196e0cc10666832cc195e053509c48335419ae0cad0560832c4197a0f810665414d6119a08fd047f8233c157a0ab9065e84e1c123a0cad062b832c4197e0cca8175c04d41446009f0175803620a3f08cd046782aec15720ccf0287c4e1c06db0cb106564096606da025905ee4141e119a08cf066a832b4196208fd047f85d9c19760cb3065c832bc196e0cd7066082afc199d0503806d80df409c7173108d44135600220a27051b8552c235104378ba9810da09a704d507aa413460022009d001786014145616d28267c2bbc15e20af50b8382eec204604cb829a8131e0dce0d86825fc27641d2e17ca825ec286c2c1d049980bd807840331049384ec827e4143610108246c0b5c2c9104558042856ca089f0b2b0377828fc14660fcd07128130c023a003f07f14112e13b201730abb410e614960ece8219c21242c91043185fd8126408a5042b8023810a60636133c8211c0f540845) (ReplayFast.packedGroup 3 0xa4f04fc8286c115a01c306738337419be0fe3047c839bc2a5202d3047a82c5416ba076d0788800d41e1a14eb09f68538c11ae0d830286823ec077a13a280e1c27e4010a0091046283e5c182208dd0024850ca006b09f9047a823a40b5600350b3281584294203ff047580ab411f20b01036885bdc1ba607830479823ec050202310983402ce143608e90465822b4118208e705e18158c15560aa502a2836dc11da1509005a802cc05de08f7016980b1c059a08f500e1812141b4e03ff004182c042dee08e280e1c23d41c8a08f90478808dc11d208cb04568230411ce0bc302b080ab4115608e504648407c2cee006d04f1800dc007608ef002985aac18660e3504758135c150608e307bd8299c079e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2cd847c823dc11e60231016980f54017217fd017e80ad406ae10c10b7280aac1ada10b30163c35fc11f5003581568158411f20b2704fc823b4119608c104568239c11ea003505ae81db41e22059b0786823ac283a016b046b823bc0d6a0509020183604226101c58042823141f2e00910608823740092045102728354c11e2027b0046800cc0006) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f9059380b3411ea0b1505ae81db41e2200350786853ac0ad6152d034e85e7c29c60acb0a8080754039a13dd05818008c0c8a14fc801ac23d4162a08f90a50815540069) (ReplayFast.packedGroup 0 0x1ac0214118a08ed013d80244011a003300018293c143608f70465822b411ce))))))
def a7 : List (Nat × Nat) := [(5,0x1500860420064022009), (6,0x32015006802c014009204601a80c0052019), (10,0x78838416c0a004882200fe04902080fc06a0290100064014007), (15,0x1c00b605402600fe04f024810406c0290120080032007), (26,0x3e01cc0e006c03381920c706082d81680a804a823811008403e01840ae04602280e006c0290108050022005), (55,0x1f80b6030817409a036), (88,0x2000f307883841a00b605802a413809104381c00d204901b00a4040005), (89,0xaa811807403841b00d005b02c015209104381a40900360148064010005), (91,0x2aa04001f20f1074038416c0a904c024410e078038012007003601a8090010005), (94,0x62029011808804280d4032015), (121,0x49814c07701f80b804e006), (146,0xb0038416c0b004882000fe06903081600a004f02480d8052020), (148,0x3e41e20e807083701aa0d006102d41600a204281e00e0054), (156,0x6002b80fe07d0278104078030017809804000e), (199,0x55408c83a01b00b60580244110084024011006c0350120064010005), (217,0x2fc14c08803581980b605802a814c08e04001e40d804f022010406c0300100044018008), (225,0x6c030416c09604402100fa079030811006c0290108044010005), (226,0x3601ac0c906082d814c0960470220108079030813c0880360148084022005), (242,0x17007802000fe071036013c060011), (298,0x55407903c41de0e4068030016c09104401f40820360180098040007), (300,0xbe03f010007f03e81d00c205b), (330,0x6f01f80be05a02b013808402200f002800c004), (342,0x1920c505b011406c005), (355,0xfd07a03b01b80bc05b01f80f8036), (356,0x8003e41d00e1054827013009504201e0032005), (358,0x7c03801780b605401f00e205e02b814007003601800a4048008), (359,0x3e41d00e105b02a412208702400d8042019), (365,0x3e41d00b505802a414c088), (373,0x9702b80fe06701d80c005e029), (375,0x11807c83a01c20c705b02c0152098048821c09003801b0064010005), (438,0xc685d1), (506,0xbb05b02a012008403f81a00a004902080fc052020), (529,0x3e01e20ec07403801a00c005802040f2061), (532,0x1f00f005a02000f207103401600aa05001c00d4060014), (533,0x1f00f005a02000f207103401600aa05001c00d4060005), (536,0x36018c0a904c825812808e044021c052018), (537,0x2aa04a019209904501e40d004901780a403200a), (539,0x15501f00a804c82280fe07d03c81d00d003701800a4014008), (540,0x88014009e02f0100044018008), (549,0xb083140aa02400c8030010005), (551,0x1fa0d505a82c81500a404201b40d00440148064010005), (554,0xaa811004802280c2049017806402200a), (582,0xaa812805402280f204901780a403200a), (583,0x7402e016e0b005482900d2027), (585,0x8883140aa02900c8044010005), (586,0x2c00e003f81840a004f0248104040019), (588,0x148064016009e0490220044010007), (606,0x88815409202900c8030010005), (607,0xaa8129045015409202900c8044014005), (611,0x3e41d80e8072831016a0a4), (613,0x7c83b01d00e506682d4148085), (615,0x8003e41e20e8068033c19a0c205c02d41620a204281e00e0034), (616,0x2200ae05402400fe03501800bc05202000c8044010007), (617,0x2ec16e0b50520264128034), (618,0x2b812007f028012406002f0130094022007), (625,0x17c09703f015c08003f81f40e805c01800bc04c00e), (634,0xbe84041f20f105b028011007f03e814009204101f80c0040018), (641,0x8883f015c08003f81f40e805c01800bc04c00e), (643,0x169c1b40c002d010007401e), (647,0x634051027804401e), (655,0xcc00c004e810007401e), (666,0xddc0c002d010003c01c), (679,0x12808802a0120068028012406002f0148044010007), (681,0x7883a01b00cf0648310110087), (691,0x12903781b0078030017809001e00c), (730,0x9482000fa0710340140078030017809001e00c), (732,0x129043013c09202600b0044010007), (735,0x8003fc1f20ee06b833c17c07e), (737,0xfe07782b80e206f), (755,0x2220f006002000e206e028010407c020), (760,0x6783081600a2049024411808a0440104042019), (789,0x7e83e41ec0f1077839819e0c205c02a4144078), (791,0x9a03a01700b405802a411007401e00e006a014), (808,0x1a8090042006402a010), (818,0xb40438154032015), (822,0xd405a0210032015), (823,0x4001e20e80678334160070), (825,0x3e418208604201840a2011), (826,0x540218108028), (828,0x38012008003881840aa0500268064022008), (832,0x2220f1030815408203801a8080032008), (843,0xb0830012008002801040700300100064022008), (848,0x1fe0fd07883a01a008604201c002200f), (864,0x21810800b), (883,0x6f01f80ee05f02d013808402200b803c014004), (889,0x9902a80a0032015), (891,0x23007902c0154070028010006402c008), (899,0x3c81e20ef07202e8156085), (900,0x1e20b505482640e2019), (910,0x5e01e20a904001e40ec0710340160070029), (911,0xf906c83240c0018), (915,0x7f03f010007f03e81e80dc06c02f015407c03c), (919,0xd805c0280126018), (920,0x1d00d80618138098048), (921,0x8003c41d80e8070836019e0b6050018008203f), (922,0x2800fe06002d810004101f80f007002f), (923,0x5d22bf82d806c01e), (924,0xaa811007c83c419e0b6057823c0920360180080022008), (932,0xd506102e016c0a2050026412408a044015806c018), (933,0x3e41e20b604c821806c028), (940,0x57f05b00e806c01e), (944,0x2f815e0aa053024410e02e), (947,0xb504c825412008402a81400920300120080022005), (952,0x5801c00b603f814009e04902080d8040019), (957,0x70834013209104702200c2019), (958,0xf105b02bc140091044021c098036), (964,0xe1050824410004101e00e006002000c8058028008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c5047781b9411ba010b8085830f20d3314f30456822ac118202d308ae81a8c11d20ec9034981a9c0d3606a5047c81d9416ba015104658239c11c6142b05268237416560e1d0372823bc2a1a023b022f82314022215d4831fc0774118202d308ae822ac115a173d00c883b342ec208ee831cc054411f205a7052882d8c056208e301ee83d2c2d2e05a98372823720b4f0a51059582c9c11ba101504714163e11f20b630322844e4200e0a4305958238c27f6178a82b4c23e4118208ad0123808ec049208f70477823140ea206e3089c811ac08be0dee827fc23d414a208f905b1823cc29e604ff0589815a20497024b01178091c047608f1047b83f2c11dd04ff847a823e416c608f301588230405a6115d0455822b40ad204710232811dc266a0b2703ab85a74118a04ff085980a9407ba03d50291823dc09ce16de82b4c23d411f208f300a880ac405f208e301ee83d2c054a02f3046e842cc147a0b2b0bc5835fc022606e5047b40f1e11e6028104658239c2d1a02a707388238c077a03c101e3823e411ee08f50b4282c9c0d3612048294c23cc02a202b10471850ac0ee2168d046e82314048e042506f1823da0a4308e3047482354034200c5046080b4c22ba08ab060982374210a08f701288046c2c0501cd84768538c0d7a01cd047d80a4c0502068704794127e11e6008d0b11411ce118202d308ae822ac115a09f904fd80f9619a603df8294823aa064306a900aa84124146e179e8183c23d4119608ad04608239c1786077f0b0583bb411d60b5f05588557424621195035a814a42c0205748170c232c115a08c1047382f0c1dda013104128294c162608310170820a407be08eb031a818b40c76063d0b23823bc1c2e08f904178299c2356032101898237411ee07790b9340b86118208cb0473822b417860eed0418820b402620825052980b4c22ba08ab03428314c0ede08fb047c829f405c208eb04fd80f7c0062026f017c823bc03ca0c670476820bc051502e184608232c11ce08ad05e183bb4105a068503b7823e40d1a082b0629823ec10620825052982c4c05a6115d0455859942c8e143f01f2820bc11da0cd108ca8473405c2052901838551c039903df8412820c414aa09fb0413800c405f201b9086885c6c105e082302b0404c6118202d308ae822ac115a0fa7074b8231427c608d48096c29540c1205a705048232c115a08c1047382f0c2d5208f9031b80f0c02920bff0b0a8298c025a0131046e8235c11f60e29037782c240eaa0a91039f8305407ca0b01060680ffa078708f9031b82304115a03dd01eb80f0c07be0685047b823ec08e613fc81ddc232c115a08c1047382f0c022202ff01cec2c3c11a902ff808880414022e08d5046e831c411ed0119846582304115a08e7008880464022e08d5061181abc11ed02d3847282324119608e70655853dc19aa0abd055d832b41986016f039b81d64195e0a070662832ec2341016f8501828141c25016b84748094405a2136e803ec1dbc21f60685003bc4d7411dd001b8462827e4010600770042801f4010e08e302a282c9c0ede08eb000d823541436011b05278127c02d608ef031b843ec1e3205a50476823d40ad602d305c98577a003708eb047181dbc164e09f904628232c11ce08c1045682764152208ab047282324183a0b0d0849814841aa604d7046e800ec143e024302d3816940b52058f047a823b414ae056900ae805ac02de08ef031b81a2c20560ad702b58577c05f202ff01d8800b427da1735000d8235c18ee048b0286823ec28ae029301dd8320c2d66039d034c80ca42d1e0d61030ec2f3c18e5056b847180b8405ce08fb087b8235a0ad30a7f052b827e413b213650674850040acb11430aef4090e0ede09d9087d81a1411de064300b58090c240d049f84758238c119608e70460822b413b20a9105278127c0aca10fb0477841542a5202d7063c41596149e08eb04ec8169c0b4a05a902c7823d411da02d309ff841540ac5049f8527823ac11c60b2704ec8232c118208ad047383074161a0c7508498127c09ae08dd001d815940b4e05a502d48163c11ea08ed016984ffa0acb003b047581dbc13b210fb03428158411de0d59032180c6c24a505638477800ec007e1245046e4155613b2003d066d85a9a0a8b00830043843e411c501ef84fc8276403de0635031f823bc0486003d05d980c4c0c7608f880f7c27e413b208ab0460822b411d601ef053f809cc11f2063703208190c11de14f708ae85a6a04e70a7f01e5809cc20c20c668001c046c05a6000304fc8286c13b202ad02aa821d409ae08dd001d850cc19d208f9031d815120aab02ad00018293c13f20a1b04ec802e41fc601bb001e823bc0a4e063902a2c5c6c11d504f98043811f411890049858a823dc05a6000304fc8232c11ce08c104568276415220a1b04798021407aa004904788137c09ca14090784857b41c6a08f90a198237209bf08f70479808c4011a0033058a8293c063e0f09047c8558c11ba155f096a823bc265208fa818fc23dc046208c104568354c09b200b90bfe8237406ae031b018f80c541ada08ef047c823ec164e0b5d0242c3c4408a3137706bf4012600060a4f04fc8232c11ce08c10456827641522042509a6835ec18220d5302728237400920fe28208c23cc010a08c50048823dc05a600030527827e4119608e70460822b413b20a91020881514269a0d7b02b2807541aa604e5042383f8a082308cb047382304115a09d905488154c11da08f30042823140122008d0019823dc11e2023101dc81044154a0547001a41046162a02d300018293c0ad2056500ea81b2c10e2019d05fb8069408070e6f046e40ee602f202b982a48159203ab02ad02b4815940b3601c580ae823aa006b08cb047382304115a09d9054882aa4155608f104768286c11ee08f300198021401220231013d823141f2e045106088354c09ca08dd002480714055a003501e680c542e6a137d061380ae42a5202d302b080aac11ea059b0132823aa006b08dd0024800d411e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a1006280ac4119608e701e281ad4165606af037281cfc11de10b3011d85cf4210e08ed0475816541562101b035c8543407db03ed01fd41ae603ea008d015241abe11f20b2b03b281abc227208ea835ac293411ba13fb05c641abe03ce08f9037181d9416ba08cb0460822b411ce0ef1059584ad418ca08c505d0844aa0d3308ad04558230405a6115d0351823a41d920693035381a6c11f2076505ae8068402a202b104658239c29e6069904758421c03ce08ef037181a7411c6142b01e2823741de20b2b080581cfc256a0ac90632835ac08be08c4834ec11c408ca13ba834cc53cc115a08ab046080b4c22ba06a3047483b240d26069b047c81d9400ea08cb047381a6408e20465023b84eec2a1a) (ReplayFast.packedGroup 1 0x649846b814241c2e150d032481abe11d61087047740fee0d320b170456822ac118202d308ae81a8c11d20ec9034981a9c0d3606a5047c81d9416ba))))
def a8 : List (Nat × Nat) := [(1,0x3c41c20dd06483141820b905b01e40e20360148064022005), (13,0xfd07083601920c405b02600f20360108044010005), (26,0x1f00e607003601ac0ce064831c1820b6047022008c0360148084022005), (36,0x1f00f107403801b00c906082d814009904401c40880360148084022005), (59,0x2980dd06a033016c06c028013406c005), (62,0x5301fa0e106c03401980c105b02800d8060028013406c005), (133,0x11804c01840aa0350148080032008), (140,0x6482d815e08802080e406c019), (150,0x14007083541920c005b02440e204101c00d804001f), (152,0x30416c08804000d8022009), (181,0x5201900b603c81c40a004d01b0064010005), (183,0xc6e0da06102e808401f), (226,0x1980b6024811406c005), (230,0x29c10007883bc1b00d006702d815e0a0028011806c00e), (234,0x1e20e806c032418c0b6044011406c005), (247,0x3c01c20dd05b01e40e206802200d806002400c8044010005), (289,0x7e83841b00d006082d8140079030013406c03500c8030010005), (293,0x7f83f41d00b60308164092036), (313,0x78037419807d03c81c40d0050026811006000c), (348,0x7403601920c4044021c090047), (361,0x15fc16c036), (368,0x7083601a00c906082d815e0a004882000e205002080d804000e), (383,0x6482d816008802080e406c019), (387,0xe106d03401920c105b02bc1400910380130082036), (399,0x1f00f106082e416c0a80500264100068030815c08003601800a4048008), (400,0x15502820f1074832411406802800e00600290100044014008), (462,0xb6058824406c028), (476,0xe806c0324188088043815c09e047), (477,0x32416c09102080e406c019), (481,0x7083601aa0d005b027812208103e01c4082036), (483,0x2c00e006e034019a0b605802440fe058028013c06c020), (495,0x1920c505b0214098036), (498,0x554064831416c08a02600d8014004), (502,0x68033c1600a004f8244118010), (509,0x8883e41e20e905b02440fe07c030810406c029), (513,0x2500b605a02a00f204901b00c0052008), (520,0x7c03c41d00e006c03241880c105b02200e20360148084022005), (552,0x3fc1fa0f407603541820bf05e024811407c), (569,0x1920c505b00d802200d), (578,0xff07e83d01e20ec06a83041780a004902280f8040), (591,0x2c00e005b01f40b0050026810406c011), (623,0x3e01e20e0064830416c0a80500264110080034015c06c0290120084022008), (636,0x1820b605080d8042011), (639,0x4441fe0f0070033416c0a104881f00d005802800d8052008), (656,0x22210006402d81600a805001a00a004001b00c0032008), (660,0x8883801b00d706a830016c08804381fc0a004f02480d8052020), (674,0x3f41c20d8066832416c06001b0084032011), (682,0x2600f205502200e004802000c8030010005), (689,0x1fa0e106c031016c05401b006402a005), (690,0x2e014c07803300f2071036014009e04d022004401e00c), (692,0x1fe0cd05b028412207c0308164092036), (693,0xe105e02d8140071037813c080036), (711,0xa004001f20d506682d80f807103080d8052020), (723,0x14007e82f416c07103080d8052020), (724,0x1fa0f907a82d806c034), (782,0x3f81e00ed073033815e0a604701c409e02e), (796,0x4441fe0f9066830016c07c03881840b005502800d8052020), (799,0x2900fd06803341900b604601a00c2058027812406c008), (804,0x5202000fd07a03981c80dd06d03201840c105f82d814409204501f00d006102480d805c008), (844,0x8883e41e20e905b028412207f03e018406c029), (846,0xfd07883981c80d506103041440a1049024411407c), (855,0x2900d4066032016c068030812406c008), (858,0x12805b02d015006802080d8052008), (860,0x16007002000c205c02c0124082011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30302a7853b419a209d904fc856a4005a08ed05098039c11de14450033801841189006784ec827e4288a0a0f0033813b401960121004a4039e0b120af3057a83f840c6a14c108c88034e11e200cd80b482f8a019709f904ec80c0c288a004b0023840a4023e061907ac40266116a01f90520822ac118202d308ae822b41e9a09fb053f80f7411e600cb046a8033411c60b1505838460427ea08d7024380be405fa15d9001683fcc142614ed0668827641436015d0a5a8510c019200610507833c4118a00950073813b401320121046e8047c081a102908a48186424e100cd80658235407ba08f3053f822d403f20a4104558230405a6115d045683d34019a0b15058581b3c0d9a06c9046b8034c1e7215c907ee80df421e20111008984fec1cb20115017180b9c118a0d57030d8436411f608ed0477823e414ce14528069c235c11aa08f3045a827ec03f208ab046080b4c22ba08ad07a68023c027a0eb10aec858c4018a01550878800b405c600d3086d8516a027b08f3045a8023c010608c5098e823bc11ae0895046a829fc03f208ab046080b4c22ba08ad07a68044c27f60e59008a804f40282061b086c81c6c279608f9044f823b427ce128f00dac08ac11e100cd80658235407ba08f300db829fc116a09fb00fc82bbc15e20a4104558230405a6115d045683d34119608e708c084fd40106008f017c80bf4060603050aec82314005a06b508288050c1cb201150b788431411de015b00da82edc0536022b047883b641ede14dd04f8823b419a2058903298152c22e900cb81ee823cc036e0a7f045a827ec03f20af3057a82904115608c1016984574115a0f4d04658239c16220b0d05828460427ea08e3046b8020c011e02f9018284afc1fe608c50016823b429da0cd10a8482f540b1209d90b79805742b7213f705db8298c1e0e0047006680324019608ef0926818d4189a060d02798564a07bb08ab046080b4c22ba08ad045a83d3407ba0b11058684604011a08e281eec06dc14fe08b504fd807e4148208ab046080b4c22ba08ad07a68235407ba08e3058a82c1c230213f5046b813e4010a02f9017e80c0c060a030b0aec84afc1fe608c50016813b411da14ed066885bc413b20a1b00ae852d428860bb70064833c401ce08dd0206840a429c2174d04498161c0a8202ab0448845d207bb08d500db822d413f601f90520822ac118202d308ae822b41e9a008d0795846042c5602b1006282c540d9a0895036482274210e06b507ee8319411de0113072c80a5e217a08c480dbc22d403f20af1057a82904115608c1016984574115a0f4d014b8238c036e0265012e8023411f208ef08c082c440d9a08d507ee8387427f501b7814b8238c148208ab046080b4c22ba08ad045a83d3407ba04ef02cc82c4425ca01b682ccc22d403f208ab046080b4c22ba08ad07a68235427f606b50aec80314034a10d1044a859fa036f08c5027780a5c11c603dd046e8298c11e601af00db829fc116a09fb00fc82904115608c1016984574115a0f4d058882c14230213f509628235c011e02f90180816640c3212bf07f981a3418a608ed0a768334423960dcb0b8e823dc029614e70814413be052e08e301ee8237414c608f300d7806dc14fe08b504fd807e4148208ab046080b4c22ba08ad07a6813bc230213f500418023c05f202fd018080c0c118a002d030f8145411aa0b05046b84afc1fe608ed0a7683344193a171d0783823c4205200cb05f18220c029505158471852140d6903dd847980a5c11c601b7045a807e415de0af1057a82904115608c1016984574115a0f4d01ee813bc230213f5004180bf4118a13250a428576420a20e590862823bc04de0fa5047c413be11e602970471806dc116a01f90520822ac118202d308ae822b41e9a0b11058581b3c0d9a089b046a8235c0d0a08690ae483f7421e20111017180b9c118a08fb0944823b207bb08f3014b8238c035e01b7045a807e4148208ab046080b4c22ba08ad07a680a6c16220b0b03678225411aa08d70b658064411da03030aff843c4118a02e30944823ea053708e3045a827ec03f208ab046080b4c22ba08ad07a68232c11ce118109fa84b140106008f017e823141f0a132505ce8186415220cd30a21821bc2bda1765089f40a5e035e0a7f045a827ec03f20a4104558230405a6115d045683d34162a0b0705868460427ea08d7046a813e405f202fd018185764005a0ff30a768334413b20a1b0a5a8510c0192006106788231401ce04ed046e81034205202970479818640c3e167e814bc06bc03f208c1016984574115608ad013280974052e08f90477849d4258901bb858682354162a08f5016a82bd414820b2704558230405a6115d0456822d41e9a08eb00dd80974256a08ef037181bc40dde08f7046e80f54048e0bec80ddc2c5411ea08eb053f822d413f60b0d046a80b54160e08d70520807d4115608c1016984574115a0f4d0174841c421a20ff1047b80a6c0dca06e3046e823bc14320f4300dd806e4276200ba8174c0be4060a0ff30afa85c6a053708ad04558230405a6115d045a82c5411ea0b07046b823ac0d3208fb053f82c3411aa02d5057a8290403ea0f4d01ee80f4c07aa107507c8823dc0e460725014d80be4037204ef07f88595c2e3605150aac80ba411da015d088b816fc29da046104788276c0022009d0462805fc2305029b858a823d407aa08f70475829fc161a08d5016a82c1c11ae0a41045a807d4115608c1016984574115a0f4d04658239c205e045507f980a6c118a14ed077383674226904ef858682354162a08f5016a82c1c11ae0b2704558230405a6115d045683d34018a06490758823bc09de1377077041a66078212ba8324c23ac115608c1016984574115a0f4d00dc801d404ba1217047a82c5418760c850842813bc118a08dd0042830f207f708ad04558230405a6115d0351823a41d920693035381a6c0d4a08f903b282d74034200c504658239c162e069901fd8238c17e60b27078881c4409de073f073b83ac40c91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf3057a82314115608c1016984574115a0f4d04658239c0132011f05e5842240c6a102904778012c2889011f84ec80c0c02d2174d0a2182e740c3205270a9e4039e11c608b5027c82c1c11ae0b15004c807e4148200cb017c8025201970c67073e840dc05c6145a804ac238c116a04f905838235c11aa0a4104558230405a6115d045683d3405fa) (ReplayFast.packedGroup 1 0x47e05fa02f9052b82c1c11ae054f0a76833442b5208ed008f80ba411d5011f845a827e413b2))))
def a9 : List (Nat × Nat) := [(51,0xb883841820a004c821c0d006002a814009204001c80d805202100f0044010005), (74,0x171088038419a0b605882a0120068030014009804902000e406c021), (76,0x19a0b605882401000710340134092036), (101,0x5c01e00e106682d814008003881a00c005001b00c005e011), (102,0x14806403140d00570280124010005), (105,0x5201ac0c806282d80d005002480d8010005), (115,0x38419a0b605882a012008003881a00c004902000e406c021), (143,0xafc5540b883841820b805b02c41500a0048022810007103401840b8058028012406c02900c0044014008), (218,0x1ac0b602c8154092036), (221,0x2000fd066030416c0b10480184092036), (331,0x10007c83a01aa0b605a81e006c018), (372,0x2aa05c4198090038817009a04901800bc02200a), (509,0x4441f20f107482d812207f03e018406c029), (650,0x2500e106002d816809903400d8052008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa47028685a1c054a02a90478807cc03ce0285013c823ac2d0a077704718372c1faa015301d48055c00d6006d07c7853b419a2003d001b810bc0a9608ef08a78571422ae070301b780e820a1b08d7052380aec0a1a052787ea8238a0a1b030b046b8291c162e07770981814342d0a02d500f980bda0a1b0777046280924115608ad046080b4c22ba0e930159801b400d602bd015b8235c148e08eb00f3854d42dc214ed016a827cc13da0f8f0627846a4261e0a27027383a820a1708b504798230405a6115d0455822b40d4606a70474807d40492161e8270c2394119208cb047380a1404f2179080a6c286405660ea10bc6801aa022b0d6b05d282b1201bb0775047d8235c02aa00dd00638023c118202d308ae822ac115a0e9705278232c11ce08e306e5850ac16fa08dd047c8406c17620b5d080083bc411d6066b0477827ec09e604f9008a81384029a08c5051a83de41f1e14ed04ec854aa09f3071b05ef8531c1be904f384718044c09df08fb04718372c2bcd00d784628235c01ba00c500638023c118202d308ae822ac1ef216a70a76827cc13da00d70b8b828ac11c6002f8240800ba02e708ab04568230405a6115d06698232c11ce0a91047483a5c0c2e0c7b063c8231402e6156a8238c116411e608c1016984574115608ad075284ef411da1109046b41166118202d308ae822ac115a13bf07c185f1c277a08eb04768235c081706bf0b8240f06011e08c1016984574115608ad074b82374143208ef05688232c11ce0c1305f4802ec118a047b047984efc2c2e02b100d080f7413ee009d046b8142c175a122b047d81b5c07820b870140823b40b220f6f047440f76118a08ef046e8230405a6115d04558232c115a08e70a76833442f0a09d90023827e411d20ce705ce81884055a0c31097e8154c2be103b184568230411f20b2703b482d74076e08dd050c82b4405a6115d045581a8c11d203b10609802ec118a0477023e811ec08da08b50479837a403ea08ef0bc2808ec13de03d38a99839ca076f0ad1037283efc1592073e81d8c1a4c0d3608f905ae82b440ed20b27046582304115a08e705278291c116a08d702388385c1ad61131099981b6c176a0b3305d680e2e15ca0dc281bdc2354118202d308ae822ac115a0379047180c3c08ee047d045a8293c2f8d0379846a81ad41bf20103850c8040c149a00b88187c2fcc11c502f18474816540b1611f1045a408be11ae08f503bb8231409d6047d058381b5c0d4a08d50353822b4115608c10169845741e1a08e9076481ad41dc20509061d82c9411ba08cb054580a7c045e0a9b055083e6408b202a385c0823ba053f0a8b054e82a9c26820f9909d4408be11ea0777046b82c1c0dae04b3035381ad41d0d00c985af82e22013f0a4f04f280b4c05f217b900168284c118a08c108ae822ac115a09d30668823dc02c608ef030a840a402ba08eb09b9805a402ce018b05f9823e4076202fd047282324119608e709f6823b4019208f50892830ec0eee0b5f02c585b2411f60af7057e8313c1dc20bcb036985d6c294606a50b5a818d405e20bdf0811852d411e606f9004f80204076e13828064c22ac115a08c10169845742de20a130527829a4118a09d306688286c061602fd047282324119608e7016a829f419e2139d0064852d42a120bd50a04823cc1f321279004080f4c083a08f109c48335c045e151b08f5832ba03170a1b04ec80bf405f208c1016984574115608ad052082bd415e60b13058a82c1c161a08b5047a8235c03f209f9016a84fb4277a002d0a5a823b40192018909fb83364288a08eb00b4823bc17960645014f40626118202d308ae822ac115a09d306688011c2eda08ee8054c22ac14ae08c1016984574115a0f4d00fc80b542b92008f0030823cc010a08c50aec8023411c604ed0040829e4119600a9017e80be4005a09ef06688596429da09d90b788284c27ee0cd90a22823ac0312018b00b3805a411de0143046e839bc11ee0299057a82bcc162a0b0707fc8235c0c8a00c9014fc23e414fa139a814cc238c13de03b104558239411920bf3047c829f407a60a69067882894019208d70a588360c096a04b302868029c11f602e50a5584544171d01438477823ac118a08e30276823cc05aa03b101b480c2c11ca08c905918102c2052061502fe823dc11e203d50086805e411da011d078183b7c11f616b509ba809f422da15bd01cd80aac0dea0a8701ba80b742161011d857a82bcc15de0bcb02e281302011f008f027c8238a00c308ab046080b4c22ba08ad07a6807e405f20a570016827bc29da09d9016a85764015215c9017e80a6400ce008306098047400c2011b04718237427ee08f70591823ac0ef200950b514019e115608c1016984574115a0f4d017c800b413de14ed04ec833442bb202fd04628019c1cb205150bb28186c2052040b02068511411dd00678462822ac118202d308ae822b41e9a02f90016827bc29da09d9066885764015215c9050980bf4028600670276823bc0c1a142d081484fdc19b2040b0475805a411ba0095031a839bc11ee07790b7d82f4415fe0afd014dc44842ba1029984558230405a6115d0a7682764115a0cd1052b83d3403f202d50ae485764119608e7004280a7c0532008d01518231411c604ed008f8424c11f20a7d00db82e740c32018b0af68510a036f008d047180214118a08ab046080b4c22ba08ad07a6823542bb204ed015180a64053e0303017e80be40322019300a0853b419a209f9050d852d41ffa01670016829e411de01b70306823740457040b0814406de11f208d5047180e2c05fa08ab0472823241cde0a69047b833c406f2037b03bc83a1c0192030f052d83fb2028302fd017c827dc13e20bd2809ec235405aa08c5018280bf403f20a5704558230405a6115d045683d34119608e7047585c6c242e015d04778334c0c1a04070090837fc20b208dd0737823da02430303017c83d3417420b9d0b3f4047e118a08ab045a807e4118202d308ae822b41e9a08d50aec813b4023d) (ReplayFast.packedGroup 3 0xbab04eb023b8185411ba071b05f983b720583017b0556823bc03ce0265015280acc0b3207770456822ac118202d308ae83b24119608e70779801b4082a09ed002a823c40bf605d502dd80b041786050d874682bec1d5902c18456822ac03ce0265015280af4118202d308ae83b242e9e02c102cc81ddc162a08cb047380b541d9a02d707e081bec0dfa08fb072780a042aae06d6816ac2314049208ab04568230405a6115d0749816540a1a0587015280acc057a006b003685b8405aa0bbb0b3181ddc11d605998471829342245058780f98079c2cc608ea8286c1654118a02490455822b4118202d308ae83a4c29c606bf035d8235c11f6))
def a10 : List (Nat × Nat) := [(23,0x2200e106082840600200088038018008), (48,0x2e20e105b02a0140090038812408e036014809c02200c), (51,0x17107082d81500a004801a00c005002480d8060029013806002200c), (71,0xb605080d8042011), (79,0x5c41820b805b0280120078028012408a04001b00d405e02900c0044010005), (84,0x17105b02a0120071024811c06c029013805002200c), (100,0x4001e20cf06682c015e070), (107,0x4a41c20b6057028413007f03c81b80aa03801b00c0022008), (110,0x4a41fc0f907883a81cc0e106002d815c0a103700d8052011), (129,0x4a015006802080d4052008), (138,0x3f41f60f407303681840bc05c02d414409e04e0248114034), (142,0x6c835419e0cd06202f01700b50588250098034), (143,0x171070830416c0b1054028012008003881a00c205c02c012406c018), (144,0x2aa05c41840a204c824811408903401600a004d02480c002200a), (158,0x2e20e1066030416c0a805001c40b805802480d8030011), (160,0x5c4150090034014008e0300148044010007), (161,0x171070031016c0b5050021c0e206603201600a8050026012408e04001c80d8052018), (166,0x5540b082a013005801c00d40600290100064014008), (185,0x2520f907403841a00cf06682d810805502400d8052011), (196,0x1f20b805b028013203601a808402a005), (197,0x2e20f906082e016c0b1050026409203601a80a4010005), (219,0x17107e03841900b6054028012006c03401840a004901b00c0042011), (277,0x6c03541700b5050026410e018), (279,0x12807c83b81d80c105b02d010e07001b00b8042018), (332,0x2e20f905c02d81600a605002380e2066032018408003601a80c004e02400f007001e00c), (333,0x4001d80df06e03341880c105c02c01400920460228098040), (335,0x2fc1700b4053828814009e04e026410e018), (337,0xd405b02d0138095049021006c035), (352,0x7c83d01e20e006202d813009104282000fa07003081600a804f02681240700360148080032007), (362,0x1f20f1074038019e0c805b026012208003e81840b804901c00d8052020), (376,0x3c41a20cf06402d80fa06802c015406c008), (391,0x7e83e41700b60580280080036), (444,0x4a01fa0f905b02a0132085034010406c008), (445,0x4a02200fd07c82e016c0b0054026410a068030813c06c008), (453,0x1f40ee07603ac1940af), (472,0x2500f907883a41820bf05b02a014207c03400d8052008), (475,0x4001fa0f907602fc1780b5050824811407c), (480,0x9404001f20f207883b01d00e406a030417e0b805b02d01600a8050827012006801b00c0052011), (489,0x32015009003401600a004901800a40480200088038010007), (494,0x4442000f907883a01a80c105c02d816809e04e02400f005001b00c004802000c0044010006), (517,0x4001e20e806783341600af), (556,0x22010007883b01d00b605802400c20360180080022008), (568,0x22010007883b01d00b605802400a00360180080022008), (624,0x2d382d813c07f030817c074036), (631,0x14007f030016c0ae03c80e006c020), (633,0x14007f030016c0ae03c80d8052020), (636,0x2000fd07c83d01e20ea06c03081700b505101f00f0034), (645,0x7c83c41d20e005b024010005c01b00c0040019), (646,0x4001f20f106a832412208c04402140e0015), (659,0x14006002d80fa06101c00d8060020), (707,0xf107703a016c0910308144092036), (716,0xe006002d810007d03081600a004d01c00d8052020), (746,0x2f810007c83d01d00d506082d81680b004c824410007d0360170080036)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa7074b8231400020611047b815840a560a9102a082a94155608ed025182dec15ce08d706c1812d4096608fb00998538c26ea028d01df80e6a0a930a5304748230405a6115d0455822b40b5a05ab001483a5c0002002a8111c27ec14a608e900a88230405a6115d0455822b4118a0fa70111816b4044b05ab00144088e118a0153045682304119608e7047483074162202ff045580b4c22ba0fa70035801b413f60a5303548089402a2035d01d485bf41abe08f10646859dc00a614ed06688328c006e0541055281524155608dd04768302415b201db07f4810e411ee04a3046b820641c8614e3035e823ec26ea028d01df80d340746022301cd82a1c14b20a6b040b858ea070708ad04608232c11ce08e9060e81aa416220153015d80b4c22ba08ab06198166c0c2206090309817e41abe08c50479823c405fe008901ec80e0c191a0fb90668816960a8208ec81c1c2314115a08c104658239c183a02d308ae822ac116a174b0b4985a6202b308e9035482c4402b20153015d823dc118202d308ae822ac119608ad0473823bc233601bf02d58169411d60b5f036685bd41dfe06a70478820642a12080f0b318374c1f7208fb0476809f426ea14bd07088235a037f08e9052980e0c037e0151015d8230405a6115d045581b6c11d6145904fd807b404ba0f8306d9846f4284e14ed04f085c6a0db708e9035482c4414a6015900a880ea402a608c1016984574115608cb04568239c16be059b036683bfc0d4e08f1074b85f1c11da06cf0669827e4005201fd08be8374c18aa08fb06e58538c275906cf845682304119608e7060e83854206608dd0204c102428a906cd845682304119608e7060e80b4c22ba08ab046280bfc1f4e006b0b5385aba0d931033066941a9e0b360c1d035485bd42b721325053180c6c1e420cd3056d856c20b4b0383015d807b41b660841041f838cc28b10513847481aa411ee13ef0adc82304119608e7045682f54070606110619823ac0a2601090420838cc0a8f109b047c4144e118208cb0473822b417aa08e9035481844186608eb00f6827ec162215b9053184c94037e015900a880aec11ee02d308ae822ac00560f830a9385bf41abe05610a768334411e2052d04ef827740a820aab094584d4c11da04a3047c83ee415f60af70161c1dac27a5002b847b822d414a608c1016984574115608ad02d2816b40b3605910479823ac11da03d904fd80b0c0576015106da800a40056152705bd823c41f4e16f106688235c118a048b824585272058708f702d2823cc07b2059104768166c11d605ad045a8294c115a08c104658239c183a06a9058880b4c22ba08ab00ec8231405fe024d07d385ef42f4a02b1047c836d41c0a168d015382d742c2a08f10134823ec0506075306bf835840dd606ef0392836ac1b5e0c45046e85c3c0e9e051308394076627de01718839856e2020b08e3045a8294c115a08c104658239c11d20c1d035482c440c1e0c690638823ac11ba09fb05318000402a201b900a4841cc29ce01050b8a8589c186a074b047c82aac1abe13f109fc816b4251608f28000c22d411d208ad04608232c11ce0c1d0634823ac13f606a90169845741156000102d6816440052002b047683e9c003208c507b68235a000308e90307822d4115a08c104658239c183a02d308ae822ac1abe0561029582a4419a605410555823b4186a0fe902788000411890109845682304119608e70474830740d520b110471816ac2dfa0d5f047881a8c15220541055582a9411da01d900b88128c186a0af9056c8570c11ba0a5305318042402920f9b015d8099420260db5047c8231404631627047b405c611d206a9045682304119608e7060e816ac1abe0b11035182a440a8208ed00ec822ac05a6115d0669827f4155616fd04788238c149a00050307831a418120561046e84fec02e20f4b0b7f80aec11f2101306da8589c118900058471829340a8208ed00ec823c404f60aab02a381524115a08c104658239c183a06a9058880b4c22ba08ab047b8044c04620db5089180acc057602c301d7823e402920f4b05ff8585414ca0a5d046e83d940dde1069046285a64250a00050029823ec09de0dc50b5384e541b9e13750a7182eb414e2022301d1829bc14d615968351c22b4118208cb0473823a4183a08e3016984574115609d9056d814ac2aea0aad0714853b41d1a05610462823740c1e0613017f83bcc192a0153034dc29341e950649846080b4c22ba08ab0456822d42b6617c7046b8139e25fe08ec81c4c28ec0292038300f38099413fe15bb06f380a5e050a11508088c044427f60113014b40b0614760a37051883f0c029102bf8044853cc2a2a08c48061c23ac04ca0a8300f3822b4115608c10169845741d92153502cc80a9429da0cd303bb80ac4056602b5015e80e24058217bd055681924118a0ef30036827cc00aa08f1015f828dc14760ea1005f8030c09ce02d70335823bc187a0045046e81a661cc60fb28335c17ec2c4902bf846280ac405a608eb0456822ac1182115d076485ef4057e02b500f38232c11ce12870945823bc02be0415033582ee4029a0693846e8136e09b6068d8591840ea0cd70aad0b998364c11ba0adb0c0241926162a08ad04558230405a6115d07648232c11ce047705d08175413f6104d0018816540c6b0013047641756118208e704568232c17420477027581ddc162a0a83045580b4c22ba0ec9063184ab411da174f00bd83b34033202d700ad84a0411de08dd030a82fc42c4902c184758079c04ca02a501c480afc115608ad046080b4c22ba0a830a9a8334c29da059904658239c145e0a3105268293c148e0a5106ea84a1c116a08d700af823bc189202c1046282e842c8502c1845a82ab403ce0265015280af40566059903bb822b4115608c10169845741d9208cb047380b0411da0595064f81afc183e047705dd82f0c1de6006d035385b82058308ef00f380994054a0389015e816640eee0b150541822b4115608c10169845741d92174f01608601c0ba9) (ReplayFast.packedGroup 2 0x2398000823a40d5208e70465822b411820c1d00a8827ec0a9216fd04788357c1ca2054104628088c232a0239083d4000602a209fb02a48294c115a08c104658239c11d20c1d035480b4c22ba08ab000083e0c1fd208f304768182405150001847481aa411ce08cb045682304183a015104fd815242dfa08f106af8294c162203a90169845741156))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x118c8119c22ac115a08c101698457419a608cb047382a44000208e903548307402a209fb02a485bf411e20d5f05888054c118a0223017f83e9c04660237047980bbc11ed) (ReplayFast.packedGroup 0 0x25ac480409e204b38479823dc07b201088146c334c1f4e))))
def a11 : List (Nat × Nat) := [(0,0xa083c41aa0b6054824009a04802080d8040011), (2,0x3e01e20e006b03541920c706002d815209104382000c204d01b00a4040005), (21,0x7c03c41aa0d106482d815209002080d8050020), (97,0x1f20f1070033016c08003e81840b004901c00d8052020), (130,0x7c83c41aa0c005b02a412008002400d8050020), (132,0xf107003541800b60548244100061026812006c020), (136,0x10007c83a01aa0b602080e406c029), (172,0x14107c03c41a80b605482000c204802080d8040011), (184,0x140060026410007902080c0050020), (223,0x5041e20b6054824010007903081600aa04802080d8040011), (236,0x2800f8054826410007902080c0050020), (273,0x141078835416c0a904c016009a04802080d8040011), (274,0x2200f106883240a00300100044018008), (280,0x7e83c41aa0b605482640f0036), (281,0x141078835416c0a904c021009a04802080d8040011), (284,0xa083c41aa0cf05b02a409a04802080d8040011), (326,0x155028208a042011006a02400c804401800a), (331,0x1fc0fa07b03301900c205f021008803800a), (351,0x7c83541700b6054824410c085030810406c021), (352,0x1800800340104070029013008001a008), (353,0xfd07883b01c20d505e01e40ea035), (449,0x2820f106a833416c0a903c8120082036), (452,0x3f01c00c004001fc0fa066032018409a0490210104070030011008001a00a), (516,0x2680b404c825410a07902a810406a029), (581,0x35c1920af054826411c087), (601,0xf807883801aa0c005b02a412204d024010406c020), (602,0x8803c41aa0c005c82d81520a104c82440a004d024010406c0300100044018008), (621,0x1f20d506082d410a034), (627,0xf1074033416c0b005781c009c036), (649,0xa083e01e20d505b02a4132080030812008203601800a0040011), (675,0xbe03f016c079030813406c035), (676,0x8803c41aa0d105b02a409004101b008002200c), (722,0x1920c705b021c09c036), (746,0xbe05201f20f106082d813209104602000fa05c02c014009a04901b00a4020007), (794,0x19c0b601b004401e007), (804,0x2200f1074033416c0b004801c00c204901b00c0040008), (821,0x17c08003e41d00d706a82e010007d03c01b00b803c), (838,0x3e41aa0c105c02d410a034), (841,0x3e41aa0c105b021406c034), (844,0xbe03e41820b5054825010007d0360170078034), (845,0x50018008002080d4052020), (849,0xe806a83401800b605802a4122085040012006c020), (851,0x55409a03c419a0c906102a414409904902280f2055024010405000a), (868,0x155019a0c906102a41440940490228014004), (870,0x2300cd06482d81600a904c01e40b005502080d8040011), (871,0x9a03341920b6054826410a07902a810406c029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8462823c4116a08f300fa823ac04a608ab046080b4c22ba08ad07a68232c11ce0625060e8156c0a7604a90763800a429da0cd30500828dc191a0adb088e8555401de0e8d0259c23742e6a08f88254c231411e602b1003a80d4c054e0bc10036823ec042e03490168823d416be0b1106e940dbe07b20253030885bd40c2a041b05ea83da415221371015880d4c02a201a101538076405ae02888147c0f6404a602d902ae81c5c0c4a16f5020d82f541ed20a9109b880ac406a601a1015380a2623be034880edc061c11d60253045a8294c115608c1016984574115a0f4d02ee818340bee060b0462823c4022e01db016c80a24051e01f900c980644259a017f003a853b406d709e7003540a3e11d6060d0462817dc11e20c2d047681624022e060b02ee8094c14a608ab046080b4c22ba08ad07a68232c11ce08f505af82c442c36146b05488334c11f609f909ba80efc0692035501d980d4c00da006b08c58279c032a021500c08492c29c606bf06e580e6a051308c5008b823c4116a0a53046080b4c22ba08ab04568068c06be01a1064683d3c29da08ed07638162403f208f505af82c4428d608fb09ba80efc069101db84628045c11e208eb045a8294c118202d308ae822ac006e01db00d180684191a0ec70a76400de118a01170478823ac115608c1016984574115a0f4d04728232403f201e100fd823d411da0b5f0588839042dee06d1036a8586c22fa0e45047d80f6c29c60cd3046b813bc1b9608f909ba8384402a603a901ae80e84069202890147801ac069a0a8701b780dac059602c5001b8455203b708c504558230405a6115d0456822d41e9a01db0a768323402fe007500c983d3c26fe02d104768235c11ea0453858584bfa03b708c504558230405a6115d0456822d41e9a0ec7003a8054400da006b0b708279c05a20199047a805e416be0b1102ce823b42dee0dd3097f813ba030f0253045a8294c115608c1016984574115a0f4d00f583ce405f2007500a880684047201db04628045c00da006b0b7080b4405ae02d9046a82c44060208ef00c3817dc11e20c8d0a768334402ba003b00cc8237402f20ad90476830840b2604d7072280cbe1eb608f880c3c094c116a0a5304558230405a6115d045683d341e7201a100f58076c00ea08c5008b801b400d601870b7040c0600da0f8d00ad853b404f709f500cc4076e116a0a5304558230405a6115d045683d341e7202f9011c8068402a201eb01298076c11de10eb00ad80b5c033208d50adc85e1413b6017f03a5823c403b2060301ec823ca03b708b50529822ac118202d308ae822b41e9a0f3900d0801d404f6060d00c3c0b5c05b208f3046a80f64116a0a5304558230405a6115d045683d341e7202f9011c82c4403420151003a807ac267601db0477809ec05ae018704628185403b10187845a8294c115608c1016984574115a0f4d079c80be4047202b10129807ac1d7e08f905ae80f64267608ef0152809a402a217ad008b85854030e062502ef842e2030f025301ec822d414a608ab046080b4c22ba08ad07a683ce405620dd1003a80be4047217ad008b82ff4142a006b00f583afc11f201510b0a80684267608ef013d80b1405a202a501348232c11ce021902e080c0413a6015d001d83344033208dd0217815442f32114f047d8061c050214ae8180c22d414a608ab046080b4c22ba08ad07a683ce405f2023905ae823bc0342015100f5853b419a609f5020a80664035e015f02db8174c201a06ef03b6841cc11b9027b80f58094c115608c1016984574115a0f4d07da8064c29da017f04fa823c40bfa08c5008b801b204730fdf047a4076e116a0a5300f580f64115608c1016984574115a0f4d099d823bc1e7202b1012983afc11f20b11011c823140bfa08f106da82f0403b50239845a8294c115608c1016984574115a0f4d079c80ac403d60ebf047c82d7407b20dd100d08054400ea09fb0bd68045c20ee006b0b7080b441ba606d50a50823ec09de02810119c1afc11d90057846080b4c22ba08ab04568156c0c1e061103048184c0bf2055702ae823dc118a08f304788412c07b20089011c82c44046600570158822d414a617bc811cc23cc03ce08c50044823dc07b208ab04568230405a6115d08258045c11ea02d1052a829fc29960f17017d80c2c17fa021706e84015e161e08c504798022407b208ab04568230405a6115d08258045c119608e7060e808cc056602bb05fe801ac00aa00570a768334426f2015d001d8235c11ba0a49011b83d6c029204ef047c8290c16ba06ef06bf8374c216606450a6d408de10d610ec8119c23cc03ce15c705e08404c11f201db847d8014e2c4208ec8002c22d4161e08c5046582304115a08e7047481aa40b5600050044853bc11e606090b3d4001611d206a904738232c116a08ad046082ee40b5616fd04788357c161e08c5017f8054c05a6115d045582394119201db0619815842bf2052b029682a4419a60541055282aac200a09fd047680ff4149a0e93050d82c0415f20aaf0671812a4006e003b028c84e2411ba0c09047b808dc2d3200530002823cc01660467066b832bc198a0cb50660832dc1972091f0490808cc0f0203d706d2408ce11ee08f1035480d7406020349071580cbc150a13750765823ec282a075d083340016115a08c104738232c17720aab0604823dc149a05410476827f407b216ff00028088e1fb608f880edc22b4118208e7046582ee4161e08c5017f8054c057602d308ae822ac0c1e06090309823dc11e6169901ec801541ba20cd1013d81692000308e90000818440c2602228000c000411d206a9045682304119608e7060e8054413f6054906af82c4405a6115d0455815840a560a91055282aac046601db074b8128c186a0af90272813c4238e04b280edc22b4115608c101698457413f608e900a8815240d5208cb0473830740ac2052b02968334c046616f305888357c15220aab07b282374051a0aa9011c823b403b6000105298338c081e1737022983e5c0969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c5008b803bc0c1e07150387809fc0562007500d080a9c191a006d0035853b4042a09e70ae0409fe118a0117045a823cc03ea03d904758294c115608c1016984574115a0f4d07a783b1c0052137f073984b3411da14ed0669828ec11ae0c8d029882c140566015300d183194054e0bc100a48053c03260647013f823ec2d16013b0168839fc25d1) (ReplayFast.packedGroup 1 0x42b02b1003a80a9c0432006c8077c22d411e601f501ec823ac04a60a5304558230405a6115d045683d34119608e7047880a3c06de))))
def a12 : List (Nat × Nat) := [(0,0x5041e20d505b02a409a04802080d8040011), (2,0x5041e20d505b02a413004d024010406c010), (27,0x1f00e807083701ac0d505b02a413007902c014409804902080d8040011), (41,0xff07e83c41d00d005b02c009c036), (43,0xd906a832416c0a90268124082036), (119,0xe006c83581aa0b605482400f204c024810406c020), (195,0x1b20c805b02400f204d024810406c020), (237,0x7083641aa0c805b02a4120079024810406c020), (266,0x111070035c13008003081600ae05001c0080032008), (273,0x7883b01c20d505b02d40f8036), (281,0x1e20ef05b02bc09c036), (283,0xe8064830416a0b00548220092041), (284,0x17007802d80f204d024810406c030), (317,0x14806401600a0049022005c010007), (324,0x2f014807c0320100079034017c0b00570280124070008), (384,0x155029011806402600b005502801340920380100064014008), (407,0x2800fc06002d80f204101c00d8060020), (437,0x11804c016008a0380100064010005), (553,0x1e20e8067833415e070), (601,0x13407e02d816807901c00d8048014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b109d78145c1605028385588168c0b5a08f301ec8094c118202d308ae822ac119608ad047381af40d760d91046b823b403ba17d50478817f40b82070504628412c022e0589094f85d2c154205ed014180a9c0b8f02b3015e816de02d2006c82c4c077413f2001907688554400ea01a100b4c5b8400d50107800381c5c0aba02d90077822b4118208e7046582ee411d60ab1047a8168c16be02150548816b4115602d308ae8334c00aa08f301ec8094c0d8e010703af81d4c11f2016900fa8146c2dea05fd07ad823c40576035d00d481546054e0349010984ed20a3708ab046080b4c22ba08ad07a68299c118a011707bd8325c02a601a90176c5b8400d9016984568230411ce08cb05dc82ac40b5a0b0f047980f6404a602d308ae822ac2eba03f90476807742faa08f102fe823142096011707bd8054c03520113803685b841d29010784758168c156208ad04608239c11960bb9047980f6405a608fb02268044c2eba10650083823b405da08d68089c23ec115a08c104738232c177208eb0558816b411e603d904fc805a40225044d8587804bc1b960133079a405a611e601f504558230405a6115d045683d3411ce08cb05dc82ac40b5a0b0f04078147427c60f3308268231411da02b103b84044e11e601f504558230405a6115d045683d3407b208eb0a448555402d2019100d482ffc299e00098b7a82312000f08ab04568230405a6115d0475803bc11ce08cb05dc823d416be05a3010a8334c15220ab105878015411e603d9012985a142cc60dd3038a8538c11f6000700048044c05ae010704098203c03ea14890aaa805a4032202bd00d485e5409dd010784568230411ce08cb05dc82ac40b4605ad0587823cc05a6175d094f80fe420ca08ed01f4814742cda08d68003c03bc115a08c104738232c177208eb05588168c16be02150548816b4115602d308ae8334c020e08ad04608239c11960bb9058780b4c22ba08ab000383d34118a03f9022183762042b161b02e383da2020f08fb038a823ac01de0ab102d182d7c235e08ad04608239c11960bb905878015411e603d9012980b4c22ba08ab04e983344030214890aaa8191402d205cb02b982d44042a1073015d8041c089a08c502fe823c426ea027d05e08384403ea05a48226c054c143e09d90587800ec00d60ce30226827e41bb10215846e82b64165604c30954831ac29f1018185878146c0a3a16da802ac23ac04a608c1016984574115608cb04568239c0c1205dd0306817dc0c1608c50825808541562059f00c082c3c17720055016880b6411ea1685072282d7c0cfa077f047c841f417ea0cd30529800dc13f215a6802ac0854115a08c104738232c04a606090306817dc0c16018105dc823ac0b3e0ab104628045c115602d308ae8412c11e20551052a80f5c0b120a4505af82d8c11f202750036801ac00aa14ed06688279c0a56138e82c4c154407ae0a550129818240c1a05f7030580854030208eb02cf82ac4118a01170455822b4118202d308ae8412c119608e7083e8411c235e0a910669805a40b96052b02c481504032201a907ad8052411f20a43084541546042a08ad04608239c119602530304818340bee060b00c082ee4161e08eb02cf8177415620ca504628045c115602d308ae8412c11e208f505af841f4208e11af05488334c02d205cb02ab816240aa205ad85248294c0b4b1065046b41626115608ad046080b4c22ba0cd304738232c177208c5077a8554c0ac30fb3046e4155e11ea08cb047380f3c07b603bf047c81b4c182a0daf047d41546118a01170455822b4118202d308ae8412c0a92015301ae806a400da0fd901a44152611ea08cb047383d6c029208f905218512a05cf0a4d04568230411ce08cb05dc82c3c11d60ab1016980f5c0a560541040c856dc20ca08ed046b82dfc05ce170882a0c0f5c11d61169047c8555402d201910181806a41ffd052d840783bd20a5708ad04608239c11960bb901698077c03f2175d0476409d607ae02fb00a9831741dea0f5a80c0c23ac0b3e0ab104628045c115608ad046080b4c22ba104b047882354149a02d70aeb809d4030214ed0669801540a62107d0b1f801b420ae0b5f004e8054c11f208f5046b83d6c2ce20481010dc327c11d9018184558230405a6115d0462822b420960117046a8293405ae04a904e9844fc2c7a0cd100638069400da0195010d806140302156d047680f5c077e03e7047a812d624de08fa8254c0a3c29da036f889f858f41731028f802a805fc04ff006d013bc068c03250275846a80b5c149a08c5008b822ac115a08c1016984574209608f1013a857fc0a0a01930b1e858b204eb08d5016b8293411d6059f046080b4c22ba08ab0456807e403c208f5047682c5c16be146b083e823ec19a6137501df855b2042b060d04628045c115608ad046080b4c22ba104b02fb823c40c1605dd0304823ac04a608cb0473822d401de0a53046a80b5c2baa0f4f04768162402ee01f9047a82d7c2c360a910669827e4227e163d08c58031c034a035700ca801b40302021b093780d24041b03bf047d405de14a6104b0aff84cba01df00ef03048076a01df08eb0129822d414a608ab046080b4c22ba08ad07a6823cc07b201f50077817e40bfa08c5008b80854043202b1003a8054403420c65015383e8c00da006b0323828542dc2020d050880b4405ae02d9047a82c44024609d306518334411ba042f056c8453c18420277026b83d6c04e901238475822ac118202d308ae85b8405a208f505af80b64059608f301ec831941422020d0153828540c8e0fa3008b822b429da0cd304fa82ad40a62041500cc82f2c295a08ed00bb845640ee2114b052e823ec20e6014f09808048c11ad02198462822d403ea08ab046080b4c22ba08ad07a683b1c26fe0e730a768235c13da0b050a668068c25b602d1016c8192411e902158462822d411e601f504558230405a6115d045683d340bc205e3010a83d3c1d8e137f0739823b429da08d70b78832341d0a02b3036182f0411f5) (ReplayFast.packedGroup 3 0xf0bb905878015411e603d9012980b4c22ba08ab047a82d7c0b46021505488334c0b5a0007016c815740d2a069f008381b4c050608fb01f483d3403ea05c1047680f9c241600c906e58174c2dea05fd0b338597c11e105d38479807d4115608c1016984574115a0f4d0669823ac16be03d904628045c056601910aa9806a411ba14cf02e5c5b1c25dd02b382998279c0ae2006b032380acc0d7105c1847980f6404a617d50b46823c4056602bd02fe80644118a051784f380fe6022e006a81f4c23ec29c608ad04608239c11960bb9047582ac40b4605ad05af82c3c11e602d30bae84a7c07f21065047681b1407d208d700ee82d4c16a2))
def a13 : List (Nat × Nat) := [(3,0x1b20d5066830816c0a9051024812208c04501e40e004c024810406c020), (4,0x16c07902080e406c018), (42,0x1c20d906a82d80f204c024810406c020), (119,0x3641aa0b605482400f204c024810406c020), (137,0x5540a404601900a104c01e40d006102c01400920380100064014008), (145,0x1600a405001c00d506402d80f2058028013009204101b00c004001900b8054010004), (180,0x155029011806402600d0058028012407002000c805c014008), (187,0x2aa04401900a804802280d00580280124082029010006402200a), (192,0x2020e80680304152091044021c082028), (262,0x1fc0b604081e4082036), (266,0xec06c83541a00cd054822010a04c), (268,0x44019a0c805b02a413009003c81840b004901c00d8060020), (269,0xd005b02bc140091046013806c010), (314,0x11907803841a009104602200fa07903881b00d004902080e0060020), (315,0x8c83200d0058028012408c008), (319,0x6402600d0058028012408c038010006402c008), (327,0x6402600d005802b81400920380100064010007), (345,0x7603801aa0d006682601180800308160098049022810407002000c8044010005), (371,0x1aa0d0064030016c0a9048821c0f207103401600ae04c02481040700360148080010005), (374,0x155029011806402600d0058028012407002000c8054014008), (439,0x1900a804c01a00b005002480e00600290100064010005), (508,0x11804c01e40b00410100064028008), (550,0xfe07702d815209104381fc08203f), (596,0x2aa032015009803401600ae05002480e00600290100064014008), (602,0x1e20e1067833418c0b604701f809c036), (651,0x23009803c816008a0410100064010005), (653,0x64030016c09804001f40f206802c014009204101b00c0040011), (661,0xcd05b02a41220870388144092036), (662,0xe106803041520910460220082029), (672,0xf006a83401900c005b02300f207103401600a004c02481040700360180080010005), (676,0x2800e1066830016c0b004001e40e004101c00d8060020), (680,0x1780b005201f00e006402000f206803081600ae05002480e0040005), (683,0x7a03b01c80dc06802d816008103c81c0082036), (688,0x3d01820b6054825006c034), (708,0xaa80c804c01a00c2058027812408203801800bc0400190088028010005), (722,0xd005b024411808804380d805c010), (726,0xd005b0244118088043810406c031), (731,0xaa814808c032013006802c01400920380100064014008), (736,0x7003641aa0c805b01fc0f2068028013c09204101b0080010005), (739,0x5540b0832013006802c01400920380100064014008), (741,0x2800f106a83341820b605a81fc08203e01c00d8060020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d708ca8237411f20eb108ea82faa000f08eb00048094c118202d308ae822ac119608ad04738015411e603d9010b818440bfa08f10077823d4000e08d5052683b2405ae031500fb807d403ba08b50b14823b417420b17023b8110c2b6e02a908228465411f2046b890882372062b08ad04558230405a6115d046a83b2411e608eb0b95823b40b16051d032380a94050702b5015e8580a01df021702fe823c40836061503088015411e603d904758002404a608c1016984574115608cb04568239c05a20a5500f9803bc1e9a0ec9045a8235403b20ba107b480aec06ba01a902a88334a01df00550479807cc05a2021702fe823c40836061101ec823ac001208c1016984574115608cb04568239c2e5608ed0141803bc17720f690548811ac19a5028384758085c0c2200550479807cc07b202d102fe823c42e5608ed018a8162c05060a67052a8185400120253046080b4c22ba08ab0465822b411ce08d50ab1823740a3a064702e28587c1f3604d9059182f240b9f180f05484147611d60b5f046080b4c22ba08ab0465822b411ce161b05488031419a5031581418015411e601f3052a80b44042e0615030880f6400120253046080b4c22ba08ab074184d7c062a16050adc40a0e00aa02170141823ec11e601f3052a80b440c2a03d904758002404a608f905b1819140a3a0315046a8410c2132058d85938433a062b021703088015411e601f301ec80b440bfa08f10b95823b414aa041b04758002404a608c1016984574115608cb04568239c01de0bb907b480c541562058d0669811dc0a81051d84758191416c6021703088015411e601f301ec80b440bfa08f10b95823b414aa000901298230405a6115d04558232c115a08e702c58586c15220cd30062803bc1772046b80e585d72018b02d3046a81784227e00c509b840c56042e041b04758232c118208ad0473803bc1ed20f3305484085e00aa08f301ec823ac00120253046080b4c22ba08ab0465822b411ce08c50825811ac116a0ab1010b8178c161e0bb9000380b4414aa01f302e380a940c8e02fb02f6814741ef611cd04368223c16be05a3094f8395c2322161b028c814cc15220e9d07f282b64062a08dc828ec23cc07b202a50323822d4115a08c104738232c17720ab10004823e416c6161502e7814741afe0ffb047d81db42d1a04ef0952823b20bdb015300d4816da05f702fb0181816da0a3b08f301ec80a940c8e08b504568230411ce08cb05dc82c3c15620009047c858540b9e0d7f07fd823ec0e2a168d0a43823b40a3a0c7e82e7c2314118202d308ae822ac115a161302e781bbc06aa0f69046e84dac00d505e3810b811ac116a08ab04568230405a6115d04628412c00aa08f301ec823ac00120253046a8293405ae16950ae78157c0aea02a50153812a40c8e08f102fd8178411ea1099084a85adc1cfa0e83052280e5411f217ab047d4178611aa08eb05588230405a6115d0455822b416be05a308c88586c0a660cd302efc5944032105758526823ac116a0ab101ec80024119608c104568239c03ee01f300ee823d411da0b5f029d8299c14c608f9046e819141bee12ef0b0d823ec09e614cf0548804bc254a06bf01f7804cc17ad055f80a9805542b99053b858b82934156201490625844941b9600c9028e8327a0a630715038b85a12055308eb047a82d7c116a0b17046a82ac405a6129f0adb846540a62173302ba823740af60bbf0ab14085e11d6046b045a82ac4115608ad046080b4c22ba08c508258015411e603d900048094c0ab6060f02fc814ec0abe15550478823e40bbe08d5052680b5c2d2a1563046e85ccc19a6113f0ab68031c00da0217015380aa403e60e47047a4177e11d6053b0235822d41562055b0aaa823e40aba055f03078015411e603d900048094c161e000701688295403e605df0444808dc26be08dc82efc29541562107f02e0c5c7c1885046b802a823cc11d6000901298294c03ea046b02ad8183c0bf2053b04788170401de000705588209405a2083b0aaa841fc11f105c18479807d414a608ab04568230405a6115d04628412c07b20009046a80b5c2baa16950aff80a9c0b8214ed0b1e855b40427021300ce4170603ea0a5306468031c21fa08250af9411ae00aa08f300fa8294c115608ad046080b4c22ba08c508258002404a6046b046a80b5c2d2a15ff0b0180644018e01550b1e801b40246006a8235c015411e601f50529822ac115a08c1016984574118a104b01ec823ac0012025304658239c01de0bb900038072c05a214ed0669814c42e660f69046e8105414c6006b064b80bec00ea01a3041880b9e279a02f28004c045c001101cb81f4823ec118202d308ae822ac115a09d3066883d3400aa08f30003807cc14aa02d10475803bc156208e7046582ee4161e03d901298072c118a05fd030a85bcc11e2172b0476816341dee180f02358117c0a8202e70adc84c9414c611b109bd8300c11f206470159c1d4c282d01cb81f4823ec118202d308ae822ac115a09d3066883d3400aa08f30003807cc05a200ef01ec823ac04a608cb04738072c0bfa0447047883ccc2e5608ec80e5c27e4115608c1016984574115a0f4d0479807cc14aa02d1047582ac407b205c7015280a9c0c8e05c100c88279c0566006b02d18163405f60075073e823b40396105282e0c07cc14aa02d101ec80c0c0346035f00d48328c11ba05c1083780bcc11f20a450b0a817762c260d7e82e0c295405a20b5f0418821140a36034707dd823e207d308c1016984574115608ad04e9833441e9a005504798001c03e60a550168823ac01de0ab101ec8094c0b8208ed02c680f9c050608c5008b80fa40a9605c70153846b405ca02b300c880c0c2e120831073e40ace14aa09e70159801ac148a0b5f017d831720ba701f301688041a07d308c5008b823cc03e60a55016880f6404a608f1031282f0410660845089940a0e11e601f3016880f642dea05fd030a823c4020f0bc101b3835b2000f08eb007782ac4115a08c104738232c000d) (ReplayFast.packedGroup 3 0x62b1375046b83fbc17210217847a823cc11aa0a4d0003823bc11d6000901298230405a6115d0455822b4118a055f0aea855c4042e08b50be6853b40aa20f4f018a823b20aa308b5058a82c2c18b208d7051d845fa062b08b5047a82d7c11aa0a4d00048152428d6077f047d80324055316d5046b4085e11ea08f30003823bc11d60009012982c5c0a62054903138322c0efe048102fa847b411f100ef8003823bc11d6025301ec807dc03e601f500ee823d4116a08ed05af814c415620b1700778188c0cfe120d0844403be116a0b17055882354149a0009046080b4c22ba08ab0465822b411ce162905d0811dc088612a50adb8411428ce))
def a14 : List (Nat × Nat) := [(3,0xd906a82d80f204c024810406c020), (4,0xb603c8104072036), (98,0x1e20dc06a832016c0a804381a00b005002601240700360180080010005), (119,0x1b20c805b02a00f2068030814409804902080d8040008), (131,0x7c038010007f03c81a00c20570280124070020), (229,0x1b20d506402d8152079026012408203801b0080022005), (265,0x290077034017c0b00570280124088008), (267,0xd9068032016c0a804c02000f2070034018009804902080d8040008), (321,0x5540b0832015006802c014009203801800a4014008), (340,0x2200b605702a012007f03400d80600290100044010007), (345,0x3fc1fa0f106e027813809204501e40ea035), (371,0x5c0290110078032010007103401600a00490180080022007), (381,0x5540b8832013006802c01400920380100064014008), (394,0x55407c035816c0ae054022810007f03c81a00aa03801b00a4014008), (500,0x1b20d506402d815207f03c813009204101b0080022005), (565,0x3f41aa0b805b021406c034), (654,0xf106e03541a00c805b02a00d0058028013009203801b00c0040008), (664,0x3e41e20d906682440f2070), (669,0xa003c41a00cf06682d812208003801040780380148080032010), (680,0x5002200f105b02c412008002080e006c0300100064010007), (687,0xaa814105402600d005802480e00600290100064014008), (698,0x2800d505b01e40c205102601240820360148080032010), (710,0x7f83f41d80dc06081f00f2075), (736,0x1e20e006a83341920c0058026012208c0440130040010), (743,0x19e0cd06103041440990490244114084), (745,0x3e01c008003f81e40e206102b8124070020), (750,0x17807f83f41d80dc06a82f010007c03c81a00b0038), (751,0x6402a00d0058028012408803801800a4010005), (752,0x7883701aa0c805b02a012206802c014009804901c00d8060008), (758,0x5540a0832013006802c01400920380100064014008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e907a68167c156215090adc80c6c001208f9082b80594036213ef0138c41b4004e0fe480d8c23e4119608c104568239c07ae03d901ed80efc11ea1465047d405160012060304788183411de061904748187c0c36045d046080b4c22ba08ab0465822b411ce08d5076480514174201b10113823ac2c52059f047a83bb41c020d7301eb8235c1d6203570ac280d24068e08f909ba80c740c7602c68113c22b4115608c101698457411d208d507648056c044e019100ca8075c25d6017f0b35823b2044f08d5052680024118202d308ae822ac115a030300d2808e4227e031480d8c230411ce08ad04658186408ba061b030f8183411de0603047880514174208d50526822ac05a6115d047483b24001202270475847bc02b610eb00f5827ec11f2030300d280704047206b5005c844fc0ed60b5d0595828e419a601b106f9809c4234e03eb85a181cfa044f08c10473822b411960619022e8186c0c3e060d04778180c11e2014505d082354149a08ab01698457411d20ec900048239411920ab102cf818242c0a051100d280d7c03420227035a802e41d6215cb0bcd844fc242a0a39050e8235c2a9e0cd3058484a0c1be6102d01ff823b400fe007901f584e2419ae0caf0662832d419820cb7065c8247c1242060b01eb843920c1708e9047a82d7c03a20781090641826115a08ab046080b4c22ba08e9046a83b24004e01f5006340516115a08ab046080b4c22ba08e9046a83b24001208b50122823ac0b4201a501ab8144403f201e100fa823d4028a08dd00e880f3c077e145a82d0c22ac118202d308ae823a411aa08ad076480024116a02450475829340d6a00b9075882dd42f36113f051c82884146e08d70a768334c13de0ab50202818242c06019502d0807e40a6e08f5082b8364c16be08f90b03845120c1308b501af80684005a01f900f0823d411da0b5f00e881e041d5d0245852784f8421d601a50b2e4051e11de0245047a823cc0c32045d030d8180c11e20145046e8136416460b1503bf81804001208d50527822b4115608c10169845741d920b5f02ce8031c16f20e9900a38366c03a20bc901ab859120c0308e303bf80cee162a0bf680a2c2354149e08ad04558230405a6115d0764823cc1cde010d018d8069406ae0bed087581444069608eb02d0807840676033304768516c11f61289076280f3c0c5a063d070c8238a004708f50475823a4001208c1016984574115608cb04568239c17aa0b110a84856e4264a0a63018d80514004608b509f0843ac03d611ef00d384f9411f20f2101df853b411f6001302fcc496411d900238a84856e406360a630992823d4162208c104658239c115a0bd50475823a4001202d308ae822ac0b5e05f90875807ac23de002301af8069c27ca08f901a583c8407b603bf072282d74066614ed0669848c411f6069f04ed82ab40d760f2306d7817fe297605fb8a87852420bf315090adc82304119608e7045682f5411d2015b016984574115613d7095684c84140208ed06698075c2de60047082740516118202d308ae822ac115a0a2d00a28294c276e08b5018ac4c8419a500ef84608239c115a08cb05d082c5c0b5e08e9016984574115608d50526803bc255a0eeb0179c23b402ef0cd300eb859441d9900ef8875807ac13f601a500d0847fc2c8900c7846a8293411de08e90129823cc001208c1016984574115608cb04568239c018e01770077823d4030e0ab102988085c08ba0ba109eb859842de21196810bc2354118202d308ae822ac118a15690ab88074411b900c7846a8293411d20253047980024118202d308ae822ac119608ad047380f3c07ae03bf047c823d411f6063b02ce8499411ae0eb1006380694042e08c5003683e342ad214ed046e827d41656019506aa8512a042f08e904798230405a6115d04558232c115a08e703018117411e216290a2d807840a2100ef846a823a411e6005504778091411d60009046080b4c22ba08ab0465822b411ce0177047a803bc0b3a02170301811740c3608f10b1481444034a035f00e881ad202ef08d50526823a411de0245047980024118202d308ae822ac062a08c50ab4855c40abe08dd00bb80744111e0f7b012bc406c11f101d185af8322c068e08f9018e81dac2031017784558230405a6115d018a8002411aa0a4d047780914118a15d50474823cc115a01d102fc807e402ee083308214074611aa0a4d018a8231404ae08ef0ab482374118202d308ae80024115615d704798232c115a08e7045a82ac40b3e01d1082180bcc239a0481059183bd4148a08f905e1818ec1f4a02f583b785a9200ab005500efc182411d101d18479822d40b3e0ab1018a8231404ae08d5052680024118202d308ae822ac115a01d1030b8180411d208f102af8077c2cee08ed006383ac41c9208d700a481204193d01d1846a82934062a08c5012b855a411ba08b50558823cc001208c1016984574115601d102ff823a42ae2055f00ef8322c068e08ed047c80c7416c6063b059581cfc1afe067d03b783b6c09dd01d1846a82934118202d308ae80024115608c50aeb823cc11e2167700638054c06aa00b9072480d24068e0a3900a484dd4062602f502408074428b50315847982354149a0009046582304115a08e7030c818340c06045d030d8187c11d208ef018a817e4116a0ab102cf82e84174e0ef507768410c28ce08d700ef823b428b603f108e9417e611aa0a4d00048440403f208f90821842640beb0b63031d8178e164e076f087f40c5611e208e9046a80024118202d308ae822ac119608ad0473858a403f21441028884dd4034a17d9047d81ad41d620b1500aac438411ad00ef8475803bc11e605a1046a8001c11de0009046080b4c22ba08ab0465822b411ce08f5010b8180c08ba061b0b148078411da031500aa857941d620ba102e2c50fc11ad03158476823d411e608d5052680024062a0b15058583d6c17fe08d700978516a062b08f505af82354149a0009046080b4c22ba08ab04568152428d6077f047d803240629) (ReplayFast.packedGroup 3 0x3b08d7034f836bc03ae0ebd01af8069c06960f210199853b419a609db000e82ab40bfd039d816b80e740c11000f80048180c11e2060d04778187c0c36061900a2854242b72132505318003a0c1302d1016c823d40b3f05af07224003e063608e900ad8230405a6115d04558232c115a08e701a380d6c06be0f210a768334c02fe158707de82ab4032a08f5000784f5a07ff0b0f0a84856e4118208cb0473822b417aa00090478823bc11d202d308ae822ac1d6a0f4d01ff806c427d2031481ffc294c2b72031b01e7845ac27de106d01af8009c0a210315858782304119608e7045682f541d6a0a53045580b4c22ba))
def a15 : List (Nat × Nat) := [(7,0x3841b20b604c82441000790340134082036), (14,0x2aa04001fe0fd07c03c41de0e907083381900c205b02d015c0a9051028012208a04401f80f207403401600ae055027813409203c01c00d806a00a), (17,0x1f00e1066032016c0a905002640f207003401600ae05502080d8042008), (42,0xe106c835416c079026010406c020), (99,0xd906a03341900b605401e40d006002080d8040008), (119,0xf1070832016c0a8050026412206802c015409a04101c00d8040008), (162,0xe106c82d815009903c81a0082036), (163,0x1b20d4066830416c0a804c81e40e0068030012406c011), (170,0x1fe0e106082d816a0b0050026406c02e), (187,0x15501900a804502100d0058027813409203801800a4014008), (216,0x1c20cd05b02c014008103e01e4082036), (232,0x5e01f00f1070833416c0b504001e40d005802a8124070036), (239,0x1c20d906a82d8090036), (267,0x1f00f1070833416c0a804c02000f206802c015409203801b00c0040008), (275,0x70832016c0a8050024411007903401600ae055026810406c010), (290,0xaa80c805402400d005802a81340920380148044014008), (299,0x3e41c20cd05b02d40f8036), (312,0x1f00c8060024410007903a01a00b0055024811008203801a80c0022008), (377,0x554067032016c0a804502100d0058026812407003601800a4014008), (378,0x7e83e01c20dc06a03401900c105002600c0058), (394,0xf807083341900b6054828013209103e01e40d005802a8130082036), (413,0x4001e20c105a8280132040), (462,0x7e838416c09103c81a4092036), (501,0x8003f41d80e506e031417807c), (511,0x7c03841ac0d4066832016c0a905002641220790340160082036), (719,0x3f41e20e807082c0122070), (720,0x2500f8070832016c0a804c82400f206802c0154082036), (738,0x67833416c0a0048822006c02e), (753,0x7e83b01c20dc06081f00f2075), (762,0x3f41c20cd06081f00f2075), (764,0xff07e83c41c20b605801c009c036), (765,0x2000ff07d03d819c0ae04782180fc00e), (768,0x78838416c0b50500264080036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fa81e5c2c9c118208ad09b983fec1ac21613096180ef411f500cf80a28051c149e08c1016984574115608ad074b800cc03fa08e9047a82c5411e6024f047282324119608e7047c80f34079605fd030a823c407ae036701ab80ecc06a6035f0a8c82dfc1daa10bb0b018064c11da14ed06688059c13d209e500be84494301e1371005f800b411f60081024885bc426ea027d08a8856f4074616b500678538c07b70ba9046b40f5e079a0d6d084e823ec1e0608dc81e5c051411e608f901e6823a411ea0b5f01278230405a6115d0455823bc04be01ff038a81c5c0c0e100d0478823b42c6e0387815e82f3203ff08f90479823bc04be031301e6823a416be08c1016984574115608cb04568239c19160fe501ab80d7c02c601650b488580c19a608ed05ea82ad415b6058b09b48399203fb08f5058a80514028e08f30127818440c0a06210477823c403c608f901e684ca42b1a08fb01b3844941d1608ec80f1c23d40b360b15046582304115a08e7059381db429420bf703548237406360bed01e680ef42a5a08fb03198192c1c35003380a28051c11e6024f00ff807f403ea01e30019823d411d208ed058a82d7c0c22060503108449411de08f1047d80ef426ea027d006084bec11f2076d0788836c41e1a16b506a980b4629c60b968060c23cc04fa03bd047a81aac018214a1047c85b5c06ce10f2805ac23cc04fa03bd058a8051c09ca0db1047c80c4c25f616d7005a805fe06ce0dfa80a3c4f4411a90145830c8183408ba061b04748003c11c6017f00f4823ac028a08f9018280b5c2a12014700fcc232c118208ad0473807e203d308cb0460822b411ce01eb00f48075c116a08f50137c23b4174212ac80a2c003c11c6045d046582304115a08e700a2807e6257208b480d3c2c4c1d690145822e8003c11c601c1030c823a4028a017f03068051e03f201f500a3405fe001e08e30301823c40c1a08ef030c823a40c3e061b022e8230405a6115d0455822b4034e08eb00bf82d8c0c760b2703b780514038208d50764809bc14820b13058a82c1c116a08f5046b81444060601a500fd8574c1d620be903a1823ec2e4a08dd090a84b0a04df08ad04558230405a6115d030c823a408ba000f04718186c0c3e060d04778180c11e201a700bf8070411aa0ec900a281dbc11d6109305fb8354c089208dd013783ad41169026f864d806940a21017f84758238c11d208c1016984574115608cb04568239c11f20313018283b2405ae150901688058c29da017f00c980c0c034a035f00fd85d5411f60f03013740c1611d608e30460822b411aa13db027282c3427de13a5086381e14076a0b5f02ce82bf4164a11e9077080b661c3208fa80d3c003c11c6060304788183411de061904748187c0c36045d046582304115a08e700ad8069c11f2002301688235427b60bd5027282c3427de13a5086380f2c0f0a03b505af8167415ee0b250770823ec1c4e0d8f025384bd4268902d1847c80c4c11c608e9046080b4c22ba08ab0465822b411ce0ec9016b854240322030300d280d7c2eaa08fb03b1807ec17ee026f846e82fa428fa0a4f0b14823d203f70a41058a8472411e901a7830c823a40c1a08ef00ad8003c11c6061f022e8230405a6115d0455822b4028a01c1046a83b240322030300d28069c034201fb052082c4c162a0b07045a823d42bbe08d709f0803440a9e14b50a76407ee115a08ab046080b4c22ba0619047481174001e08e300e0823541d92014503b78183411de109305fb8354c089208dd064d8392406360be9045a83c8414a20cd30990823d2038304e508504051611c602d1016b823d4214a08d48013c056c1f7a01910b86853b2004708ef047480b4c119608c104568239c11f2031301378008c14620a01051d827ec27ae08f5016880f2c235500238477823e404de031304748056c11c608c1016984574115608ad0ba384a1c0382002301e5823d40c0208dd0023853b419a60fbd016b80b64266e08d48011c0e1c060a08f9054183b74261208dd0adc8180405ae13f5047a4003e0c0608f10306823bc0c3208e9030f8186c118202d308ae822ac115a00090007822d41e9a002300a280b4405ae08f5046a856e4264a13ef018d8298c03f608eb00ad807ac13f6035b06fd823ec0eba002708bc823e206b7035b01af83c842c5a019880fdc298c063602d7046a80b4411ea0b11016c8294c001208c1016984574115617430ad281dac0eba14e3047c823ec21e6118f01ad80d8c11ae0f21097f853b411da01b18009847da028b00230007822d414a608ab046080b4c22ba08ad030c823a41e9a00090301823c40c1a08ef030f8186c028a15090adc84c9427de031b053180d1c06b6035d01af83c84029605110875853b419a601f900fd8078411d6017f055a823d411da0b5f00ca82c440a6e146b02b88372c0cd20eae8011c22ac118202d308ae822b40c3208e90007822d41e9a060304788183411de061f030d8117407ae03cf01ed80efc11ea08f9047d8009c028a0b1100d8823ac004601868013c23d4115608c1016984574115a08e9045a83d3405ae02d9046a850a4216e174304768235c11d6001d80eb85602001f060304788183411de061904748187c0c36045d00078009c073a001d01a5c0f3c11f1002780078187c0c36045d0301818340c3203ff00a240076118208e704568232c17420009016984574115602d1016b80b64073a08f5046a856e427de16850b31823e42cc21629018d8298c0eba14e30b788294c11f610f308c780d7406c608d700ec850fc004e11f504764003e118208e704568232c174200090301823c40c1a08ef030c823a40c36045d04758056c003a08f90a2c82a0c079e026f018980e34070e000f0615837ec05a202d9047d823d40eba033382d78367a003b08c10473822b411960ba100048180c11e2060d04778186411d2061f030d8117405a6115d045580e74028a000f0a8482c3c07ae03db01df856e4264a08f5047d80c6c14c605af05ae837dc1b7e0e4503698007411d9) (ReplayFast.packedGroup 2 0x8e705488276c028a08f301ea83a5c049e08e5046484dd40652060504748324c244201630672859a405ba02e30bb48501a034b0b1506d84033e006608c1016984574115608ad00a28051c1d2e0a4f04798093c11ea0b1505af807f411d200cf077c81db41e220db105fb8139411ba0be900d280d5c213a03cb047780c6c2d220347047680ef4224a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d500198051c049e08c1045680d1c0692031d018d80c64061a08dd096981364179201a500fe823ec1f2207570965407f6115608ad046080b4c22ba0cd304fc85bcc1196) (ReplayFast.packedGroup 0 0x2e38af4800b400f616f104f780b76295600a78053852c203fb0b6305938051411e6))))
def a16 : List (Nat × Nat) := [(7,0x3841b20b604c81e4082036), (14,0x19009002b815409e04d02480bc022008), (17,0x1f80e106a03301900b605002640f20580280134080036), (19,0x2aa05201a80cc06401d00d806802e01600aa050026812401800a), (25,0x36419a0c105b0280132079028810006c011), (83,0x43c14c06601b00b804e006), (90,0x3e01e20e006082d81520a004c81fc0f205702a810006c020), (96,0x3e01c00d0064830416c07f03c81c00d205702a80d8052020), (103,0x1b20cd06082d814009903c81c00d004c02000e006c011), (162,0x1c20d905b02640f2036), (163,0x1c00c105b026406c028), (191,0x16107c02000fe07903a015c0aa038), (210,0x1fa0f106082e0140040), (211,0x38419a0c10500244110010), (216,0x14e06701fc0dc0570278124022007), (224,0x3f41c20c10548280132040), (241,0x3f41f00cd064830416c0a004c81e40e006803081600aa04001b00c0052008), (244,0x2d81400990288134092036), (252,0x7083341820b6050026406c010), (253,0x17006082d816207d03c81a00a0036), (254,0x2f00fd07c036419a0c105b028013207c03c81c40d005502000e006c011), (255,0x3f01f00f1070035019a0c805b02640f206802c014009803801b00c0052008), (311,0x78830816c0a20500264124091045013806c010), (360,0xfe07c03c41de08003f81e40ec06802f016007c038), (364,0xda06082fc16c09c04902280fc036), (366,0x14c08e033013806c02e013807801e006), (369,0xaa817008803c014c09004502000e206803301840a004e01b00c005c0270088030014008), (386,0x3e01c20b605002640fa079026010006c028), (409,0x10007883a01c20a004882200e0010), (421,0x1f80b604081e4082036), (429,0x2aa05e41900b403a01600ae055028012408803c01c00d4014008), (451,0x14907002000c205c02b81540a004f), (485,0x17808003f41d80d5066830417e0b604c81f00f20680308160070036), (491,0xbc03e01820b6058028013207d03c81a00c205802b8100070036), (493,0x3b817c0b6053023806c02e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bd01af80e14262d009980a2823cc077a003300a38293c118202d308ae822ac115a0e970127823d4013208ef0a8580bf4028600cf077c802ba013308f500a2823cc077a04d9059181854040a016700a180264264d01678102817f411e21373020d8185411ea0145047980ef409b20b2300198051c149e08c1016984574115608ad074b8093c11ca08c905b1807f40c8a06ef00b380be4021a0bc9026083e4c177a0cd3057784b041dbe0ff90b5a814cc0322030301d584b1c1cfa10950ade801ec010202df053d85a3a040b05fd09ba84dcc0c2a08f500a2823cc077a04d90591800cc028e0a4f01278232c118208ad047382e8416261147099383c0c152201fd03778059c1dee011b047683e64083a14de8057c22b4118208f9026c82c9c25a602f9047d80514028e01a5047a807f4021a0b630019823cc049e02fd076f802bc08360645037781734177a0ba307c983fe4103614e48057c0514028e010d008d81364164e08c1016984574115608ad074b823cc049e08cb0473818a4040a02e505ea802bc1cf20efb020685d8a040b04d905d085bb4040a0e788172c23d4164e12d3026c82d8c028e0a4f046080b4c22ba08ab045683a5c11e6038f073e842542c9a15d30172828e4147e08ed046b8142409fa0e17077e815b40cc203170669846e41df50317852783a5c13a6016308eb8334424460be708d240bf611ea08c1016984574115608ad074b82c4c160e0b0d046b80e3c2ba502f983ab84d1c1dc100cf80a2823cc017e04ed00a18069411ea03d500a38043411ba0b2300198230405a6115d0455822b41d2e0a4f01278033c042202f90474408460c2206050108823ba05f301450479802fc09da014300d28051c149e08f5083780bf405f2024f046080b4c22ba08ab045683a5c0066010d046e82c8c07aa00cf053e84b4c16c6138f085f8059c11f60e3b03ab83c0c11ae0ee1057982c4c161a054f0b5d8386429da08ed0319849da02cf014504798293c11ea106f018580f54049e0167018980ddc11de02ab02fe80c4604fa08f080b3c23d414fa014504798093c07aa10bf0527841bc06d20303046080b4c22ba08ab045683a5c119608e70baa823c40bfa08ef012f853441eb2031908d2853b417420bd500a04050e028a0147005f8043411ba0b2302768046c006608c1016984574115608ad074b8293c11e6024f047282324119608e7047c80f34019e0143047a82c5416be0f03076f823ec2d6a0167047780c4c04be132904788181411d2031906cc82e8417aa1633003d80204262a035101c68058417ba0e9b01bf80e1406fa028107ac823b429da0cd302a78483c25fe08d680b0c0ca4062603cd01c8845441e160a6d00b08287415020cfa80b3c23ec028a08f301e68230405a6115d0455822b41d2e024f0472823240c2205fd020d823a411e203110baa84f5406ce03b301af853b42a3212190ade842ec032601670040845ca062308f3047d809f411d203cd046e8230405a6115d0455822b41d2e08e509c28239c062e031107118440c18b60bbd058c8334c06ea02ab015a80af4075e14b5085d82dfc032615bd053c814cc11da13970202c18c4179503758474823ec079a08c1016984574115608ad074b8191c06ea15bd01d5842ec16fe03ff8299805f6179608ec80a1c23e4028a0147005f8043411ba04ed008d800cc118202d308ae822ac115a0e970527823cc049e02f70477818440bfa08e9047880ffc060610bb076a8064c0a6614ed0668805f402ce014281ffc184411d21373020d8051411e603cd046e82c8c028e08c10456807ec23920bf7078183b7c0d9608fb097b851ec11ae08ed070b80f5e0ada06310184c4ebc16e205c9026040bde028a08f301278051c118202d308ae822ac115a0e97001982c8c11f203cd006780bdc0c2205fd0184823c205ef08f900a2823cc04be0313053e8093c028e08c1016984574115608ad074b800cc164603cd00678293c119208cb0473808440c0a08e9018c8366417420bd50b19801ec0102038f00fd80bdc1e0608fb098a80e4e071a035081c7c293c06060f5900c98050429d9038d81c780e54279103198206810142f46132c8184c23a411e603cd00a38230405a6115d045584ca42d8208fb058a83c0a0423014504798097c06260a7d01e68093c118202d308ae822ac115a08f1031484ca407c60e15047d8334c1e060b1500fd855340612020f81078279c042100cf846080b4c22ba08ab0310818540c0e0c850474823bc11e216c1047a402fe006608c1016984574115608ad00a28051c1d2e08f301278033c07aa01fd047c829f4017e030d0310818540c0e08e90477823c40626025f0b60814442a460c84805fc07f411f20a7d00a2823cc07aa003300a38293c06d2036701c6807ec05ee00bf047780c4c04be0f0b081e82f7411ba03930781823ea017f0145047980f54028e0a4f053e80da405ee11c901af80d4c06ae0367046080b4c22ba08ab045683a5c049e08cb0473818440bfa08e90b01823c403260bd5040c81394109616e907b58546416fe0ed5053983e6415220cd3055385bcc13f200bf00168034601a202dc8186c051411e6024f01a385634213a03170477823740bfa041b059181364098208f1057780f5a03fb0145047980f5400660147012782c9c16c600a500fe823bc0bfa0615020d819142c2608f106b6823ec1afe109d01eb8237415de02e3826c8130203fb014504798051c006600a5059380f54118202d308ae822ac115a0e9700fe856342dd60c85043d8578203fb014504798051c006600a505b182c9c118202d308ae822ac115a0e9705278093c03fa0719031081c4c0e2a134b0b85832141df208e9077084b0c160e0b0d047d8235c2c0a15d28052c2c9c118202d308ae822ac115a0e97052780d5c014a0b1503b68069417ee04e505f482372014b035301ab80da407aa08c1016984574115608ad074b8293c119608e7073e8425414720a3f005c802fc17aa04e505868029414ea111b047d859342ba608ed046b850fc05c5) (ReplayFast.packedGroup 2 0x2e582b68385a05bf0b27047a80ef4118208ad018580d9c2c9a15d30744823b411ae08dd058384b4c1dbe0509027e85bba0133107101858530a00670145047980ef409b20b2300198230405a6115d0455822b4028e0e97012780264190a01a5047c8050c04ca01670477817f411e2027d015580af41f6a0205876a853b202cf026501de80c4c21d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x119d004c823e405be02ab01318547416e20af3055882ad4156e08b50669851e411ba0209018183b7a041303690a23808241ea50303847a82304115a164d0ae9823b411ae) (ReplayFast.packedGroup 0 0x266028e08c1016984574115608ad047a8294403e6))))
def a17 : List (Nat × Nat) := [(25,0x36419a0c806082d816a0a004c81fc0f2068024810006c011), (76,0x3e01e00e006803341880c105b028013208003f81e40ec06803081780b005702a8124080036), (82,0x17907e83341820b605002640f207103401840a004001c00d8052011), (87,0x3e01b20cd064030416c0b5050026410007c03c81a00aa04c024810006c011), (95,0xd9066830416c0a004c81e40d004c02000e006c011), (103,0xd9066830416c0a004c81f40f2068026010006c011), (104,0x14c08e037819809c036013807801e006), (161,0xfc06c83341820b605002640f2068026010006c011), (176,0xe003f81f40f607903b81a00c20550280124084029011007803800a), (179,0x7e03e01c00c803f81f40f206803081600aa0500268124022008), (190,0xec06e03341880b60460138098036), (254,0x1fa0d9066830416c0a004c81e40e206802000e006c011), (258,0x15502900c803401840ae0500248028010004), (263,0xaa03500e805c02c01540a4005), (264,0xf806c83341920c105b02d414009903e81e40e2068028010006c030), (369,0x7a03041780b50520264128034), (370,0xcf066832c1820bf057827012408a), (379,0xfc06c83341820b805b02d414009903c81c40d005502000d8030011), (380,0x3fc1fa0cd06082e014009c04902280f8040), (382,0x3c01900c105b02c40fe07903401600aa05002480d8052011), (385,0x2e00f0066832c1820bf05b02700fe07903401840a0036), (388,0x6e03641aa0d006683281780b805a8250098034), (390,0x2f00f806c830416c0a004c82000fa0790340100070036), (392,0x1ac0b603f81840be036), (396,0xaa80d405a826412a08a03a01700b005502480a402200a), (454,0x7e038010007f03e81dc0e806f03081700b0050), (455,0x15502e20c805402400f206802c01540a00490148044014008), (457,0x5e01f80f807002000fe07d03c81d00de06803081700b0050), (491,0x6d83641aa0d006783341780b805a8250098034), (511,0x1d80dc06a833416c08c027013008a036), (514,0x76036c1aa0cf066831011804c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e504648232c115a08e7015380a941f4616e70859804ec0b2a058b02c2822d411d6025d095a83afc04ce08ef086081bbc0e86134f06c0823741ad2072d047d81cac16aa0b5708d9832ec050a08f1065c832dc1982016109dd84e2419aa0cad06618331c01ca08d7070b8059607ee04b080b0c22d411ee08e904768230405a6115d045582324119608ad047382ae4270e0cad06618331c01ca08d7009a82a440a9603f302be404d615b60ab305814039614be09fb07a68091c2b660a4b0511804d406a601a1067b80d1c032200e500d6833d202770b5d03b68559411d2100d0352823dc048e02a5085980a9c2dce069f034a82c9c119608c104568239c1b8206d30902823ec0d7e1023012f83afc04fa08ef0475823c40dbe161b02dd81d1415220dfd098f82d9c0a960f2702f9810b4000e0d6b09a882adc0a46011b824e82c0a022f03d501de804361b8208fa8027c1db4164e069f05af82c34021a073f03a28045c0da600c9081184c7c16da0b0305f781314156a0ab7002782204291501178450807cc2039010d837781b841d1e15bf02b785662017708d5046582304115a08e7078e81db4161a08f7045580b4c22ba104b011d80af406ce00bb064380d1c210e173d008b823b4034a0523081182b440db20e8f0adf84624156e0baa805dc0af4056208d5046582304115a08e7078e80b4c22ba08ab02d1807dc0b1608b50739823b4002616d10b9e402e611c601a5059382c340eda0523056882b64118a02470456802e40b4601f702c581224054e0bc5047682b1c050207430581823ec1d02131e805cc5314115608ad046080b4c22ba104b04658239c017208ed00ee85cf4178a1610805cc408c0db206d3034a83a3c03e6101d0949802ec1ad5007b85af82314162a024701de8232c118208ad047380af40346035f015380a94178a14c501408098c11f208ed059381db40b16073f03a182d9400f608d5005c8045c1aa6010f00d28148c11ba0ad103a682c6c0dda1351091583a3c261a00bb8563856fa017308d502c582d7c115608ad046080b4c22ba08c5082582c54119608e707c6830f419a608dd055a8451421da15bf0747401ee218208ab04568230405a6115d04628412c023614c9061e816a200970b15012380ef4118202d308ae822ac115a014707648012c08fa04770230811b4116a0a4f00fa84cec11d60b5f003d80af4034202a505e283b1c00520f4f0131823e419a60a01047682c9c0eda058b0bba84aba00f7004b023b822d403ea03bd023e822b4115608c1016984574028e0ec9052784cec11d60b5f02368118405ae024704658239c00f60bc1015380a94178a08f1014080a1c04c60261047c823b427120b2703b68162c09c2073f03a18282c16ca16ef0562805941686056d06b4842ec2046054302c1401ee116a01f50456822ac118202d308ae83b24149e133b047582d7c05ae02b1015a800a41e9e15b30b0b80584146e08ed046b802ec0b3606bf04388315200970147016b822b4115608c10169845741d92024701de8232c11ce004b0527807d400f600b9009d80ac4056a02bd01b380584173a15dd04fc8334c1c2a08dd008680c6c17d2087301a340586115a08ab046080b4c22ba0ec9016b8293c02c20b5f00fa8091c1eb20193066984b34155a05a300b3404ee077a01470025801ec017201f5012380824178a013b047c4059e118208e704568232c174201f5052780b5c115602d308ae83b24048e0f5900c88064c29da0cd300b2837cc232208dd013180434143202a5015a8547a02c301f50123836cc267602bd041b843aa017301f5052780b5c115a08ab046080b4c22ba0ec90123823ac245e09fb012e8056c1b66133b047c849f4056a02bd051c843ac104a081300d2802061aa600b88025c051c05ae08ad04558230405a6115d07648091c077a08cb0473822d42c5202ab05d0823ac056a02bd098c84ab402b610870476806740b56144900bd83bb4174e08f10a768334411ae0aa1030285bcc2e820433002583e5a00f70147016b822b4115608c10169845741d92024701de8293c00f604d9046e80c6c0615007b80468051c05ae08ad04558230405a6115d076482c54048e0db1047c80c4c02c208dd00868286414d21439003d8020411d6015b0a9f4020611f20313012380ef4017e01fd09f3401ee162a008d06d8823e411ba0a6901898097c01020085003d8293c077a08e504648232c118208ad0473859f402ce0777064283b84164a1389016f82b4c19ae0bdd018bc32bc24520cc4816fc2864021a037f01c082fa417aa144e80b3c2864021a156309be82f5428dd0161858a802341b6208f901898097c01020085003d807d4028e0a4f016b822b4115608c10169845741d92024701de82394119208cb047382c8c25aa0edf064285ad4265208f1076c84c5402ce0351047580584071a0b5f00a182f741d3614d5010e8534c06fe038501be80a04084a136d05ea82a4c032608ed066882ad41606054d02a7853ac235a04ab046b404ee077a02ab058a81db4027604d905fb80b7c1e121020809dc051c077a02ab052780b5c115a08ab046080b4c22ba0ec9058a8091c11ba010d050c80c2c1b620f09035c85a34178214c50131823b411e208eb02c5804ea06170a1900868139409d617fc809dc1db416ba0b27058a836c40a4a0bf1009d850e4276611450020801341b3102df83b682d74164e03bd01558051c05ae08ad04558230405a6115d076482c54048e08cb04738136417ee05250004804ec149a008d035c85a34298a02630476823ac0e7e058b037281bb4068e120501ab80d742a4a10ee8155c0b4c119608c104568239c116a162905d0823ac255a14c30127c0a0411d9020985af82c5405a608cb0460822b411ce0313018e80c6c11f208dd059381db409b2073f032680a9408fa0e750b14407f6028a08f301de8093c05a608cb0460822b411ce061103028188407c6055b02ac8157411de08f109ba802642c52164f0994823e4034a14a10442807f2013308f3013e80ef40131) (ReplayFast.packedGroup 2 0x1ad8475823a4118202d308ae822ac115a08b50ad983d340342131100c8823bc02be05f7031b806760dbe110480b0c23a4048e0b2705ae8230405a6115d04558232c115a08e701e680ef4022e08fb02ca8162c269e1393045a823ac04d2131304774039616ba08ed03b68559411d2100d0352823dc048e069f034a81ab4164e08c10169845741156))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x102307578235c2aca08e90352823dc048e06ad05938230405a6115d0455822b411d601ad05dc8120421c60f4d04168292c108601c106d885834118a04e9031b857f411dd) (ReplayFast.packedGroup 0 0x1ad834f8164c0da6))))
def a18 : List (Nat × Nat) := [(37,0x3c41c00c105b02640fe0790308154092036), (39,0xb003f41e20e906e034019e0cd06403081820b805a82a41480a204c02280c20550260124040019), (61,0x5241e20e0066830416c09803f81e40c2055028012406c020), (64,0x2500c105c82a00f206801800a4048008), (76,0x7c03c01c00d006683101820b605002640fe07903b01a00b005702a8124080036), (92,0xb005201fa0f207883b01c80e006e03341900b805b02d415209804001e40c2055024810006c020), (93,0x5841fa0f807903c41d80e406e03341820bc05c02d814808003a01840aa04901b00a0040019), (114,0x5801fa0f1070030416c0b005482000e0061028013806c020), (134,0xfd078834019e0b605801f80e0036), (139,0x1fa0f1068033c16c0b004081e40c2036), (141,0x7603a41780b905802a815208c), (154,0x3b01780b005502a413a085), (157,0xb003f41e20e0068033c1820b605802a4100070030814006c020), (176,0x3f41e20e6072033c1900c105b02c0102079034018406c020), (178,0x77033c17c0b005782a813e02e), (179,0x5201d80e0068032016c0990488230100079030815409804901b00a4040011), (206,0x7e83cc1b80d806b8354188054), (214,0x10007e83c41d80e9070835c19e0cc061030416c0b005482880e006102e014006c020), (295,0x19c0b603f81840be036), (341,0x160078838016c0a004c82000fe06102a812406c010), (367,0x5f41b00c205c02d01440a004c824811407903a01a00aa03c01a80c0052008), (389,0x6082e413208003c81d00d005801a80c0052008), (395,0x2e9830816c07f03e81ec084036)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2704658239c204608f3031d81dac11d208f705ae82304115a11ed08748053c0cb20653012980514156e062706b5809960dbe074480fac23dc119608c104568239c090e047b0af1823141b0206e106ac823bc11ba12e10087801042ae5014f8593823cc0c76076b0474823dc0b160b5d04658239c23da10e9032c815e404a6014502b9815dc2d4a088b02e483c440e8a0dfd09a8400a6003206a904748162c047608f7058882d74118202d308ae822ac115a0097008b800a411c60b2703b6803240da608d700a7813a4034a05230a758024404c201f5009d80ac42b660ab1023b82c0c118a0263856c8043c11b90261858880b4c119608c104568239c116a0bb90558856dc16060207856d84652012304830048822d2029f0029047182c44029e0207004880214035d02078103800640d5208e900a7807d416220029047181db4019208d702c5808ec11ee0117004b8230405a6115d0455822b4027602b10ad94081e003206a904748053c03ea08ab046080b4c22ba08ad07a68162c16ba0b1100148238c0eda06d30a718032411ae023b047b8091c022e009703568370411f608cb047382ee415620207009d80ac4056e0261023b8171c1189026185588292c25e2164b078885bc4145616b5006a4081e115a08c104738232c177208e305888120c2a6201af86d8806b609ca08c480a7c162c16ba0b1100148238c0eda06d30593808ec11ee0117000c81aa411d206ad046080b4c22ba08ab0465822b411ce08b505dc82ac42a2215b7094f811dc29e6046508ca815ec118a0adb07078412c160608ef0a75806b416e60355061e823720053058b011d823dc16220117000c81a540d5a0dc1047d82d74118202d308ae822ac119608ad04738002400520b2703b6803240da608d705248053c116a0bb90558854442b6e129f028c8119419a2119508f9815ec15b604a7070782c0c013a08ef05128478c06b201ac80a7c2c440052076d00648235c1492058b06e08372c16ba06d3011d823dc00120117004b800640d5208e90356823ec118202d308ae822ac119608ad0473802341e9a01f500c9804ec029e02b1015b828a414760a6309ec8478c11ba0bb90407802b61d220c068014c162c047608f70004800640d5208e9012382c44022e009703568370411f608c1016984574115608ad00568023414a60f4d00fa85b6403260bff0277841cc02920a3b00d7800a4181602b101a480e5c054d01af846e82c44115a08c10473823ec025e06bf00998535c11ee000902c58045c2c2a08cb05dc82ac4089a143f01f784adc232a0ba907478126c092e06e100ec8311c118a0413074a4064e11d201f504558230405a6115d045683d3414a6008d047b80024048e02bb01ae80544035206b901a380644032601af010384b34047b08ef055885d820033058b011d823dc16220dc1047d82d74118202d308ae822ac115a0e450806852840daa12ff020f823cc11c600ad046b8372c0012008d05ff80aec02a201a900128091c1e9a01f505e081ae4054e08f10859808f42b660019055880b5c102a081305e5820440321023d84558230405a6115d045683d3411ee024701ae8054c11f608cb047382b6c15b20add0548823742046054b0a1d823bc047a15c50212810bc04bf006d0462408f629d20f2f09cf40096011a08f701c18056200330ab104568230411ce08cb05dc8238c11ee000904798023417fe0157015d8294c11ae06b70a718162c16220b5d016984574115604a3025083a4423e6109107038478c1dee03e7001280064144a0b03095481cec0e7a0b210596813dc2cb6045f0221810ec0ada144d02c0836cc166a05d70477408ee162201f383528377a015b08e3045a8162c115a08c104738232c17720ab1060f8235c149202d30588856dc232a0adb06e08372c223e15a3047d80f1416ba115d0004807cc0d5a06d50a7181adc1c0e11f3005683cea03e708b502c5822b4118208e7046582ee415620c1f05888370411c615a30004813bc06ba02d30a88856dc232a0097094f82b3c1e7a08ef011e8235c14920adb047d80f1416ba01ad03b2841b42b1a0347046e8430416560ddb098f81d04253215670b8f406b6047a058b058882d74201a0e99034f81a942b1a0347086085432012f0b1105ae8232c118208ad04738509c24b2076b02c9840341d5e06d3035681a9411ee011700d6818ec012e01f3045a82ee41562023b094f807de0af6057280f9c238c001208e901238235c118202d308ae822ac115a0f4d00fa80234041204ef00a8806a42b6601910558820d420ad009780d682c44119608c104568239c164e01f70a258025c111a01f300e0822d404bb00850462406b61622059305ae81dac201a06a5047b8045c1d5e08d7034f81ab40da60e990a13823a424b208c1016984574115608cb04568239c11d601ad05dc808ec164e048100f984ab41ac60f4d04168292c0c6e01c106d8823bc118a04e90042857f2047708e900f38091c118202d308ae822ac119608ad04738238c0012020908718025c08f204ef04628412c0bd9020984718372c001208e901238235c118202d308ae822ac115a008d0ad7813bc24d214ec80d6c23ac1622059305ae81dac201a06a5047b8045c1d5e1427047484964118202d308ae822ac115a01ad0471800241b9615b480d6c22ac118202d308ae822b4284e08e9045a83d3411d60b5d058881dac201a06a5047b8091c0d5a059304658239c164e01ad0b06809a40cee0637047784c44011a008500e082312035b08ab046080b4c22ba08ad0a13823a4116a0f4d04758079c16ba0b1103b5840340d4a08f7012383abc11ae06ad0132821dc150613db07738231429da0455004280684035a01fd876a823c203ef08cb047382d740eda100d034f8164c0da6102307578235c2aca06ad034a81a9411ee016104748091c164e08c1016984574115608ad0a258223410ee13db0462807cc116a15b301a98320411ba04d703708578c034901f385dc81204108610e280d6c232c11ce0b5d03b6806b42019) (ReplayFast.packedGroup 2 0x3a901ae807d423c2027d832d8194c274501f5847b80efc00120c8b04778230405a6115d04558232c115a08e704628412c04a2008b003583204069208dd09ba82cac082e05f709e34053e119608e702c582d7411e6076b03698408c0d660eaf0474823dc1b8208fb046080b4c22ba08ab045682c9c289603b500a7811ec03ea0269882582312029f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12550b908290c16420b2d046e8052c1fae015300ab847840d1e08c501298412c0116006b0036800ec050f0f8f0a76407d611f608f7047180efc001208f305338052c02a6) (ReplayFast.packedGroup 0 0xa5c239c03ea))))
def a19 : List (Nat × Nat) := [(12,0xfd07883a019e0cd05b02a40e0036), (18,0xa083e01e20cd05b02a4100061024010406c011), (20,0xfd078833c19a0b605481c00c2036), (72,0x1820b6050818406c021), (75,0xfd078838419e0b605481c00c2036), (86,0xaa80c105a82a411408801780a004e00a), (165,0xaa810007f03f41f00f107783b01d40e607203841b80d006783341800b605802b81440a1049022810007903801b80d0060024810407c03801b00c005e00a), (167,0x3f41f00f1073039019e0cd064030416c0b003801a00c0036), (201,0x2820fd07c03801a00cd06402d8100068030810406c011), (214,0x1820b905b02a406c018), (215,0x1fa0f106082d81600a9050010006c018), (249,0x3f41f20f106802c0152070), (251,0xef07603701a00cf066823c11804c), (254,0x5201ac0c805b01a00c205002480d8010007), (259,0xb6054829410c036), (260,0x7f03201800b605702000f2068030813406c011), (285,0x1fa0f90788340152070), (286,0xfd068033416c09102a013008a036), (302,0x16c09803080d8042011), (303,0x11805b02600b003801b008002c008), (304,0x1e20ec06783341780b605502a406c010), (305,0x2d81520a503c80e406c019), (306,0x8003f41f40f307603701aa0bc), (308,0x2aa02d813008a02480d8014009), (318,0x5f81fc0e106f833c16c08003f81e40dc03e), (323,0xaa812e05701b807c030017805c014004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ad04738238c002200890479800c4118a0bd500468024c0b2a059702c8822d402ae08e904fd8294c1e9a13d9047b80ac402a203d90ae38531403d90093847182c4400220089047982304119608e70456800c4118a0bd500468006411d60b5d06e0808ec18aa06d5047d837340d5a0695009780352011b0093004680362025f08f30475823a403ce08f701238238c001206ad04608232c11ce08ad05ea839ec11de015305ff804cc025e0175045a8294c224601ed88398066e252e08dc80bac0fbc1be20ba905298126c03b10153847b823cc11c6000906e7823c411d201e7012382304119608e7045682f5405a6115d045580aec06ba01a90b4683744285e16e701cb856d407de057f02a68152c0336151308ca4035611e608e900f3823dc048e08e300048373411f608c104658239c115a08c505ea80b4c22ba08ab06e58082401aa15b5006c853cc2b5604ef01ca80d74285d008985ae81dac1709003180088238c003208eb058882d74118202d308ae822ac119608ad04738025c01120031045a82ee41bee0595006c823ec04760c55036a80f1411ee08e903568002403ce104b06e7839ec00b208f10477817f4087a0153027782ffc2b06044d05484054e03ce024d015d80d7403520c650b09846d2006308e300448025c003208eb05888230405a6115d04558232c115a08e704fd8294c03da0fa70018816540b2217bd047480ac400ea015100d085ec40492049f00ab823dc001203d908398533c20ee006b00a98585411ba16e106e581ab42f310157858881a942ed50153804b8238c003208eb00188164411d2024900f6822ac115a08c10169845741f4e00890529816542f7a02b1024f85ec40342015101a9801d413f60b1105ae841dc0602006b0b70823bc0d5a100d085b85dac07c208fb047b85a0c1ba20c6507d18493c2c2a1073016580b5c14ca0a5d0142842cc11ba179308ad82b640dde041701928130c0e820a890a72400c6115608ad046080b4c22ba0fa7000c823ac03da08e3052980224012e0011058882d741b82023b062a81b5411f608f706e6823a40d5a00090126839ec04121123002c85e7400620f38802cc0224049a16d90035801b40bda05c70b7082ffc1ba2035f01cb850ba006308ad04608239c11960bb9047b8093411d208ab0169845741f4e0a53004481ffc03b215b9015d80d74035217968008c238c003208eb046080b4c22ba08ab0465822b411ce05850a7181adc0d7e06b3035d808ec11ae0dcb047d823dc1492000901df805d4012e00d501268533c011202bb00a98055c02a20de106e8823c404f20285015b8016413f601ed00fa83e9c0062137f0152801b400220bb9013383344085e0deb08a783a4422ae0a2308f14016611ee024d0471802240d7608fb01df81afc11ae0a4906e58533c05760dd10b738378411e20009035981adc29c60585046080b4c22ba08ab0456822d400b204470222810d4294a045f0194833440a960dc90195c53a40bdd032984568230411ce08cb05dc8238c0d7e08d7052481aec1b9614e302c282c4405a6115d04558274c2e32153706698381c15b6009d804e8129a00b308ad04608239c119608b505dc823ec11ee024d047180224077e08d705248372c299e02bb06e880a1405020de104788055c02a60009058880b4c22ba08ab01948079c11d20005029e823bc00b2171907c78381c13d60f78802cc53b419a20f8b01f3810bc17f6114f074880164296617168194c22d411f608e3047b80efc011208d705248372c299e02bb06f0823c4049a0dd100ab8054c00120b5d046080b4c22ba08ab0465822b411ce0db3015283afc11de10b306c0804242096006d07c7833440a9603e70ae1810bc15fa15c503a0853a4063b0b67038540ade119608c104568239c056e08b505dc80362056f024d0044823ac11f603bf015d837442dce028106f0823c402a203a900a98002414920b1105ae8230405a6115d04558232c115a08e704fd807b41f4e17a709bf836cc054a003105dc823bc216616f10008841341b0200010a768334415fa0aad02a581d0424121175046e82cec214e1499003681ff4107a11610ae24035611ee08e3046582304115a08e7046282f5401aa00d90046807b413f608c104658239c115a08c505ea823ec11c603bf00048372c11ae02d308ae822ac09de02bb06f0823c41b6608ef0000853640bfa15af07a68137429da0cd1046e827642de6015d021280ad62e6e0ce2806cc232c118208ad047384ab4116900d584608232c11ce08ad046282f5411f608e3047b80efc001208d705248372c162202d308ae822ac012604ef015d8055c1bc208f100fa822d4294a045f0bab83e542b5602a5013384e2409c20a23006a8036407e21719074880a9e24f20cd080fac23ec11c608f701df8024c05760de1047880024118202d308ae822ac115a01ed06d9823bc000205fd0ada8091c2b5e15ab066885b9c0a9604250ae28065629d20dc880bac1aec11f608e302c2808ec11ee03bf000481afc11ae0a4906e58538c003208eb05888230405a6115d0455822b411e6142703b58391411d206ad00148053c011608c50a3f811e408fe01d9045a805441e9a11628045c238c1b9608f70004823ec077e08e900148235c149208c1016984574115608ad082580944011604ef00a980d7402ae01a901a4853a426ea032b00fa822d408f205ed0036805d41f1e01950a76833440a9a0f8d02178094e1e4e08ee80fac054403d6116302f64053e11d208f300048230405a6115d0455822b40d0e0ea700a2823bc118a104b00a58020c2bf9014b846582304115a08e7045a82ee421c50029847b823ec0cb60653047884dd4046a0b96800cc2c4416ba058b06e0808ec11f608f7000c81ab40d520695034f823a4005208f303b583abc0da614e300a78238c001203bf06e58052c23da10e9032d8194c04a6137505cb4052e16ba08f303b583abc11ae08e305248162c1b820dcb047d823dc077e0009036981acc29c6063b046080b4c22ba08ab0465822b40295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c5004280584115608c1016984574115a08e907a68091c003208eb00f384bb4006217bc8049c22ac118202d308ae822b416ba001103b68559411d208b507a682c44201a06a5047b823cc048e001904758079c0d3e069503568051c09ca0f0905278058422de0f390018c53b4056201a109ef8039200230019047582c44118202d308ae822ac1196) (ReplayFast.packedGroup 1 0x1cb08cb04738571c1ba200e509c980356050208fa8018c23cc00220b1105ae81db4201a06a5047b855940d5a0695034f822d40126))))
def a20 : List (Nat × Nat) := [(8,0x7e83c419e0c005b02a40e0036), (12,0x7e83c419e0cd05b02a40e0036), (20,0xfe07c03841be0cf05b02000dc06802480f8070036), (24,0x1fa0f1070033c16c0a904801c006c030), (44,0x15501f00e0064030013008003f81e40d0061028013409204101c0064014008), (68,0x3f41e20ee070833c160070), (69,0x1fc0f8070833c1900c005b02b814206e034013406c019), (70,0x78833c16c088030810406c021), (73,0x1fa0f1070033c16c0a904c82400e0036), (78,0xb805802a414c0a404400bc04e007), (106,0x1fc0b6030817c09e036), (108,0x3c419e0b6050022006c010), (114,0x5801fa0f107603981c80e006a83041780b605802a410007903801840b0050026812406c020), (165,0x70833c16c0b0054828006c010), (167,0x8003781a00cf06402d81600a905001e40d0060026810406c030), (171,0x1fa0f907883801980c805482400e0050), (202,0x7f03e01ee0e606f03601ae0c605b02580f2056), (205,0x2d815209903e015006c034), (246,0x14006002d815209904001f00f205402080d8060020), (297,0xf606f035c18c0b604b01580a8036), (339,0xaa80d7067829813208e0450220014006), (346,0x14106c028013209604402100880350120030010005), (398,0x3f81f60f807b839816c076), (405,0xfe06f03601ae0c604b01e40ee056)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d308ae822ac005a08f70b138186c0d4a0ddf0bc4813c411de14190ba4857bc0b6209db054581284186a1331018780c8c14a614ed05108496c267200730531850e2005b14270474851fc264a15b904608232c11ce08ad05ea81dac002208ed058882d7405a6115d045580514003208e300048298c006208fb01df80644008e01e707a68294c005a08eb02ce831bc2e8610e909318091c0a920e0900d484e2c15fa063e8016c509c11d2147f000c8238c03ce0a530008823b403c208ab046080b4c22ba08ad07a6800242b720a630018823ec077e08cb047382f54264a0191002380a4c028a076b058882d7413f600790a768334c02f60013003f807ac0b5e159b001681ab403a60083836b8538c1bad007f84fd822ac118202d308ae822b411d20f4d00a28091c047e023501288067c0d0a08ef0478816bc080e002d022b80684251a1322803cc079c284e08e90a3f8006411c600090adc8298c006208fb01df8004411da08c104658239c115a0bd5099280644008e014503b582d7405a6115d04558274c13b216f300ae8334400f2023504788195c084a141f0124401e6118202d308ae822ac115a09d306688509c11d2015d00f3827ec28fe001904718294c002208ed00f083d34001215b90531800c411f603bf04658239c17aa132500c88011c028a076b058882d7403d605af0333807d40d5a06d70a71801e42e020148803cc0b14059608c1016984574115608ad04e9833441e9a08fb014980efc28fe15b9053180024028a132504658239c17aa08e504648020c00fe0079013c8093409e20281892d830d204f316f304ec8507c2826033d0b5885a3c04cf1737066f80e8a049b08c1016984574115608ad04e9833442de609d900bc809262e6e13c10074405e6084a0427047884dd402f20209871e80d3203eb015d0b798294c14c612ed09ad8020c2e6e15ed020e813c4283e137a80f5c294c03c20f4d06438498c18da0ec080f3c509c11d2147f000c8238c001215b90531800c411f603bf0008823b4118208cb0473822b417aa132500c88011c028a076b058882d7405a6115d0455822d41cae039d02d785d24211a13210700823ac0d0a152d06698091c213a036108044011e284e08e90a3f84c942b7208c104658239c115a0bd503b58004411da0b1105ae80b4c22ba08ab0472823240c76063703218198c11d608ef011d8321c03ae023f00ad80c6c1b5a03470b6780104008e035f07a684a6a032308e3053180024028a08e903b58230405a6115d0455822b403ba063b031b8190c11d608ef00eb808fc02b6031b06d68011c29da01910669407760d1600970348400c6284e08e90a3f856e4003208e3053180024028a132504608232c11ce08ad05ea81dac002208ed0026800c416420b2d061281a2c0d2203d9004b4013614c6000900a2823a40ed608c1016984574115608ad031d818dc0c8206430475823bc03ae023f00ad80c6c1b5a004100238013429da0cd3022b8276c029e019180c8806b6286208b480c8c075c13f60f4d052981264002601a100168414c02eb05af03434053e119608c104568239c0caa065d0953400c6284e08e90a3f856e4003208e3053180024028a076b0008823b416220b5d046080b4c22ba08ab045684e2c0062074301e78053c23f60c5f034281a2c11d608f102d8816bc0cbe023500bc822d41e9a0161092881ab40d4a16ce80b0c22d413f608ed035e8507411ad014f847180f3c001208e903b5823b416ba08c10169845741156024700ee8228c012e06d3064381a4429c60347032a80d7c06c6172304784025e11c608c1016984574115608ad02ce816bc11d608b507a685a0200630b5d03b582c441b1e08e300048509c11d208c1016984574115608cb04568239c1b56069f0ba481b5c16f208b503a3823ac1e9a068b01ec85a020033014504608232c11ce08ad05ea81dac16220b5d05938139427b613e300e0852e4079e03bf047d851cc0c8210dc8008c2c4416ba001103b685594201a08e90352823dc00621259047d800640053047b009d4006602c20b5d000881db400620eaf046b82c44011206b3080681a9411ee069f034a81ab42aca08e905938006411d608c1016984574115608cb04568239c118a104b0128800a409020469023a822d41ad60a4b0888823bc0c6e13c48014c2d740022076d001883abc11ae0b1100448538c24b208fb004b8164c201a06a5047b81a540d5a1565047482c9c003208eb00a58292c02ea08dd026b836c4261e000901df800a4029d0175847b823a4118a0251004481acc29c61259047d8164c16ba08cb04738043c02be06890b52858342716065b032983604076a034709ba81d140766037101d1405861622003100448538c24b208fb004b8164c16ba001103b6840340d4a08f703568559411d20b27000c823ac119608e702438052c027608c5004185a8c1e2204e9026b85ad411ba015f034485834076a002880afc23a404a208ab046080b4c22ba08ad07a6818dc0c8608ef00ad843ac06360153802084bca0277147f00e0804ce077e13ee8097c23a403d608ab046080b4c22ba08ad07a681a9411ee06ad03b682c9c16220b5d01288020c2d460f11026b8127429d608dd058182ab419a60085801d84faa00630011046582304115a08e70479800c41772012f0a798023401b201a50042806b2025f001103b682d741622003102ca81b4c0d7e08d70479840340d4a08f7008b822b4118208e7046582ee42aca08e901238006411d601e7035680b4c22ba08ab009d80ac4057a0093006c811dc118a104b0843806440b8e08ef00ae8057c021e0cd30072c5ccc11b9009384fd8292c2c11003185ae82c440022076d080681a9411ee15650474823cc048e001904758079c0d5a08c1016984574115608b5004982314010a0031015e84f0c1f6a14ec8018c0064116a08f305ae82c440022076d080681ab42aca08e904558230405a6115d045683d3411d60031051985d7c11de06a5047b81a540d3e009304628021402c2024700f382c9c01c9) (ReplayFast.packedGroup 2 0xa530531811fc08ba08e903b582d7405a6115d04558232c11ce14ed0bc2827642de608ef031b835742826169f060a82c8401d2059d06c081bac239e040f047581ac41e3e14bf0a014011e116a15b9046080b4c22ba08ab04568239c11ee16270bc4823bc006309db0bc2400b6284e08e90a3f84c942b7208c104658239c115a0bd503b582c4416ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe980ad823aa00f30adb05c582d740ed60b1106c782f54284e063706ae8305415fa0d81071685e3c0d5a01968039c11bc08c608c1045682e2c08f608e30004811e4116a) (ReplayFast.packedGroup 0 0x293023f0930812642e86))))
def a21 : List (Nat × Nat) := [(8,0x3f41e20cf05b02a40e0036), (12,0x3f41e20e106082d81520a004c81e406c028), (20,0xfd07c03841820a904c81fc0f2049), (22,0xfd078838416c0a905002640e0036), (24,0x55404c824011408702a8140092035018008002200a), (35,0xfd07882d815209904801e00a004901b00c0050020), (38,0x7f83f41e20e106e832016c0b40500264110079027810406c035), (57,0x2680ff07e83c41cc0e106402d81680a104c81f00f206002800d806a006), (60,0x14807f83f41e20e106a83081520a204f027013209204502140f8070028012408c008), (63,0x4001e20e106e032016c0a004c822010a07902c814009a04601b00c002200e), (65,0x14e08003c41d80e806702c00e005e027813408c00e), (66,0x19006802c014009a04901a8064010005), (73,0x5540a4044019006802c014009a049017808002200a), (75,0x3c41c20d106002d810006102480f0070036), (114,0x6a831016c091044021406c034), (116,0x1980b602a812408a036), (151,0x3f41e20ef07483201820b6054828012204d01b0084032011), (153,0x7c030415209903f81e4082028), (157,0x1fa0f807083041520a004c81fc0f2049), (164,0xaa814808003c41c20c805b02a412008a03c81540a004f02480d80600200088028010007), (167,0x7f83841be0b604e025c10c036), (169,0x14906a01d00b805802a811006a019), (175,0x7e83841ba0c805b01e40d004d01b00d4032011), (176,0x7f83c41de0ce05b02400bc050026811806c008), (186,0x8003c41c20de06c0280122060), (188,0x3e016c09904b821c10007f03c81d00bc0580278124070036), (200,0x7e83c41c20de064030016c0b4050026411008003c813c06c035), (214,0x78838416c099044021406c010), (238,0x2000f107083781b80d806002d814008002480f0070036), (250,0x2000fd076037c1b80d806402d01520a20500264124090045022010e08003c81a00b0050026812408203801a8044010005), (260,0x7c035810007903b01d00bc05802b8118070016), (307,0x3f81b00a004c825811008404001fc0f407603701780880350120030010005), (320,0x1d00d806102e01520a2050026412408a044021c050018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4810234811d402a208ef031b8043c00720f4f0739828b4145e0a4f0009853b419a2003b056c81bbc09ae0c2103a281a540d3e0d6a801dc231411ba003b09c58303a0073076b00168231400e608e30234811d402a208ef031b8043c090200870008823b4284e08e900f080944115608ad046080b4c22ba104b058882d7411ca08c904658239c00ea00db00d08074c00d6006d0b7085d0c0d5a0c87016b823ac0dae067b0a718056c09ae08dd0021800e4194613890a768334c02f60013098d8323400a201cf029c823c419ae01ab06de832bc158a0cc50505838fa02b714e3031b8238c164e08c503b582c4416ba08c1016984574115608cb04738148c2d42015b03a281bbc0dbe06eb046e82eb4194608d70a768057614960f8e80adc2c44119608c104568239c25860b1b056284d440e520bad025682b740949010f859382c4416ba08cb0460822b411ce04e900878237415b212110377838941522074505b684c2c2b11015180398238c08ea0469024082c9c005a08c500438004411da142704748078404a208ab04568230405a6115d082581dac16220b5d001e801d4074a01a100dc85a442e8606ad0643823ac222a06d7033880c042d3a14e303a1813a406860341047d82f6c029316a101d0400f611c60b27047480784118a02510455822b4118202d308ae8412c1e9e0e7309de828b414620013046b853b413b20163001e8155419be0ce509ad813a40332034301a082ebc1d0201c900e380e6c11f50073801682314010e001104768509c11d201e10128822ac115a08c1016984574209600090529801cc29da0149047783e3400ea01a307a780e742d21014984558230405a6115d0039853b413f20a530004800b4118a00870008823b4284e08e900f080944115a104b03b582c4416ba08cb0473818dc007e0f4f0a2f810e4073a174909188120408ce0e99046b817b40d3e153905d681b7c2841003f852980024118a007500a88328c00d608dd001f83bc40dde0fb307ad401ce14a60009001682314010e1427047480944115608ad046080b4c22ba104b03b58004411da0b1105ae8232c11ce09d300098334c00e608ef031b803b400ea00db00d0801ac00da0c8d024c84f7c082a08f1029c81ab40bee05d902e881b5c0b7606eb0a7183644175a08d706e583e3a01db01e1046080b4c22ba08ab045683d3c2b220079883e823aa00e708ab04568230405a6115d04e98334c002208ed00098294c0012002d04628021c284e08e900f0809442096076b05ae8232c00e60f4f0ac880e740b5e1749047585a44047601a300358010411ba0fb70a338490200e708e900f08231404a208ab04568230405a6115d0825801d40342030109ef85d0c11d5002d8a13823a40ed60011047682c4416ba08c1016984574115608cb04568239c28fe15b90992800b408f6046f0231811fc08f208e3045a83d3403c20a5307a78054401da01a100238002420e60f5b01ec80efc11f60d8f00398274c02f60cd3003c8052411dd) (ReplayFast.packedGroup 3 0x8ad046080b4c22ba104b05ae83d7c00da10c1002881b8411ba15db0020801ac181e01a305108287c2d220cd300c282ab42fa5006d8471809440e8a0c1502ab82cac062611fd09a482372008708e303b582d74116a1749034f816bc047612310a13823a4073a08ad04608239c11960bb900168231404a20b11031b83d7c007208dd0a098010c15ee0afd01fe801440dbe0c1508fe82924149a08d702578129a00a308e300048232c11ce0d9105d6823ec11ae03bf09514010e16ba0039046e8504c11c608cb0473854b40e8a11fd036f82924175a08d6801cc2cac25550013801682314284e08e90128822ac115a08c10169845742096076b0008823b416220b5d04658239c03c2008700398238c164e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c50128822ac115a08c1016984574209608e70477801440c7608eb06cb8075c1d9a01a3003583e340082004506698371c11b9005184778238c001208c50474809441156) (ReplayFast.packedGroup 0 0x20c1dac16ba123102d7823a4073a))))
def a22 : List (Nat × Nat) := [(9,0x1fa0f107082d81520a103c81c006c011), (22,0x7e83c41c20b605482640e0036), (28,0x4001fa0fa07603701aa0b5), (29,0x10007e83b01b80bc05b02d013007902c00f00700360120080010005), (30,0x4402000fd06402d815209804801e40aa04f02000d8040011), (31,0x11108003f41d80e106a82d815209803c81600820360100044010005), (32,0xfd07d03e01e20e407083501900c005b02c013809804882200f207002780e006c020), (33,0x1fa0fa07883841aa0c005c02d815207903800d8040010), (60,0x7603841aa0b60488214098036), (118,0x2200ec070835416c085027812406c030010004401c008), (135,0x2000fd07883701aa0c105b02a413c09c03c80e406c019), (164,0x5f82000fe07083041780b8058027810007f03d01d80dc040), (174,0x9702b80dc03e017805c022007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 3088 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 3088 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 3088 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 3088 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 3088 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 3088 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 3088 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 3088 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val) < 3088 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 38, outRef (576+i.val) < 3088 ∧ newAt (outRef (576+i.val)) = (576+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 614) : outRef (i) < 3088 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_5 : i < 320
  · by_cases hp0_2 : i < 128
    · by_cases hp0_1 : i < 64
      · have h := routePg0 ⟨i-0,by omega⟩
        rw [show 0+(i-0)=i by omega] at h
        exact h
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
    · by_cases hp2_3 : i < 192
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
      · by_cases hp3_4 : i < 256
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
  · by_cases hp5_7 : i < 448
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
    · by_cases hp7_8 : i < 512
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases hp8_9 : i < 576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 614 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 614 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 614 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 614 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 614 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 614 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 614 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 614 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 614 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 614 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 614 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 614 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 614 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 614 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 614 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 614 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 614 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 614 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 614 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 614 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 614 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 614 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 614 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 614 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 614 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 614 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 614 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 614 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 614 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 614 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 614 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 614 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 614 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 614 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 614 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 614 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 614 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 614 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 614 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 614 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 614 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 614 → wantedMask (newAt (2624+i.val)) = get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 614 → wantedMask (newAt (2688+i.val)) = get4 s23 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 614 → wantedMask (newAt (2752+i.val)) = get4 s23 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val) < 614 → wantedMask (newAt (2816+i.val)) = get4 s23 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val) < 614 → wantedMask (newAt (2880+i.val)) = get4 s23 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val) < 614 → wantedMask (newAt (2944+i.val)) = get4 s23 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val) < 614 → wantedMask (newAt (3008+i.val)) = get4 s23 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 16, newAt (3072+i.val) < 614 → wantedMask (newAt (3072+i.val)) = get4 s23 (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 3088) : newAt (i) < 614 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_24 : i < 1536
  · by_cases hp0_12 : i < 768
    · by_cases hp0_6 : i < 384
      · by_cases hp0_3 : i < 192
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases hp1_2 : i < 128
            · have h := newPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases hp3_4 : i < 256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases hp4_5 : i < 320
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases hp6_9 : i < 576
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · by_cases hp10_11 : i < 704
            · have h := newPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := newPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
    · by_cases hp12_18 : i < 1152
      · by_cases hp12_15 : i < 960
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases hp13_14 : i < 896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
      · by_cases hp18_21 : i < 1344
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases hp19_20 : i < 1280
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases hp22_23 : i < 1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases hp24_36 : i < 2304
    · by_cases hp24_30 : i < 1920
      · by_cases hp24_27 : i < 1728
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · by_cases hp28_29 : i < 1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases hp30_33 : i < 2112
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases hp36_42 : i < 2688
      · by_cases hp36_39 : i < 2496
        · by_cases hp36_37 : i < 2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases hp37_38 : i < 2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases hp39_40 : i < 2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases hp40_41 : i < 2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases hp42_45 : i < 2880
        · by_cases hp42_43 : i < 2752
          · have h := newPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases hp43_44 : i < 2816
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases hp45_47 : i < 3008
          · by_cases hp45_46 : i < 2944
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases hp47_48 : i < 3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8490
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8490 < 614 := by omega
    have rr := routeEq (i-8490) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8490+(i-8490) by omega]
    change Replay.Sat f (wantedMask (i-8490))
    rw [ne]
    exact good _
