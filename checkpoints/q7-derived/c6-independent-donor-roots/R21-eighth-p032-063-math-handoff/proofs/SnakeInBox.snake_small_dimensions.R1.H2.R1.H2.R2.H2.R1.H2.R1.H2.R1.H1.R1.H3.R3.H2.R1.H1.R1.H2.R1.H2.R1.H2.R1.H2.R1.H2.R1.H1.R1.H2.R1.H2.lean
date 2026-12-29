import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2fc8b1d2d641f007a8acb19cc8d6233c8cc18d463418cc9b1196065722e462d272c65a19648bb18b9c6e0c187540c1c3190c347b01ebc7a207741dc07687cc03b40e81edc7b31ec80e703980e41eb00e219e026609a8271114027f19e466f0eac51a0e981ba147051706d41b40e9c3ae else 0x43703bc442dc88440c2074450205080d107080910443810ce047811c438811904601174368116434c115433dcbd72bdca37239c732838a0f3494a1b7208fc0270cfba33f0f5133e093723b8e142468bff2465cad7235c712c307661efdc8c71c04d213504e714d8b5a722dc6f0cf4c13) else (if page < 3 then 0x1e407d34eec7db43a07d21f653454cfc72a1bfd1ca1bf51c61c4c7124a7c6f446c11af1c8071f4be46fc46f11bb1c4129a4a651ad7399cde734dc7613d44fa151130944551114441cdd7349cbf7241c7511f849412210e4437d2157345cbe723dc74479837642e83780dec37c0e34384 else 0x73bdce97385cd6730dc9471e53262a88a9b2a589c8272930a504d2fe4c209d84c194104bf49ab26b12b44ef52a64a8d46426ed2b24abd3b74a892ad4ecc97d47a896350bc97a25891e225c51d04eb897625851de50311dd4ea5c781ff07ff2098829209511920a1cdf7351cc1430078d)) else (if page < 6 then (if page < 5 then 0x3de0f733dbcf7051b146951acf5555716307409cfd73edcf173adce37361cc572d9caa7259c7b507cf163c50f113c3d54b39b9659505952f58b941558b4e4a4f24e2d5910e434f1152758adcfc7389cd77255c7a3525344359534254f95403414d04344d31230d0c3231411f247bd1f1 else 0x20bd87266a18701f987e21f85822663c7e566287e0608181f661581e62445e317905e71d4c74f646586a152454864b992b6195864618d07d420508e540560d423d60f424d6dd741dcda731dc9851e0f9c3e6cfc23f0cfc75228fc83f25d06740dcfe73e1cf273b1ce47365cc6725dc7c) else (if page < 7 then 0x6a30de037f4de13794e51393dade3320cca64e4d1764d9a8064d593869f593469f18a72f14be72f18bc931d18c431c1a696309a7b31bcb742dbcb7269e587d2ac8ae02b7594b2b7d9c8651594467b1948651d9bf65099fc6529949670d943222488a222c89c224899f2678998661c82d else 0x6dd926c49e926d49d12c74b212236e69b996e618ac4615186463518a4815b7262251246dcd8866d610f343c90f760d5b5943c583443d98336d590f560c9b524189054414109d428109a686d0a2426da1c4279b136c51b123e88fd7680dac167f9b1e6af8f1a3cf99ce3cf59cd6a359cb))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x51c99f36ec147467d5bf46eb1bf36eb9bf2509542250e59da67819dd675db8a677dc046e359db6e25bec700d4084ff19b566ddbf56fb93a34e393964e493d06655b604f5599a4f493676f89be06f413494d419604d319596e1d95c6ea5b83657dbbd6e15ba74ba93184c7d93c64f993d else 0x57c95f657d1622587dbd3588d6215891bd2710562655a1ac46b29bc96b19bc670e9ac86f1dc485545a946a6da976a65a1753914ed53a54e8539950f6895513687da276881a23703da286885a246f2da2670754965249a066f114946821c086f01c186f09c06515547567d94716eb5476) else (if page < 11 then 0x54ed4f57089c1c50a9c024e9dbdd6f29bbc4a612136e01b6e6d350673ea5b116c04ce42fada762ad59bb66987a1650192a0e79d0d5f49b3e5f59c286d0dc297151b4470a9c5571597bd5ee17b65dd17715dcd6f5706d6d25b3d6535985639592daf56be1afa6fddaf66bf1c596b415fa else 0x41b90683614c5d3170c473108c3830d8c2d3094c24308cc223084c203078c1d3070c072fd4bf42d9c98223fc820207c7d51f3c7c41f0c7c11d147441cec7391ce07371c7070a1c106fb1bcc6f01b946de1b606a51a9069c1a646961a546931a20687189c62371a5c68719dc62717960b)) else (if page < 14 then (if page < 13 then 0x2c649d720685231ef144a3d684b402f44a402e01e2077c1bc06dc1a0042c0f203ac0b902b80ac02a420c04a403b74a9d297498e853a08e7f39d8e7139b0e6b399ce633ac0e5b3964d8d3238ead2c0c83f3a645793a5c43e53f13034b152c44b0d1fc47b11b646cd08b421d07e41f1074 else 0x61618236061816602980660117db5f9d365361d3644b092c1557d5583210c872db111d54ad0eb557521f3870f8026d4e1b3d40f4f3208c8035f46be35746bd2fcc68d2fc4cef1ab8cee2fb15633e244b33e204b02ca44ac2c9cd6612bcd592c84c8812b8b1f3228c7e31f0b2a0424108) else (if page < 15 then 0x6abdab06e8da836a19a856df9a5170f1be76e79ba067c9af26c9d9f06bc5b1d6bbdb1c6aa9aab6b89a8b64499276cb192669c592269b99236ab9a6b6aa1aa769a982c69a1a0467ed930664191e66398dc6c89a0267bd9206065817647591b605588261d987461ad869619985d6171859 else (if page < 16 then 0x2528bd0463c64a1ba98ec2ed4bb017a98b545390615e099280c20bcf539ca12294831c60f85e9417d8f251318b300e0cbc3734a6d121cdd2582438562c4ca668e98df0e58ccd17c44d037b48c32a158e22a3d04c57815df28e55e8336505c4a4dae56b9dae67169c586ecdc4d70c9c46 else 0x2704afd00901313acceb242b90ac5105443749dd25748dd22747dd1e7459d11743c39c0b7061e49fc0c64ed064358fc62103750be3c39973070cbbb3be91f5249d04a2f495c94ff93fd2eb494217a14bc376c641749147a57194e557ed9765789a4e231927921a5827579d0bc0c88d23))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x2974a5f335cfbd5fcd3912a08a71176d5bc69908ad5c34ce2324478256c4d2469505ac16ac8915fa1a56570ccff6931772506476318058d645e98305d0118c5c4c4e8236caf72bccaf22bb0aea31d447111a446b11b015e0544159055804c014404d4cc4fa63de8d57509d4772c4955e else 0x218528d5b1ca580a998d0154058448dcdb46360773217c54d1d9060069695da155054e182145f3d18cd245798a95fa964244e9afd1190ac45e64f065fe15cf37f04813bacf105d558ed639d403604886545e058d28544c52a285ff37305be4e013976120a14294d81b15a8d6127e95f3) else (if page < 20 then 0x109cf8328bd8a633543e20e8816c2f30cd645b8bd80b4185f383c3881b556403bb1a3c6c802a74fe41112f714de609105a54f119d12f45ed075d75e17645c235500d841605b938e183d09843a503357f41254ab35db4a7249615d83db4f54538422e2eb83a10c403a310a1a321f7ce28 else 0x28105ca17f05c9012876c09f02ed0e912820c6d14f60342e211805d4691ca640c308c523119ea526d5ee04855a9462ca0709e176932d115d074020f315436f63a47c628b164719b82ad036cdea457c3a02a48a21009c1e003ec0fa615d80e23083182eb0a085ffd7f92f5c1c52f598a5)) else (if page < 23 then (if page < 22 then 0xb180149384773bd49c6123d7120ae55de287c515600caa0413c5725c68b441be98f40b302ce6ad0bd936d904313c52862e002d6536d0495738f011ae4bd10bf54d845ed14b0a194df12611c03498d3c5b7964651a0e0e3890b450b1d7ee184175f28e05070e504540e6ca090b6d1db else 0x2ecc17b61380fe11e8ae5131c29023013c65364e650acc5023a342fc5368e532cacb2d5308e7403304c66234a4619a8a0539cc4d839743dd2304e725e142f83a24e6633a02a31e384ba11ecdb563ac0890df51e01038a0363682f00f2d96a107041a106441610484110ff840800ac139) else (if page < 24 then 0x24913953d1c67c08292b10f4c10211cc106177810517c990f2a941e53a28a631808e8b2dec5f528280132938d6205389265cd85f909794dc0b3c48c530042e0098a230694399610927028812e810095d619d90a921d95cd05f16fb28a54f237d95b619b50aa4dfc21328c06f7339c0cb else (if page < 25 then 0x27c08f61240ee63ed9415960a3a4fac4cf5ff8e5c4f39029034c0c0049476f67e57e321c490c237123348c87710b28ba813fc1131d6ca4919a0be4052d36e05205c463f94ba10d01784e218e50af5a355c10d64062491e246048055855d3572c78633a989a3a041a33de538163f442f else 0x218dacc1298a1a0a3cc10323477b4034092568d17f2c795c423c887a2e7428a0bd836c2e8c29d060c79c09ccb920a4460b0b782d9383417a07280c151680ea03c076d094022a0345708041c1201d643866240f98590d7de29158ae0400f994dcc9280e608df39209b027094ae529c76b)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x56ad89268509734aa4b4804f061d43fd0fc4309356143450b20248081429b3c1f081461ef442b24715e94f20ef428a8ef71e1c8660a08e5a1208e395654141331989c08e43e830fc401377016901845c136b56070e2837a1458e601bad14d3918288398515839254e01c0188445f57ae else 0x52ed7f60a90f02082455b02805c62350b7e01d800d0c7ca6729105af4a504fd49cc0790214dc31b1580c083525c040c8d304ac31206a84df26884da196d0ef644cc6c31b492c5f94d6e6a9000763fd65b3efdaa535bd58150c4a5718f8884183863d18a48f629a0a7d00e51b746fda91) else (if page < 29 then 0x3fc24942a002558ec43256cd89b6334011471c292339854f103c932318842015cd0084b746112e904210cad255088416628c4f124ad957d2e582192a2028d49798f5403014c29e812f4530a6949f0f6634198f92de85606544a74336056217380b24f855e65fc9a960f7973f5c1c3cd else 0x2ed8e3340d0a2536f9acb459d19244a15fd459810c0f4525d521c23c3948e5e397cbaa29655af09744f002d43ee287424e01d1c573f3502d52dc7b612a4a5c3d6d1893e285123bf809d402409a50786373ea82c123344bc021d7190944a8e2ea50d12ebca665e848c756d036d0bd4591)) else (if page < 32 then (if page < 31 then 0x86fa175869615587ce1858a8626782ba07f809606c8112046837205b8076123831208a813e0ac83f5fe77c99f627ff9f747e71ed87df9ec87d99ed77c1df337605ddc77e1e77771dddd77c9e9975addfd75dddeb7aa5e8a76e8e2305d009b0ced78b5cd4aa415686ed13904e50fadaa6 else 0x85661978656133889634d8aba2c28a322fe85e212e8a3a29888aa2978a3630d8bbe2108c762278bba22988ae13287ca22389f227a89ee27d8a6a3198a6e1c285ee2818bf62e88a2229386ba36888be37188161ff8c1e1e189aa321852a2eb84e2135859220189262618aae2588afe2b5) else (if page < 33 then 0x8ea6404913e3c8929e46a8fce4ca8fca3bc8f5647d8fb23cc8e3226c88022548b9625085062158aaa1488c3e2a58a422c5866621689ba21888663208a9a23f88f634f8dea25f8a5229c8bde3058ce62b88a162ac8c6a2fc8aa61e38baa2f48c121b48a662fb8a5a196866220e84ae158 else (if page < 34 then 0x911e4ad92d6473905e4b8926642793e646e93224a4925e39390d23a58e8e3a7901a3ba8f9e4a090b24b98fe23ee9022416908e4ab928a4108f8a3e9907a4a98fda40f90324b393b641492ba45d918a4198ec246f8f3644e92be4ea8ffe4868eb63948ed24d3903a49d9036397904648f else 0x940242591563bd915a4a89162451904a45091363e48f9646b92da3d68f724958e4a4968fe644991664b093964b78f4649892c644b927a426928e4a1))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x15a2120c41b129b0610431900bf0e50f10b10760fe04401000c0d009f0140c00ab02818716007307701e11d0700b500f0090a00080790150a108108007f09a0936800600672980ce0c90f21e402004f07b0ea0de0160750d308c08e04a1a1002 else 0x9701707114989a0350181594034175680240c208707e0e60560640d103b44c23113706603c1b91792320043960843cd01a00614e01f0d50740690917a80260250a422d0ca0d708f0f001c0721200621c41330e705c1100be1cd10e03d021082) else (if page < 3 then 0x503909208923007828d03006d04d05e28202f0cd02a0a606a04902701b0f706c15612309908a0f301d0460980570ba0cb0e20500da0630450a90c80410ae0951c50dd2021ba1c10f413929f04709d03309e44d05f0aa0d21240510e90ec05a else (if page < 4 then 0x2140c514627329e07a15e22c03f0c309c04b11e02306b06f18a02d06806e0a707c03705408305d24a0480cc04e0130940290400000030cf0ff04c00d1f114c0dc0a810903610400a1380a512811b02e13f05b0591540bc0010b915f00b116032 else 0xb808503a05808610a08807d11106501209b00721e)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x7bc3884673642d7d0e74b48f50e453021cb859b2ddd0e872c5be2956958aa7479438820c2e091484e5617e1c793f01c362c70c0e1c3010439b02f613403e1d809797e636e0018add else 0xb9c60cea053e838ba128cc0c5a13134fa22783b16eaa78abcb2ed091a2086e4d92c741343ad5cc4764a01910a509be1ce887439069d05b896cd97a0095ce44628d34311cc392ede) else (if page < 3 then 0x1b9161cc687281890d87438430e87438690e8725a1d0e1521932d475ac19c5487438341e16a2516f5810594ea23fc392ae00aaf4b10e2800e1c04872997907394261861739003218 else 0x6d0ca1d0e8743a1d0e55c3a1c8f528386a4f8743a1c8187025050e241c06d0e8727a1d0e8702126d5872721d0e28c38b70e02a14da2e6d84164e34f9481e9887439fc3d7b1ce1c2b)) else (if page < 6 then (if page < 5 then 0x6543a1d0e874391ccf34c3a1d0e24c3a1d0e8743a1d0e8743a1ccd8743a1c845443a1c4c873cc470e6643a1d0e873061d0e8743a0a468710e1d0e87421a70e8743a1cd18743a1d0e else 0x8743a1d0e87438cb0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1c2761be61d0e870fcf10e872a61cc78743a1d0e871761cd687438f90e873f61d0e8743a1d0e) else (if page < 7 then 0x8743a1d0e87244cd0e8743a1d0e87438790e8743a1d0e8743a1d0e8743a1d0e87438030e8743a1d0e8743a1d0e8743a1d0e8743a1c388743a1d0e873be1d0e1443a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e87439af0e8743a1d0e8743a1d0e8743a1c0d8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e87438890e8743a1d0e87439284a87439210e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8743a1d0e8743a1d0e8743a1d0e87190d4bb87438a6f88743a1d0e8743a1d0e8743a1d0e874021d0e8743a1d0e8743a1cff870fa1d0e8743a1d0e8743a1d0e8743a1d0e8724a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e7e43a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e873961d0e8743a1d0e8743a1d0e) else (if page < 11 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e46bee1d0e1dc3a1c118743a1d0e8743a1d0e87439730e8743a1d0e8743a1d0e872d21d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e)) else (if page < 14 then (if page < 13 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e) else (if page < 15 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8718a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else (if page < 16 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e87438c10e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e3b43a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e3bc3a1d0e))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e87439106b8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e) else (if page < 20 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e)) else (if page < 23 then (if page < 22 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1c758743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e) else (if page < 24 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else (if page < 25 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1c14 else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e) else (if page < 29 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e)) else (if page < 32 then (if page < 31 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1c578743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e) else (if page < 33 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else (if page < 34 then 0x8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e else 0x43a1d0e8743a1d0e871ee1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e8743a1d0e))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2a40d2031014d481a4052025a905380a404f9c05e027003de029013801e840c2041010e102080840234206101080668408202100ce102080840334202100c8047080840320118202100c80470810404201dc202100e80460808403a0118202100e8066100e80640238408202100fe1010807c0230404201f008c1010807c0330807c0320118c84463009802c008003201600a00223009802c00e004001900b00523009802c00e003201600a00223009802c00e004001900b00223009802c00e004001900a00226404201900ad9010806402b0806402e0159700c805c00f5c032017003fc032017003ca815406a015aa03500a8017500e805400b2a05500c80565406a01900ad501a806402b2a01900a8016a806402a005d4032015002ea01d00c8057a01900a801708144042011880140060020008803801800888024006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a003001000440180089102880840232203101080468808402200991010804401f0804401e0099e02f007801e780bc02200fbc03e011007cf008803c00f7804401e00784032011004c48124022009,0xd860d570d280cf90ccb0c9e0c6f0c410c120be30bb50b860b580b2a0afc0ace0aa00a720a450a1709e909bb098d0960094a08e60882081e07ba0756072706f906cc069d066f0643061405e605b9058a055b052d04fe04d004a30476044a041c03b8035402f0028c022801f901ca019c016d0140011200e400b70089005c002f0000) else (0x1920690248116c812408a009d2059024811e8e117a204f024811f1c09e047003e3815c09e047c7024811c00f5c092047003e3813c0920479e049023801eb813c092047ba055026811688134092045c502a811400b8a04d0228017140aa04d022d5026811400b8a04902280172812408a005c502a812408b54092045002e281340920459a0490228016a8134092045a084d68212fa084a682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407803801800827e115c105f810407f3e05f01f807e03a01b00b803d7e07f02080fefc08203f017ff02080fc0770407e03b017dc81e4072019f20390148066e40f203901af901c80d4033e4072035014c101c80d403335097cd423335088cd016807401e00e006a0320124d016807401e00e006a02400a6a03301280565e1199784465c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003b780fc05e00ffc05e02b013ca423329088ca00d003801800a404c0240045481a4072029,0xc910c620c340c060bf00bc20b930b640b350b070ad80aaa0a7c0a4e0a2009f109c2099309650936090808d908ab087c084e0820080a07f407de07c807b2074e06ea06860622060c05dd0579054a051b04ed04bf049004620433040503d703a90393037d03670303029f0272025c024601e2017e011a00ec00bf00a90093002f0000)) else (if page < 3 then (0x2a80d403a01700b00550220053a815408a015d503a81740abd40ba05500aea81740aa045ba0550228056e81640aa015f106881c40a3a20710308147881840a2011e20510248047440c2051024e10288124023c40c2051024f10288134023840a204d008f1030814409b4409a049008f10288134093840a204d024f1028813c023840a204f008f1030814409f4409e049008f1028813c093840a204f024d10278134023c40a204f026e1028813c09b4409e04d024d3c29b4f0a4d3c2834f088d3819c06e028013c09404600753819c06e02f014009e04600767817c09e00fcf037817c09fbc0be04f023ef027812c08f7c09e04b023d342934d0a0d3426b4d08cd342234c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199a05d0268116e8134096045d604f026812e92141a484d692119a48447c81a40b2049a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008,0xd0e0caa0c7c0c4d0c1f0bf00bc20b940b650b360b080ada0aab0a7d0a4f0a2109f309c509970969093b090d08df08b108830855082707f907cb079d076f07590743072d071706b3064f062005f105c3059505670551053b0525050f04f90495043103cd039e03700342032c0316030002ea02bc025801f40190012c00c800640000) else (0x58429f610a6d84293610a0d8426b6108cd842236007002000c205e02e01600a16007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c01400415e06f01800be05a02b013803d5e06f01f80c005f02d015803dbe07f02f813f7c0fe05f02bff02f815c09fbe06102f813f0817c09e01ffe06102f813ff81840be057c205f02b813eb80dc03001740b40540260072b80dc03e01740b40540260073740fa05d026ee81f40ba055dd02e815409bf40ba055026ee81f40c205dfa06102e8077740c205d026fd030817409bf40c205d02ae102e815409bf40ba05b026fd02e816c0abb207902c8067640f2059024f902c8124033b20790308167c81840b2019c20590248067c81840b2049f205902a8067c81640aa049f206102c8157c81640ae019b20570248067c81640ae049f206102c815f081640ae049f205902b8156ae111ab03580ec05802b814808c016ab03580ec05e02c015c08c016ee057023805fb817c0ae017be057023805fb817c0ae047ee057029805eaa149aa8506aa135aa03500e805c02c01540a4044aa03500e805802a8148088014,0xd0b0cf50cdf0cc90cb30c9d0c870c710c0d0ba90b450ae10a7d0a1909ea09bb098d095e0930090208d408a6084207de07af07800751072306f406c606970669063b060d05df05b105820553052504f604c8049a046c043e041003e203b403860358032a02fc02ce02b8025401f001c2019401660138010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x2f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3f40fa07502efd03a81b40bbf40f607502efd03d81cc077fc0fa07b035ff03e81ec0e7790b8de42c3790abde429f790a6de4293790a0de426b79097de42537908cde42237807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c02000f207603401600717807c02000f207403401600710207903b81a6ec0f603f01dc0e406602b00dbdc0fe07903bff03c81dc0affc0f2077033fb81e40ee073f2077039815ff81e40ee073f503c81d406bea07903a8157c81d40aa035f503e81e40ebf40f207501afd03c81d40abf40f2075032fd03c81d40e7710b0dc4293710a0dc423371088dc010007103701b00d00500187882040e2051f103881a4063e20710348147c40e206d034f881c40de069fe06f02780bf881bc09e02ffe07103780bff81c40de04ff206902480a7881a4092029f207103480a7c81c40d2049f20690328127c81a40ce049,0xc460be20b7e0b1a0ab60a870a590a2b09fd09cf09a1098b0975095f09490933091d090708f108db08c508af0899083507d1076d070906a50676061205e305b505870558052a04fc04cd049e04700441041303e503b703890373035d03470331031b02b702880259022a01fb01cc019e01700142011400e600b8008a005c002e0000) else (0x35c13209700beb826412e087d704f826412f3e09904b821f5416a09500aea825410a015b504a821402baa0b504a82175416a09d04aea826412a015d505a826412b32095042805754132095042da826412a085d504e826412b3a09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208c044004344142091008d0824411a011a1048823c11b9e0af047821f3c12208f007d7824411e00fcf057824411f5e09f048823f3c12208f043d7824411e0879f048823c10f020710308106040fa061020c081f40f20418103e81e40c30207d03c81c6040fe079020c081fc0f20718103f81f40830207f03e81e6fe179bf8506fe135bf8466fc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fbf81bc0be03ffe07702f80fff81dc0de03ffe077037817ff81ec0de03ffe07b03b80fefa179be85c6fa161be8556fa14fbe8536fa149be8506fa135be8466fa111,0xb7e0b4f0b200af10ac20a930a640a350a0609d709a80979094a091b08ec08bd088e083807e2078c0736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a0374035e0348033202ce026a020601d801aa017c014e012000f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x6082e416a0a9bc05c02d41640a404a00d3d01780b805a82c8148034f405e02d41640a404a00d3d01780b805a8290128034f505c82d406b720b504a80d7cc1760b5059df02c015e0aa053023805ddc0b005782a814c08e0177782fc15e08faf053823c05fde0af053823fbc17e0af053df82bc14e08fef05782ac11fde0af055829ebc1560a7047df82bc1560a7e805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a404400a3a41720a9014f482e4152089e90548294053d20b90548296e41520a5044f482e41520a7a90538294053ce0a9053809ea414e087013d782a414e027e705782a414f5e0a9053821f8014209e04e0260120020e10608284043c20a10488087841820a1048f08284132021e10608284133c20a104c824704142099048f0830414209de10508274123820a104e82478414209d04cd08274132091e1060828413fc20a104f82470414209f048f0828413e099a104f8264123700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c8284132019b905082640334209904a80676414209904aeb825c10e017,0xe570e280dd20d7c0d260cd00ca10c720c430bed0b970b680b390b0a0adb0aac0a7d0a4e0a1f09f0099a094408ee08980842081307e407b507860757072806f906ca069b066c063d060e05b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299024301ed0197014100eb00bc008d005e002f0000) else (0xef067832c18fd80d0066832818808c0267603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099ba0cd04681377419a0c5026ed833419604beb06d8334197d60cf066832f6c19e0cd065f403601a00c90630310111d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091920c70628127641ae0c9063eb833c18e087d7064831c08fce0d7064831f3c1920c7043ee835419a0c5d5062821408b9a0c504281175419a0c5022ea833418a085e506a833418b920c50428117941920c5042ea832418a045d5064831410bca0d50648317341920c5022e6832418a085d5066832418b0006082f81780b80580102000c105f02f01600a00204001820bc05c02c0140040808304142041808304172041c105c82840830106082e41430106082f4083820bd0508106020c105e82870417a0b9020c041820bd05cc041820bf05ce082fc17a0b9fe06002fc16c0ae04f00fbfc1820bf01fff830417e09fff06082fc15f820bf057827ffc1820bf05de082fc1760aff806002e416c0b404c00e3e41720a901cfc82e4152099c105c82a4073820b90548267e41720b5054dc82d4152099,0xdec0dbd0d670d110cbb0c650c360c070bd80ba90b7a0b4b0af50a9f0a4909f3099d096e093f091008e108b208830854082507f607c707980769073a070b06dc06ad067e064f062005f1059a054304ec04bc048c045d042d03fd03ce039e036f033f030f02e0028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xe106e83340bbc20dd0668277f41c20dd066f083741aa05de106e835413bfa0e106e8357841ba0d5066fe83741b60d5e106e836c19bc20dd06d8357e01c00d906b0350130058f806c83581a80c804c0163e41b209902cfc8364192099f90708364133f20d906a8267641aa0c904cf083641aa0c9f906c835c133f20e106c835f841b20d7064ec835c1aa099d906b8354193c20d906b8357841be0d906bfb03781b00d706903180adec0de06c035c18c09602b6f835c18e097df06b834c12ffa0f506e8357841ba0d906afa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80dc06c035418809402a6e835412a055dd06a831412bea0d906a8317741b20d502aee83641aa095d506983140abb60d5069814fcc1b60d5069f9835c1aa0d38083c41c20d1f106882440a3e20e10688147c41c20d1048f88344192051f10688324123e20e10688327c41a20cd048f883841a20cdf10688334193e20d10678247c41c20d1067f8834419e0c9f1068833c19bdc0de068033c18c08e0276f833c11e04fef06f833c09fde0cf063823fbc19e0cb047ef833c19608f,0xd200cf10cc20c930c640c350c060bd70ba80b790b4a0af40a9e0a6f0a400a1109e209b309840955092608f708c80899086a083b07e5078f07600731070206d3067d062705d1057b054c051d04ee04bf049004610432040303d403a403750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0xf107703b01d00d005801c2000f107703b01a00b00384001e20ec07403401600708083c41a2071f107483440e30107883a41a3e20ed07481c7c41de0d1038f883bc1d2071f107783a41a30107883bc1d3e20ef07681c7f81de0ea073033815c06ef1077833c15ffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb057f883bc1d60cfff07883bc1d7e20e905481a7c41d20c9054fc83c41d20a9f10748394153e20e907382a6000e106f03701b00d00507083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1c20d90508186020e106c8287841b20d1030f083641a20a18083841ba0a1e106e8344143c20dd06c8286020e106e8366020e106f8287841be0d1050f0837c1b20a1e106f83641a3c20df06e8286020e106f8377fc1c20df02ff0837c19e05fe106f833c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833ffc1c20df06df0837c1b60cfe106f836c1aff80e006e83681a809c02e7e83741aa05dfd06e835413bba0d50668177f41ba0d5066fe83841ba05d,0xd7c0d260ccf0c780c480c190be90bba0b8b0b5c0b2d0afd0ace0a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e6078f073906e2068b063405dd05ae057e054f052004f004c1049204620432040303d403a503760346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000)) else (if page < 11 then (0xf481a3c2060ef837bba0dcec8163ae0d6ea8153a60d2e883439e0cee681339604ae483238e0c6e2831382040df80fb720b8db82db5e02ed480a34e0a6d0808332098cb825b2a014c882431e08ec48022000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b20d706a034c1a00cc06583281900c70622020f10708206020f10708306020f90788206020f90788386020fd0788306020fd0788386020fd07c83c6020ff0788306020ff0788386020ff07c83c6020ff07e83c6000ff07d03d81dc0de03f4001fe0fa07b037817c07e8003fc1ec0ee06f02f80fd0007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fe0fb07981effc1fa0fb06dc001f20f607a03a01700788003e41ec0e806c02e00f1fc0f807b83c81cc0b603b7f83dc1ae077fc07c03d41e40e406a01d3d41aa0b503afa83941aa0b5fd07a835416bfa0f507282d7f41ea0e506afa83cc1aa0b5fd07a83cc16bfa0f907a83ce000f107703b01d00d00584001e20ee07603a0160070,0xc9c0c860c700c5a0c440c2e0c180c020bec0bd60bc00baa0b940b7e0b680b520b3c0b260b100afa0ae40ace0ab80aa20a8c0a760a600a4a0a340a1e082607f607c6079607660736070606d606a606760646061605bf0568051104ba0464040d03de03af0358030102ab027c022601f701c80199016a013b010c00dd00ae00570000) else (0x7883241820710248107c418a0c10388114083fa0f105981f40e2033fd07882a40fa071014fc83c415207903880a7c41b20a90388164053e20cd05481c409a029f706482a40ee049014f8832415207102480a7741920a902e8124053ee0c105481dc082029f506082a40ea041014f8830415207102080a7841820a90308104053be0c1054817c082029dd06082a40ba041014e6830415204d02080a7241820a902481040538e0c1054811c082029f105a82a40e2035014f882cc15207101980a7241660a902480cc053e20c905381c4092027f107082640e206100cf882a413207101480672415209702480a402f820a904b8104052017f106482540e204900af8830412a0710208057c415209503880a402b920a904a8124052015c1054825408202900afe83c412207d0388047e41e209103c81c4023e20e104881c40c2011f106f82440e205f008f8837412207102e8047c41aa0910388154023e20cd04881c409a011f106482440e2049008ea83241220550248047341920910268124023960c9048812c092011f106282440e2045008f883041220710208047241820910248104023e20bf04881c407e011f905482440f2029008f882a412207101480472415209102480a40238a0a90488114052011c10548244082029008df82a412203f0148046d415209101a80a4023e20a704881c404e011c10538244082027008f8825412207100a8046a412a0910148054023008403fe0fefe83f3f20f8fa83d3e2070,0x110f10c6107d10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x1a80a404b7c07e01fbe01f00bfc02e00fba01d00aed816eec0771a00d9a00d002cd0088036200d002c700b801e700b801e3803c00f7007801e3802400f1404a0058a015002ca015002d401a0058a009002ca009002d401200587003c280178017811bbf771b6f621ac7f816c07e01b7e02d80f8036f805b01e006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b6182d806d6c04301b6002d8080036b605a00d80696c0ae01b00bad8146036b601b008ed813003600c5b024c06d6c09001b0042d8116036b601b002ff41e20e103e81c40c3e20dd06781c40ba04ffd07883340fa071026fc83c419a0790388137d41e20cd03a81c409bfa0f106481f40e2049f106e83240e205d024f8833419207102681275419a0c902a8134093fa0f106081f40e2041f507883040ea071020f883841820710308107c41ba0c10388174083e20cd06081c409a041,0xac50aa50a840a630a440a230a0e09f909e409c309a20983096209420921090208e108c0089f087f0860083f081f080007eb07d607c607ae0796077e074f072006f106c2069306640635060605d705b5059305640535050604e404c2049304710442042003fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x23c112087c504a82171411a0859504682171411208595044821634112085c20510248114086042438217d81cc0a7dc0e6033ee073029fd0368137881b409bf40e206dfa06d035eb02580afd81ac057dc0ce027ee067023f7034819f4819408bd606bbe05b025fd01e80d7e810407b0407a01d8203d01afd01e80ee080f4077ec07602bec06602bfc076033e2031008f102080c6080c4023c4062029c405201182031014f101880bf10178046080c405f880bc053da06dbd01eed006ed01efa00dda0259401be8097680c71006fa031c404bb405758036b012d580af580bc057d80bc0574a025d404a005a404a005,0x76e074c072a070806e606c406a2068006370622060105e005bf059e057d055c053b051a04f904d804b7049604750460043f041e03fd03dc03bb039a037903580338031802f702d602b50294027402530232021201f101d101bc01a70193017f016c015801450132011e010b00f800e500d100be00ab009600750055004000200000)) else (if page < 15 then (0xeb06582afbc1d60abef075832f9c18e0a7f7073829fbc1ce0a7ef073831fc81d40e60720308145e60e7fb06d834f6c1a60cbdf06d832ff417a09dfd05e82d7f41820bdc105e82770417a0b5fd05e82eef41760b5c105e82eeec1660abbf05d82aefc1760b3f105882a7b01780b00550290119da08ded05ede8237b414b4a08dbd052d58236f4157560a5eb05782aeec15e0abe50548296a414a085b505482977c17e09fbf050827e8413e08fdd04e82567412a08da104e82576817409e04e0248115b60bbbb04fdd82773413a08dcd04682167411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c112087,0x84c082a080807e607c407a20780075e0715070006de06bc069a067806560634061205f005ce05ac058a056805460524050204b904a4048f047a04650450043b0426041103fc03da03b80396037403520330030e02ec02ca02a80286023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x2f00f804001e40ec07402a8104033d00b80548298110028f107403601aa0cd06482200914806401e40d00570278124032011a603300d805c0268124088011ff070837c17409c049022ba01840b805782a41440920450220051d00b805802a414808701468033c15e0910460220021920c2054828812408a044f4036019e0cd064822010a048e106082f81780b80580102000fd07d03d01b807cde05f028013e0960475a02600e805801e00e006a0240100064028008c105a82a414c0880147e83841bc0d806802800c1c00c004001840b805802801040780380180082800c0040010407c038010460130061024810407001900b00231814c096047022010fe20e105002441180880084001fe0c105e02e015e040e106e835417409e049022af80fc04001f40f407402e6102a41440990490228113aa0cd05202501100850025f02c015e0aa053025c10e02ef406a82f01700b504280d2c00e004001fc0c205702801240414906601b00b80500268110019e80b805a825011a0348003c41dc0e806801c29a0c803401600a00490220023081520a20490244114089f107703a01a00be05802bc11c0700177903c41de0e406102bc145fa0fb0758278138092045520190068030815c0a004f0248023b817c0af053023805da00a004882381100109702b80dc030017809804a00ef405c02d416409401a5801c008003081540a004d0100066c00e003f81e40c2058028013c041fe0fd07d82781380920455801c008003081780aa0500104001820b805a82c01400408003c41d00cd06482c00e10007883b01d00cd06482c00e14006001fc0fa04101f00c00410007883a01c20cd05801c3b81b40be05802bc14c09e04e024805d0006082f816a0a90206e034019a0ca0620133cc1a60b3f707982cfd41e60b3fb07a83cfdc1ea0f3f10768337f41e20edf10768397c41da0eb,0x155614e5149c143913c81364130e1291123b11e5118f112c10d6108c10430fac0f630f0d0e760e1f0dae0d650d0f0cb80c620c0b0bb50b5f0afc0aa60a3509d10988093e08da0884080707b1075b06ea06a1065805f405ab053a04c90473040f03b8036102fd0299024201c5017b0132011000ee00cc00aa00880066004400220000) else (0x5d22d3828813c02200f5d02d382880455501140840050012aa022810c00a00363830782d806d8d8c1a0b601b68a3308308085a20cbe0c20216ee36283680b5b6c1b405adb46b3d6468bcc0639cbc637c1c5d3c185d180c3dfd80673870b4ed204400230012008003681400820380100044011a00c2054828814009d0488043941b80d5068033411804c8c02600b003801a8080032011002df01f808003f81f40e805b02ad002000c105e02e01600a004000f0070019008de02e016a0a404a01f40f2075c004c02000b004902080f007001900a0046900c803401600aa050024804400b4c06601f40b605002781340897107c02000f20740340160071c20dc05282741320948c02600b005701c0080032011003f402e015208d04400a2f00f804001f40f206802a81240710007883b01a00b003c81a40937807c02000fa079034016006a0198003fc1820bc0578280081f20c905a82c01520880147c83c41c20cd05481c3fc1f20e106c035c18c09602b7f83e41bc0d806b831812c056e805782a414808804380a2c00e004001840b80500248104033e20c905002441180880087f83c41c20dc06b8280132060f405e02d415209904a00d2800c0040010407803800c8047581a27f81be0c9063827410e05ef107703b01a00c905481c3fc1c20dc06c03401400608003c41d00d005e81c38419a0bc05002741290007c83c419a0c905801c3fc1ee0ea072035c1840a2b0038010007d03081540a002000cf883701aa0cd0648230099b00d705002641280880438063841aa0bc050027410bf20f1074038419a0b003853019805c02801340940448c02600c205501c00d40400190047c030010007903b01d00b004101f00f0070030,0x139f1353132112e212a31271123f120d11db11a91184116c1154113c1124110c10f410dc10c510ae108a100d0faa0f540ee30e7f0de70d840cfa0c890c250bc10b780b070abe0a4d09e90978092108cb0882081f07bc076606f5069f063c05e60582056a051404be0468041e03d5037e032802b7026101fe01b5015f010800970000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x7c038010007903a01a00c20550280134070020f807002000fe07903401840ae04d01c0083c419e0b005782a814c0910177f02d815c04101fe202d41280910440217f41b60d806b835418809402a5801c008003c81840ae0500278082c00e004001e40c205502801340419e0c906102c01440a004902441140880084001fe0f207883b01c80d006102c0144070fd07a03a01ca0c40526c03541840a2050027c132092048823c1140188003fc1fa0f406a82e813c09c04902280f9dc0e905f02e41600af05502a405d600af055029811c07f02080fc05da80cc05a01d00b805802a814009a04401e00e006a0148003c41d80e806482440e140060018408203e01e00e0061fe0f907b83a81c80c20514001e20e806482801220880380042000f107403401600a004882200e0010d705c0280132094044006310148094046022010bfe0f207883bc1c80c20514001fe0f1076039c1600a90385f81fc08003f81d80bc04f02080bff41ea0ea07303541840a2ff07e83d01d80dc05e01f3ee07902bfc02d010007903a01a00b003c01c00d4048014ed06802801220880087e83ec1cc0e4061028813c09c049022ba01ae0d006783241320880247603141780b00550216000fd07783b01cc0e406e03081780a203e7403541a00c90630220091fe0fd078835417809e04e024811407ca082b80dc03e01800bc05400e9a02d00fa05501c00d4048019bb81c80d406603201080455f03901a80cc064021008aa607203501980c804201149c0e406a03301900840228b81c80d406603201080451105d01e807c03c01d80c80557d03600f006002a01200322206c01e00c00540240064d40d803c01800a804800ca081b007803001500900197d043011804c016007002000f11043011804c016007002000f4f043011804c016007002000f41043011804c016007002000f110420110048014006002000b410420110048014006002000b190420110048014006002000b0c080e0d00287bc3b505f00fbb41c582f0079c50d841600308b443106c01624d116c1d00de034017b38187829004926c1d806c,0x17ef175816ce166b162f15e61583151214a11417138c134312ac122111b11141109010390fd50f7f0f0e0e900e3a0df10d9b0d370cc60c700c1a0bf70b600b170a9a0a3709ee0963090d0890082c07c80771071a06c3066c061505b1055a050304ac045503f1038d032902c5026101fd019901670136010500d400a2005600250000) else (0x1b00c505c028013208500c6e033c19a0c40558133fc1f20f107403601ae0b803c70033018007903081540a004d02481040700208802400a00200088038011d00c205c02c01520a605202881320920454e02640e004800c0042000d006082e01600a00488220080010fc07603801a80d0066831013808c02e0133f01f00f207203501780b805a829012807401a6d02fc16609e04e02481153405a01f40aa03c01c00d4052014df06c035c18e0c5050026411008500c4e02440e004801c0060021f80b404001f40e806c02e00f00700350120053c419a0a00488220021e40f107683981840a2ff07c83c41d00d005781c3601a00c205c02c01440a004c824812208a00c0043e013807002400e0030010f10708308144099049024411808a00878835419a0c904601f40c205dc720c202d0108075e20cf05f02c015e0aa04700bbc41d00d806783241100870247402e016a0b00548298111880a904a0230110085d505e02e016a0a404c81f40f2075f807403801a80d0064831013008802c0123660f305af0033010007d030817809e04d02200800190007f83041780b005000fc0430007f83b81d40e406f035c1840be05101faf00f804001e40e806802b80e3541920b5048822010bfe0f107603841a00b005781c3541780b805a82c8148034a603300d805c027813408800cfc07c02000fa07903a01b00d005c02c00f00717d07c02000f207403401600710007e83b01aa0cd05e02d40f9fe0da06082fc1380920456d030417e0af04e0248115ec0de06b83181720a104c815bf41d80b505802a8118085d8050026412808f044021c031d00d506803341920990440123a01b00cd06483081600a204902441140880240043e018008003c81d00d005802080f00700300106002b810006e02080f8070030017809804000eb0038010006102e016009e020d005e82801220880087e83e416a09904280d340160091047022010a010f406e03601ae0d505d027813809404902280a9e80dc06d83601ae0d504a01535c19e0a604b0244110087e006002000c205e02e014008203c01c00c0041c00cc06001e40c2055028013408804101c0083b01780b505802a8122085e806802e01600a9048822010e02800853019805c0280134088031fe06002000fe07602f013c0820380178083fc1e20ec0740340160070,0x1a891a3319ea198718f01899180f17c6174816be162715d1156014e3148d13f613ad1364130e126a12141197113410f51092102f0fd90f900f200e960e730de90d850cfa0c960c4d0bea0b940b300a990a3509d1097b092508c2086c080907a60702066b05d40570052704de048803f1038e033802a1020a01b4013700e000560000)) else (if page < 20 then (0xaa808a04300bc0520270054001fa0fa076037008203da003000fa07902080e0060020e805c02bc1520a60520223b817c0bd057823805d550220090045013c09203001000440155501140490088028013100480140040017008802000f700b005582a414c0880147703b417c0af04700bba01b00d506683241220880247403081520a6052028812409104500a220090026812406002000880233c19a0c20548288140092048822810f7807c02000fa07903b0160070035a4032018a0580280134092046004500180080030810407c03c008e082e016a0a404a01f40f2075fc07c02000fa07a03c81d80e806c02c00f0071ea0ea07303541840b50517d03b81d80eb06783341776104801400400110070023d81bc0d706a831812c0569a02d00e805501e00e006a005f106483081700a9052028812408a0144001c20dc06c033c140060e106e02f013a099042fe83c41820be05001038181e40e407103501a7a01ae0d006683241840a204c8248114048ae04f023c114089043004401dc20d0060824411808800846013005801c0080032014003c001fa0ec070835416a07cd006102bc1440a004902441140880086802c014009104402140217008003c41dc0ec06802c010006e0360140061980c803601a00b80580280134092011002c001820be05c02800810007e83d01b80a0048823811007c0085f01f808003e81e40d805c01ae802bc140091046022010f5502900c804501a00b0050027813409200a004554045012405200a004c4012005002480c0040011002ea8310152099048822010b4c06601f40d805b028013c09a00ce006002841300900104001fa0f407603841aa0bc03e5801c007d03c81840b00500268083841a00cf06682f416a09e04e024811808a0264001e20ec070833c15e070be03f010007d03a01b00b603ce0607d03d81980c803b8003841bc0d506802800c1550220090045014009e0300100044014008b805802a414808f04380a2aa02280520110050026300a104c01e40c203800c805001155011402900c80280135501520a704500bc04e00af207883a81d20c2054828b541920a4046022010a015be03f010007d03601840aa035,0x18e01887183017cc1776172d16ad166115fd15a7155e14fb147e141a139d132c12bb125711f4115d110710b1105a10040fa00f230ecc0e830e3a0dee0d640d010cab0c470bf00b730b1d0a8509fb09b1093308cf087907df0793072f06d90668061f05bb054a04b3045c03f803ac035502c80272022601b50169011000ba00640000) else (0xf806002000f206802c015408203501800834015e091046022010e010cd06482c01400910440043a01a00b805802a4148091046022010e010c803401600a0049022009002800c0040017e016807d03c81c40d005801c00d40480148803401600a004602200a003001000440180088802400c204d02080c0022008aa808a0248064014009ec070835419a0c404881323009803c815407003500c8058011d00e106c03341920880428123341920c2054828812809204502162009003881340400110046a03300fa07903881600aa050026811002800ce106682c01400910438043c81e20ef072033c1840a2b003800fa06102a814009204101046013005701c00800320140045801c007d03881840aa0500100066c00e004001840ae0500278080033d80bc05802a81480a104ec001e20ec07083701b00d0067832c1600700304001e20ec074033c160070a603300fa06102781340920058003c41d00c905282440e1d00d8066832418c088024500180079038810406a0300105701c40a004f01f00c005e02601000440180088003f41e80d506682f00f9dc0b005782a815208e04380bba01c20d8067832411008702444012004d02480c005e011003d54088024011404f018008002200c0050023541a00c906302200f2069014fc032010007903a01a00b00500248110070008e106f833c17409c049022bd01aa0bc05c02d414803400ad0018007d03081040700300107f83f41d80dc06a82d40f8075b00380100079030815c09e020008c401c20c1050814002200e00452019006802c0134092011002fa030416a0a904a00d3a01c20d70680324110087024554045006402200a004d801c0080030816c0b00500107003000fa06102c01540a004101c00c00415501aa0c905a824411408800500125c0ae03700f806002f00b801e3009802a812407002000c80163009802c00e004001900b0017a01700af0548290110087cd064830816a0a204c8248114085a003000fa07902080c00400198c02600aa038010006402c008b805782a414808804380a2800c003e81e408203501800835419a0a904c822010baa0cd0548250110085ef076839c15208801444012004f02680c0040011003f7839c1700a904400a3a016a0b00548298132088,0x19c4193a18e4188e1804177a16f0165815f415a8155214e1147e140e13b7132012ca12741203119f112e10bd10670fcf0f780f140ebd0e670e030d6c0d150cb20c4f0beb0b5e0afb0a640a0e09ab094708e40873080f07ab076206ff06b3064f05c5055204ee048a042603d0036002fc0298024201de0195014c0103009f00560000))) else (if page < 23 then (if page < 22 then (0x22809402a00d00380150026a833416a0990440217b01b80d0066822410a04cbe05301f80cc04001f40d805b028013407800cfc07c037410007d03c81b00d005502481040716a416c03600f5301d00d8067832418808803601700aa05002681200190007e83d01d80bf05e027813809204501f25011004801a00a003801800a404c0200088023fc1e20cf0668304160070e006002000fa06102c014009a04101c00c00419e0cd0580244118088008003f5419a0b5054822010b6007e83801ba08003081600a0020ff06082f01700b00500103fc1600af054828012208804380b8021fe0fd07a03b018209e04e024811407cef05b029c14408f01353019807d02a8134092011da06082f413c0920456402400d005802a813409203001000440119809003e815409a04901800800220088003c41d80e8070833c1600afe806102e01600a9052028812409104500a3541780b805a82140ea034f1070830416a0b005482800814e06701fc0ee06e028013c08c03f0077603841aa0cd06482440990007403041700b005482801100400145c022009004001c40dc06802800c00400110047083701b00d7068033c140060ff07083041780af0500103fc1e20e807083401600af0385e01f008003f81f40f205702a80e2e008003881b80d004d0180047a01820b505802a4110028a403200d005802a81340920110047e83c41c20d806682800c1d00e106b833c1920990440123a01b00d0064830814e0a204902281100840246402400f206802b814009e04901800bc02200c0047f83c41c20d806782800c14c06603140fa07102a814009a00ce6067032018e0c2044813c0937c0a003f018008003f81f40ee07403601040780380185c010007f03881b00d005002780c3041780b8058028010207d03cfe83d40f2075fd06e81840bb7807c01f40f20680308160070035be03f00fa079030813406b8e0b6057029c144026cc04801b00b805002681100600200088023541920a904c8230110085f1070830815e0a905102801240910450043f41e20e106a82d40f94006001f40c204101f00c00419c0bf053823c114086007520190068030815409a0490044c02400c204901c00c00320160088032900d5066832018a06802c0140092008a0030010007902080d4060020f8060024010007903a01a00b005002080e00400110047483501900c506102100aa049,0x1b161abf1a761a20198818f118bf180d178216ea169415fd159a155114e0148a140d1390134712f012a7121d11a0113c10b2105c0ff90f7b0f250ea70e0f0dac0d560cf30c820c1e0bc80b570b010a9e0a070963090d089c08390787071606b30684065505e4058d054404ba046403da0391032d02d7027301f60178011400630000) else (0x1f20f105a82a410e028e0064024010006803081700b00500248080022008003f8833c19a0a0048822010f41042013409203500c8017f019807d03c81540a004d0220104019ec07e03b81c80d406603201580840360116002b810007f0278104078030017809804000e88038414209902800c002200c0047c03000fa07903a01a00920410180080033780b5054826412807903a8156000fd07883841b00cd0500182d811a08502600db5019007d03c81a00b0055026812402801100453819c07f037015c0a004f024803aaa039816c0ae054829c11408601b6603200fa06802c015409a0490088022000fd07883841bc0cd050018307830816c05a02100e806d2e07f03c41de0b6057010406c03001780a804d2e07883bc15c07f02080c005e02a0134001c20de06e0340132060fe077033418c0b604701840be036c804801e40d0055028012406002000880170015c08003f81c408203801800bc04c0200077083241520990488238118088f807002000fe07903401840b005702680d4041c00cc03e81e40c20500268124088020008fc030010007d03c81a00c205802080d4060020ee066831816c08e03f81840be0369702b80fe03001780a804c00ebb03d80fc077039015808e036aa80c8048022810c06802c014009204401800bc0400110057c030010007d03c81a00aa0410180080033f00d405b01840b2036fd81fc0fbf80c803e81e40b0055026812408c0410088022d810c08401b7603701a00c405b0230098036f806002000fe07903a01600ae04101e00e006002f880134092030010004401c008fc06a02000fa07a03a01700b00550220052200900388134060020008803bf019807d03c81540a004d0248104019f80f807a83901a80bc05c02d414809403a00d3841be0d705d027012408ac804801a00b004d02480c00400110040016f20c803401600920460220022f00f804001fc0f2074034015c0939406a02d013809604201d007803800af806002000f206802a81240820350180083ac19a0cb05d02781380920454401c20a104c81340920300088022d4027012408a042013401a00aafc5550495dc0b403a00f00700155f02d00e803c01c0055740b403a00f00700153f02d00e803c01c00545c0b403a00f00700151502d00e803c01c0055501a80b403a01700ac04401e00e002bf81f40f6066032010804401e00e002a2809402a007003001500245812c05601b007802e006,0x1bb11b681ab71a611a0a198d1903186c17fb1771170e16aa166e15d7156614f31476141213b9132112a3124c11dc115210bb10580fc10f370ea00e300dcc0d680ca70c1d0bd40bb10b1a0aeb0a8809e4098008f608920815077e0728069e063a05c9054c04c2045f03ee03880363031902cf0285023b01f101a7012a00ae00570000)) else (if page < 24 then (0xbc03e0100079034015406a019f406c03541a40cd04a01534518dc1840ba02100ebfc1820b505802640c2021008f3030816c0ae054829c14409e04e0248114086003c001fa0f407602f00c205d026d54048823c11404f007802b8019808003601840aa0500268124040005e0066032010007103401840b8058028013c09a04902200c0019c00cc04001e40d806102a814009a020002f8833c1840a2050024812208a04400438019807d03c818409a0490100017c41c20a00488238110010fd06682d41600aa0520233e01c008003f81e40e806803081700b005702a80838019008003e81a00c20550280124088020003eb030816c0a204f027012e092045021806df80e003e81e40c20550268124082020f107603341780b0057829c1480910440043981840b605702a414e0a204f027012408a04300dae016a0af054822010803601478833416009104702200214906002000f204101a80c00414806402200d0058028012408804201400880300100050013801980c004001b00c205c02c014009e04d022010407803801058419805c0280134088031c804301a00a0049023011004c016007002000ff80f804001f40f206c03401700b003500cc001fa0fa07303701840b505101f38419a0a904c8244110010aa80f8064022810007903b01a00b005002781340920380050022000f107083601ae0cf0500182200f10708308144099049022810a04d02480c004001100453019807d030814009a0440067f83c41c20dc068033c132060aa80b504c8244114088026812408a00aaa80c405a826412208a0440028009c00c003e81e40c2055028010407003001050419006802c01400920300100044018007a403200ea06802e81600aa05002480235c19e0a604c8238110087ec070835419e0cd0620230099f80c003e81e40aa04d02080e0060020ff078838419e0cd063023809dc80cc06402d013c09a04b02100e804401e00e002bfc1e20e106682bc0e10007083701b00d004c8104042011c6e0da06102e80fe07d03d810b601840b80538288140099049022810e018ff078838419a0b005781c2f20c804801a00b00500248080022008003fe83c41d20e106682d41520a204281f3e018008003e81e40d005802a81040700300107f83c41c20dc06c035c1a0060f406a82f016a0a904c80d2000f107703b01c209103870033010007d030815409a04901000471c83080fe07d03d810bd01c20d806a833416a08502a55406402d413209504501a00b0050024811004800c0050022fa0c003e81e40820380180082980cc03881700aa04d02480470010007f03c81d00d005802b810407803801800bf2012006802c01540a00490180080022005,0x1ea41e401dea1d9e1d3b1c971c331bda1b501a8519fb197e190e18b8186217be1727169d1620159614f2148f143913d51316124b11f4115d10d31062100c0f3e0eda0e1b0db70d540cd40c610bd70b4c0ace0a780a15099809350892084907d8077206e806920607058a04f30490043a03e30366031a02b701f60192012e008a0000) else (if page < 25 then (0xf806402d010007903a01a00b005002480f0070035012002000b9006802c014009a0490120050010005c605782a412c091044021f5c1aa0b804c822010e03500a8017fc1fa0dd06a830417e0920457e835414009d04c82475816c07f03c81debf04401200870280124060020d806b835419e0c605d027813809604902280ad7905700f806002f013009401d880a404e8264110085ce05b028813c09c045021810a04902380db5016809c04a824811408402af603a81c20c105e02e01600a70520230114040c803401600aa05002480d4048011002e401a00b005002481100480140088016980cc03601700aa0500268016680b403c81d008203c01a8090029fc0bf05d02d815c09ee7054829c14409204502135c1920b8050026411008700c7c02d010007903401600aa0350188067e016808003c81d00d005802a80f006a02400cfe03801a80d0066831017a09c0308154099f80ec070035019e0cd062027012208c0308154099f00b404001e40e806802c010406a02400a70024010006102a814009a0490180080022008e806082a413208501453819c07f03881840a004f023003ba01a00c906302200aa0480228017801a808003a01840b805802a814008802000a7e038010007d03c81b00c205c02c014006a020fc07002000fa07103081600aa0350100046d4132028be82400a004f0180044018008003c001c20dc06c035c1aa0c4050025c12806002a7c032012008003c81d00d005802801240700300088030010007f107082801220880428043ec15c0ab0454001e20e106a833414009903055406702b813c091047822810c04f0056402400b00500278124088020008802000fe60d806b83541880b504a0153741aa0cd06082fc15e09c049022b8012008003f81840b005002780bc0400110047a83981aa0c205a82bc1560a28003f41e20ec07483701840bc05a82a414409e04e024811407cbe03f010007d03a0170063f00c804001f40f206802a81240880350100064010007f806a02000fa07903401840b005502200d4033f00d404001f40f206803081600aa04401c00d4033c00cc04001f40c205e02c013c09a0440064001e20e806802c00fa06dff07883b01d00c105781c3c41d00cf06682c015e070f806a02000fa07903401840b005502200e00297004001fc0fa071034014006002ff106683041400910470223c41aa0cd06082d816a07c01b7c024010007903a01a00b0050020806402200c003df01c20dd06a82000fa07403600f3701b00d706a83101820bf05782701280920450153a817e0ae055828811555011408402a812408a00a,0x1da81cdd1c601c0a1b9a1b371aee1ab21a4c19b519511908187e181b17841707168a162615b5156c151614b31436139f1315127111e711501107109610260f8f0ef80e6e0e4c0ddb0d430c780c220bf30b8f0b0f0a850a2209b2091b08b807ec079506e4064d05a9051f04c80472041c0385031402be025b01b7014600a200590000) else (0x1b00d506102e01520a2050026411408600c4001e20ee074038419a0b0cc043804401b11060020008203c01c00c004110057823c10e0500180044018008b605a0104072029b605802bc1540a6047010407e0360174d016807d03c80d4052014ff07083601aa0c105c02c0140092045018008171042013409202400a002000b0007883b01d00bf05e02c01480a204602280e1e20e106c032418c0a90440122d010e029012c001e20e106482f4152070f806402000f207403401600a004902200a4033d00d505c02c01520a4050026412408700c7c030415209904001e405110048014009e02f0088030011f80c804001f40e806802c015409a04901e0044011f00c804001e40d0055028013409203801a80230415209904402000511004800c004a02000880380114806401a00b004f0248044010007d405a027012a08400a4d4120050018004401c00c0046082a4132061014440120061024810402200c00457e07883841840a204c824811808a0087e038012008003e81d00c205c02c01400780200088023f01c009003e81e40c205c02c014006a0200088022c20f803e81e40d006102c00e006b9009003401600a004f0248080022008003d8419009003401600a0049010004400f35042012408802400a004400b0007e83e01a80b405482940f80790308177e01900b404001e40e806802c014009203c01c00d4048015002ec02e013209604a022006a015002fc02d010007d03c81a00b003801a80900295f8220090043814005e0200050022aa044012008a02800bc04001100500238019008003e81a00c20550248080022005fd07883981c80d5061030414409e04e024811407cf805a02000f206802c01540820350120016900c803401600a00490230016d010007903a010407c03c01a80c004802000a58419006802c01400920440047883241600a00488238118088bc83f81ac0b604001fc0f206e02f00fb5016807d03c81d7501680a204f027012a0870427e038010007d03c81840b005002680d4041e20e806c035419a0c90630223801980b603e81e40c204901b008000b7e07f035816c08003f81e40dc05e01f7e03e01c80dc06c03541880b404a01d00a97807c02000fa079034018406a019a403d01b80d806a833419009403401600a80500248022680b404a81f40f20350120066000fd076037017807903a80d6d3027003974014409e011007a000ff07083601aa0c105f82801380920450182000e106c035c1aa0ba05002781380920450183e016807d03c81a00c205801c00d4048014,0x1cf91c6f1c181be91b851b141ad81a5b1a04196d19091871180e17df178816f11667161115ad15091472142913c51354130b12a7126b1207118710d610320fc10f370eb90e550dca0cff0c8f0c050b920b120a8809e4095a08f6085f07fb0798071a06de067b05f1058e051104930409039802e60282021e01f901ba0122008a0000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0xf107603a019e0af04881c3c41c20a00488238118088f1070830417c0bc05c02835013809804a82100aa019e406a033018a08402a81364c0a603300d805c028013d1818c06602b013808e006d0054827413209100873035819c0c7043011b9819c0c8063821808dc80cc0640314108044a903480e405a02a014f3815c09e047821801d9c0ae048023c10c00ed605b026012e08600b5b0278130097043005b3813c090047821801d0107f03f01f00e00606683241840a9051024811408502480a402b7104801a00a003801800a4048011006002000fb00b805002641100850108056aa052019008503401540a004f02480a4015f80d403e81e40aa04d022010406a019ff07883b01c20d006782c00e1f80b403c81d40abf80f804001f40f206802a813409204101c7c03000fa07903401600aa04101c00c0041f80f804001f40f207403401600aa04d02080e3f01a808003e81d00d805c02c015408803c00a5c029c14009904a022010e0188803c41c20d1018008002200c0045f01f80cc05b01e40aa04101b5f419806c02e013c09a0440065f01f808003e81e40e205c01afe83c41c20cd06102f01600a203e01c2aa032012008a034015409e049018008002200a004001fc81e20eb07203081600af053028811c02ecf06682bc1400910445540a0822810805502480d402200a00455405a022810807402a812407803801a809002200afd07883841920a902480a6f80fc04001fc0fa07203301900b405502100f007402200f0070015e20ed07303541840b805a829014409401a44410c04f024809802c011004001ed010807d03c811006a02900a0030010005f107082641220880428042000f107403541a00c205c02d415209404401c0069fe0f1074038419e070a403200d00580288134092046004444190068028012408c0440047203501980c805a02100e805602200e004401fe20e106c032416c0a9044021c0ac04801b5f419806c02e0134092044008f883841b00d506482a41100850244001fa0ec06f837013c09204501e40ea035ef06702400bc050027813408c02f0088030011e20e106c031816c0a9044012006de20e106c035c1920a9044021c0910007e83e81b807903a80d7f41e20e106c03541a00a00304001e20e106e03601400510248046000ff07c83c41de0e807203601aa0b8043f883841b00c906202a41100488003fc1ec0ee070835c17c07e,0x1b5c1b061ab01a5a1a0419ae1957190018b7186e182517dc17921749170016b7166e162515db155114b9145613c9134c12e912ad122311991102106b10080f970f330ecf0e6b0dee0d3a0cb00c670be70b400aea0a1109870916088c08360791074806d7067305dd055304ef047f03f4035d02ed027d022601c3015200c700640000) else (0x3f41e20e106a834014009903070833c15e099048822010b10028013406002000880380117807c01f40f206803081540714806401c40d005802a8134092007afc0f107083081520a2049022810a02100857e08802400a004f017802000b5f81e20cf057822010a010d004882381100610108067e01d00d506483001600a9052026012208804280e0051f008404001e40ec05802a81100700350120030010005aa8110028013c06002000880300140080025a02600fa05802a80e006a0240100064011f80e006602000fa07403081600a004d0220083f01c008003e81b00c2055028012406a020f1074033c1920af04882200e0010e106d834019e0cd06201329c0f107783380bc050027811801dfa0d5068033418808c0264441b00b804c825811008402200d404800c00400166010805802200e006a02000c8044010005fd07983b01c20b505202500f8034fc06601f40f2061026811006a011ec06d02d41600aa04f024812208a042f883bc19e0c205b02a414e0a204f027012408a003f6038419e0cd05782ac13c09c0490228099c00cc04001b00c205c02c014009a04901000174016009104602200c202100cd5408c02600b003801a8080032011005001ad00e806801e00e006a0300148098028008afc1100480140060020006001ee012e05702000e206e034014006002f013003b77030814405a02100e804401e00e6002b810007f038810407803801800bc04c00eb003800fa06102c015c0a001f008ea82a4132091044021408bfa0ec05d82c015e0a40467082a4132029e907082a4132029b5054826406a019cc04e024011a084f205d02d8166032ea05982b81575500140060027782fc15608afe07b81e40ef7e0bb02080ffa81740ae055fd82d8166032f107781bf6413206102cf0033018008003881840b805802681100820380105002000c105e02e01600a004000d4032011d706a83081700a2050026412408a04400630815e0a90528280132092048822802180098040015409204101a80640231804c018409203800c80580237807c02000f207402480a40336007002000c205502681240416007001f40e206102f0134041aa0cd05482501100850027203301900c504201340939c0c8063829c10c04f024c001e20ee07603841920a9,0x19f61993193d18d9187518041777171116b8166215b11500147313e9135212c8125812021191113b1096100c0f9c0f2c0eaf0e0b0d810cea0c870bfa0b700b0a0a7209ff096808f708a1084b081c07e007a40768072c06fd06cb069c066d063e060f05e005be058f04eb046003d6035902e90285022101bd0159010300ad00570000)) else (if page < 29 then (0x16809c04c0254108019002d5408c02600ae05501c008003200a004637061027c0fe07d03d810aaa0310148094046022811000a0024001f20f607402e00fa07803ad54064831c11404f023802bc41dc0e806682440e1e20cd050024411c088da05d0284132092048822aaa013c02200f0050012bf03c41840a2050026412408a04401840a20498803401600a004882301100500180080018008a0030010004101d80e006002ff1064828013209104401c00900180086e01f00ba05a02a013007401e00e002b801980c003881840aa04d0220104070019ff07c83c41b00d705c02a40e2029afc554070032012008a04001f40d006102a8140092030010002bfc1dc0b0057828013e09104400b8021e20e1064830417009904902280c0040ee06f034019e089043813abf03c419a0c205102801320920450043a018e0c205802a41480a2049022811008401457e2aa038019009004502000d006102e01600a0049018008001540094030010006802080e00600290130080011d80dc06a834019a08502655408802400a0030013808002200a00446013005801c008003200f004001e800fd05e82000820380180082f00fd07a835410007903401600710007e03841a00cc050027c11e07d0300136000fd07883a01a00b0037c001e20c906102c01520a2050024812208a04381c0051550190098034015409a04901c00c004001900880280116007001fc0fa06102e014009e020a082400c204902080c002200c00470833c19a0c105e82781380920450132000fd07a03981c80e106683081820a205082481150007083601a00c105c02c014009204501800813008602c0118070026010006402c00e004001ec00e004001e40e206102a81340415501d00af0548290114088014002800df20f106683241320880428122c00e003e81e40c204d0248083ac1b80d0067833411804cbe03f010007d03d018409a03c8003c41d80e104881bc09e02fff070837c1820bd049022a64068028f106882bc1520a4050026412208804380b80500108003c41dc0ec06482a41234908003f41e80ec07002f010006102c014009a020ee06d02f81600af053027012e0920177883081700af0548298144092048822811002e0140042bf03c419e0cd058022010e010aa811004501840a004f024810405e0110050017fc1fa0f106c035c1aa0c604f027012c09204501f00ade20ee074038419a0b0038788384140091047022010bfe0f907883b81d80d0054d54088024011405002480bc0400110057f83f41f20ec07303901aa0c205e02880f90007e83b01cc0e406e03081780a204f027012408a03e554064024011406802c013c09a049018004401c00a,0x1e811e2b1dab1d521cdf1c7b1c221bd91b901b3a1aee1a5419bc195818db185e17d4176416961619159c154614c6142f136112c9127311f31182111e10ad10220fcb0f190e650df40d830d060c610bc90b320ac10a4109de097a092408c0085c080607e4074006e9064405c7051604b004160365030f02b9026301e3015900a70000) else (0x3a01ce0b805802a41440920450220051a80b404e026012a05501ac001fe0c105e027c122040a4830010007103701a00a004101c00c00410007c83cc1d00bc05c02d414807801a4001e20ee074033c19a0b0e806b83541a00c9061028812408a0440123c41d00d706a833c1920880247783b01d00d006783341920880428130091e20ec07403841a00c10387883a01b00cf06683241840a20490228110048990128016aa023c114011007802bf41a00cf066831017409e04e024811404ce006f833c0c205faa814806401a00b0050024805c02a00a0047003501980c005b02600e206102480e006dd00d006482a414e0880438150090036e8068032418c0b60440150090036e806802e01600a905002441100870144641f00e006002000fe07903401840b005002080e0041fe0f1076033c18209103855407c032011408003c81d00d0058028013c09a04901c00280114e06701fc0f605e028013c08c03f0075302000e106c03541a00cc05001f409e04d024803000b55019009004501a00b004f026812406002f008802a8007f03e810407c0380180082aa052019006802a814009e04900c80280117906282100aa02900c8030010005f783c70417e07f01fc001b40c105e02bc14009c04902280810007083701b009f04b8183341920c2054828812408a04281540320158c830010004101c00c004000da003000fa07102080e00417e0be03f81f808003f81f40f407903701b00d203e01e7403841aa0d00648310110048bf03f810007f03e81d40dc05d027812c08e03eef06f82fc11e0860075e01f007d03c81d80e205702a80e2e208402a81340520190040016000ff070837c1b00d506082c014009c04902280c00408c02600f205501c0080032008002c001f00e106e03501a00c805002600c00588003041780b805800840320118003841820bc05c02c013c04001ff0030012008003081700b005002080e00600200088022bf03c41c20c2054828812408a0428104042019a703c41be0ce06582440e206e028013c02200ec004c02000b00550268104070019008802000bfe0fd076037018209e04e024811407caa80c803f81f40d006102a814009e04901000280116007f83f41e80ec06682f010007c03081600aa0500107402bc15208d044021c05148094046022010a04d0248117a01700a9047821c0516007001fc0c2058028013c0820208003fc1ec0f106f030415e07eb003800fe07d030815c0a002000cc001e20e806682440e15f8180090040018409a04101e00e001180090040018409a04101e00e0022008e806c03401920c205802881400920488228090010,0x1de21d651d0f1cb81c2d1baf1b581ace1a6b19e1198b18f418d2188617fc17c0173316a9162c15bc153f148d1437136912eb12391192112e10a11030101a0feb0f6d0f160e8c0e280dd10d1f0cbc0c240bdb0b6a0b060a5409e3095808f4088307d2073806a00609058c04e5043303dd037a033102c0025c01eb01a1012100a40000))) else (if page < 32 then (if page < 31 then (0x11107881840aa04101c00d40400190045201900580278124088011004001e2005002780bc04001100600233012000d002d54052025011808a044015409a04500555406602d413209504501b00b8055028013401800a0045801ba0d506682000fa06102c01400414806401e40a004902200a4033bb81840a203f81f40f604201100780394103e815407802000e806402341042015409a02400a002000b5f822009003081240820290065540bc8228108055024809003200c0050022aa044012008a030813c0600200088028011aa0c105c02d410a07501a57e08802400c204d01800800115f8aa811006a832416a08a04401400600200060028009880c2054828813209404902441140859a02d00fa07901e00e006a032014d801c007d03c81840b004d01000478012007d03c81840b004d0180080022008c105482641000790208067c41d00d506683241320880247883b41c00d10670320120050d006102bc14409204882301140880420042d3830816c0a204f016808403a01b008803d0007f83c41d60e805801c2800c0038818408203c01c0083e41e20c2054826412408a04300a2aa026412008a02a8140092035018008002200a0035801c007f03e81840aa0500248082bf024010e08402681240600240100050022008002cb815c07f037013c06002f013007ee20cc03601840aa05002680174019c0b00570284132091046022010c0100077c83a01b00d505c02d4152099044021c068018a403200d006102b814009e049002d7e0678334152091044021c021380610288134031600a0048822010a0610288136980f107681700a004d0220033c419a0c7048821c0210007e83d01e60ec06e03541880b404c02100f805400a4001e20ec0740384122070c8034016009e049022009002800c00400175014209804a82100aa019d8050026412c08801a805400b3405a01f40f203801a8090029aa0c405a8244110085f607a83cc1bc0d806b82580ad5502200900450140092030008803801800af807303901b80d806a834019e0cd06203081680a204a01e40a804c01ad2412006802800e00600290100044010007b403e815409a03801a8090032008002f00320100068030815c0a004f02480800110007f83b81cc0e406f030817c0af051027813809204501fa000fd07783b01cc0dc06102d414407ce006e830016009804882301100710308144041e20e006e83341800b004c024411002000853019807102e01340880119702b80dc03e017809801d2e05701fc0dc041017809801d55018009004502000c204d02080d40520110057782e815c0ab,0x1d951d171ca61c421c131b931adf1a6119fd197d191918b5184f17c2173516df167915c5154814d7146613dc1386132312c0123611a9115210ee107e0fd70f660ebf0e4e0dea0d530cbc0c4b0be50ba90b460ae20a9909e70990090608b0084d07e907a0073d06b005cb054004c30439037a02fc026501db0184012d00c9002f0000) else (0x6c83541900b605481fc0f204c024810406c0200088016aa058419009803401600a004901c008003200a0045540a4046019009803401600a004901c008003200a00455406402600d006102c013c09204101c00c005e02000c8044014008002e4030016c09804001f40f206802c014009204101b00c0040011ec06c83541a00cd054822010a04c8083a01a00c1054824411008702080a34016c091046022010e04101b00c6800e1066830016c0b004001e40e004101c00d8060020cd05b02a41220870388144092036c804c01a00b0057028012407002000c802000f600a405001c00d506402d80f2058028013009204101b00c004001900b80540100048803341900b60548260120079030816009203801b00c0041c20d906a832016c0a904801e409204101b0083e01d00e106e03581aa0b605482600f2058028813009204101b0080023b20c805b02400f204d024810406c020a003f01800b603c81040700360180083c41de0b6057813806db20d506482d815204d024810406d41078835416c0a904c013409004101b0043c41d80e106a82d816a07c01b5041e20d505b02a409a04802080d8040011a083c41aa0cd05b02a40f204802080da820f8078835016c0a9040018409004101b008002318066832416c0b005482600f205802a810406c020008d5406683241840a9051025012408a0050012aa04d01e20cd06483081520a204c824811407902a81200820280055041f00f106a82d8152099040018409004101b00c0050020008fc03c41aa0d106482d815209002080d8050020a003e015209904001e40820300140082800c004c82000f204101800a0041f20f106a830016c0a904802000900360140083c41c00d506002d8152091040018409a04801b0083f41e20d505b02a413207801b7403541a00c005b02c015209104282000900360104401e20e806682d8160090038018409203601800800119c0b601b004401e007e006002d810007d03081600a004d01c00d8052020f107703a016c0910308144092036b4e0b604f01fc0c205f01d00da800fe06002d815c07901b00a40414007f030016c0ae03c80e006c0208804001e20ec07402d816009003080d80600200088022000f106783341600af0385b028406c021008fe83c41cc0e406a83081820a2050824812208a03e5382000f107783601a00ce05b02bc14005002300d801d920c505b00d802200dc906282d810a04c01b6082d811008001b0044013920b6058022008203901b0066bf82d806d4806402d80f2071028013406c0190040017841780b605001c40de04f02000dbf41c20d8068030416c0a003c818009a03601a8064018008002cc01e40aa04401c0090040019006002000b920c505b011406c005c005701fc0fa04f02080f006002f013008001d880a4046022010a03500c8056c00e005b01fc0a004f024810406c02000cfc83c416c09904300d8051aa0c205c02d81440a004c824811408802b00d80314007f030016c08002080fc078038017de01e20a904001e40ec0710340160070029,0x229f21ee214720931fab1ee01e701df21d821cd01c601bc91abc19fd1966188118041786173d16cd164215df155414d61431137f12f21217114b10b410360fc50f2e0e8a0e270d830cd10c880be40b740b0e0a9d0a2c097a092308e708430791074806ff06a90646062105960526045b03d1038802f1028e020301ad0109008b0000)) else (if page < 33 then (0x2d813209501b005400bfc0ce06002d815c08002f014008c03c01c00d801dfa0f107003381900b6058029012208c04402180fe079034012408c03600cd201900b6054826412208804281a00b0054028012406c007fd05c02d813208503c81d40aa036bc04001fe0fd07d03e01d80b605802bc14809104782300d006102c00d8050021aa80e006082d811404901b0028013d00b0054829814808803c81a40934807883a4152058028012408c0089704601820ae04c01b80b004101800bc05402000c80380100078804001e20e805b01c00a0036018008002200e0047e835416c0a904c80d80694807e83401900b604881a00b005002780d80115502220c804c01a00b005002480e00400190050022000fd07d03b01b80d505ac001fa0f106e03541820b6054827813807901c80d80330007883841b80c805b028013208804281e40b2050026811806c030008803ba01b00c205c02a41440a004c824811408804380a0031f00b604c825c10e08003f81e40e805e02c013c09203801b7c035810007903b01d00bc05802b81180700168003f41d80df06e03601900b40548288140099049024011408804382000f206802c014009a04902080e006a0110040017c41c20b604c822010a0360087e83c41c20c105b02a414009903c80d80519006802c014009a04901a8064010005fe05b01840be04f01b78833c16c088030810406c021a0030016c0a904c82000f807902a010406c0300105b02a413207c02a00d80695501f00e0064030013008003f81e40d0061028013409204101c0064014008f106782d814008801b0043f81f00e106783201800b605702840dc06802680d8033c20cf05b02c01520a001b0043c41d80cf06682f016c0aa05480d80216c0a9052821806d820b6050818406c021a083f41f00e006803341900b604001a00c204101b0046820f8078833416c0a9040018409004101b0047bc1d80dc068033c19a08f0460133b01780b005502a413a085b083f41f00f207883b01c80dc06683041780b805b029010007403081540920360140080033600a403f41e40f107603901c00dc06683201700b605a82a413008003c81840aa04902000d804149078838019a0c105b02600fe07903081540a004901b0082e9830816c07f03e81ec084036ec06e03341880b60460138098036fd07883041700a00207702f816c0a604700d805df00e006803241820b603f81e40e006902b815406c02901070030416c09901b00a3841b20b604c81e406d6c0a004c814409a04901b7c038416c0a004c81f40f204c02000d80515502900d406603200e806c03401700b0055028013409200c0057e03841a80cc06402d814009903c81600a004d02000dbf016c08103c810406dfa0e105b02440f206902480dbe01900c004882000f207403401600aa04902201040700350180044011c20d906a82d80f204c02080d8041c20d906a82d8090036d906a82d80f204c024810406c020aa814106402600d0058028012407002000c80280115502e20c804c01a00b005002480e00400190050023c41c00d506683241800b004c024411808802600800216c07902080e406db20d506402d8152079026012408203801b0080022005,0x245224092365227321b4214420441fd11f611ef01e241d7f1d291c911bea1b931ae119ee193d187f17e816661603157914fc14b3145013ab13551260120a115910f61079103d0ff40f420eaa0e3a0de40cbd0b890aca0a6409f409ab09550897084e080507af0725065705a6055d04fa041503a5035c02ec0245019e00ed00b10000) else (if page < 34 then (0xfc07001f40f206c03081700a00350100066000f707903c41d00e405b02a414e08603800daaa03ac16c0ae054829c11408601b7903c417e0b605982a40e2029f107403841820b805b02a406c010f9078833c16c0a901b7403841b00d5068033c16c08802400dbc41da0b6048015409203601800800230007883ac1d00e106782c3a01cc0b805b02c015c0a905200d8051aa0c205482901440990490230114085022c001f20f607503a01cc0e106102d814407802a00dba01a00c606202d811004801b74039816c0b005702a41100360140013a01b00b605482140e205101b0047f41e20e106a02d815205001c00d8040011002ff03c41c20b605702a412207903881540a003801b0080032011002d341fa0f1070835016c0a902800d8022005fd07883841b80d805b02a412208701b004401f1107e83c41c20dc06c03401900b6054826009e036008801a220e806402d81600a904c021c0f207102800d8040008ec06e03401880b6042813006dfa0f107083701b00d005b02a406c021008ff83f41e20e105b02a406d5501e20e9054826012008a03401600a004901c00c0040019008802bf41f00f506402000f207103401600aa04d02480e0011e20e106402d81520a003881a00b003601a8064021e20e807082e016c0a905000d80211108003f41f00ec06e03401900b604001a00a004f026012406c03500c8047c41700b605482900f207103480db3016c071028813c06dfa0f8078838417a0b905b02d00700360084001f00f107703b01d00e105b02a410007403880e006c0190047c03c41c20d105b02000e205501c00d806a0088003f41e20e805b02a4130090030816007003600c8050023fe0f907883a01b00b805b01e00ac036aa80c00480228100050027810407803501800800320110057883a01c20c205482881400920488228050010e806803081600a9051028012409104502201080280087e83c416c0a904080dba01840b805802a41480a2049023c1140880427883841840b60548288140092046022806c010fd07882d815207001b7003301800b604802000f205502780d8060020f807883441800b60548264120080030815009004101b0083c419a0c906102a414409904902441140700240043801980c005b01e40aa04f01b008000bf00e806002d81520a504c023c10e0380147f83c41820bc05c02c015c090037014008002f013004401c00c0047402d81600a904381e407203600cfe83b01cc0e406e03081820bc05b02880fc07c01b4001fa0ec07303541840a9052828813c09c04902280f90007883b019a0c805b02c0140098048822010e07902c014009e04901c00d80400110067e83c416c0a905001e4072036b604c016009a04901c00d806a020002d5404c02280b004d02200e006a02000c80280100059a83300fa0610278134092005ff07e83c41b00d706a831813809604902280f807702b7c83c41840a905102801320920488228050010fd07882d81520990308164092036f106483081520a2050024812208a04380a00216807402200f00700350120050018008002f883b01d00d005b02c014009104401c008203f01b0042f00f805b01e40e80680308160082036,0x242c23a2230a2297223421c4217b20fe2081202a1fad1f231e7e1e1b1d9e1d2e1c971bbf1b341a9d19de192c18c9183f17e9170e165d15b91549145613e6139d1313124711b010f110740fb30f1c0e6b0e220d8b0cf40cab0c140b560ab20a3509ab08d3086307bf070d05f305900513046c0408035702c0025001b9012f007e0000) else (0x14e09703a01ae0d5067031816c0b005702a414e09604401b80ac050024810406c02f014009800ff20f105b02a40e205001b0064023f20f105b02bc15207102800d80339009002a814009e04d0248080032011004001fe41e20cd05b02a40e205001b0067fc1f20f607883b817c0b603f017c0ac036a003e41e20b605482200e203600cfc83c416c0a9038814009003600cfc83c419a0b605a02a40900360085801f20f107002d815209104001840a004d02400d8033f20f105b02a406c02900cc402000f1074033416c0b0038014006c03001000222010007883b01d00b605802400a00360180080011f20f105b02a406c021f907882d81520a601b5041f20f105b02a413006101c00d806a02000c80400111807883a01aa0b604c024411006101c00d804001900a0023c41d00d505b024411005602400daaa035419a0a904a022811000a0027883a01ae0d505b024411004801b55408c026011406102480e004001900a002a200f9078838416c0a904800d8040019a003c41800b6054818406c0350148083c416c0a904081f006d0007c83a01c20d505a82a40f1f20f106082d81520368003c41d80e805802b812005002780f805e0260088030011f20f1070831816c08802400dbc41cc0e406a83081820b6051027813809204501f006dd00b805b02a40c203601400840330007883a01c20b605801c00980368803a01700b60548290110050027813406c0290100047e41e20e805c02d8132078030817c09e036f107682d8098036,0x114910150fa50f350e9e0e2e0da40d330cc30c530ba10b4b0aa60a0109b8096f08bd07fe078e071b06ab061e05a0052204d90475042c036d030a025901e9017800c6003c0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2210 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (9473+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9473 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9473 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9473 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9473 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9473 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9473 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9473 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9473 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9473 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9473 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9473 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9473 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9473 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9473 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9473 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9473 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9473 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9473 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9473 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9473 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9473 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9473 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9473 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9473 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9473 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9473 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9473 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9473 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9473 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9473 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9473 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9473 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9473 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9473 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 34, refAt (2176+i.val) < 9473 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2210) : refAt (i) < 9473 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_17 : i < 1088
  · by_cases hp0_8 : i < 512
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hp15_16 : i < 1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9473, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2210) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9473, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2210
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62f036681ae41042090d00fc807041d121121031d40ace0c5e062307cc82c540c3a061f031081ae4216d00c1889781d440c3e06230314818cc0166063503f6820cc0c5a1111031783e6c1e0a10ab032181b3422521127087a818e4099e0f99058a8187410260637006080e0c0c420a25085b80acc057e0645031f844340836077904ae80af207070f050059818d4018207510409818dc2222062f030f8188c0c52063303f683e6c225e083308558190c0d9a11290893843d40c7204cf07cc82c540c3a041d03df81dd4035e0a25015e80ce412ba087903228001c05660cf9083540af60c5a061f0311818a40c66063503f683e64162a10e505b181a0c1e2a0edc80d7c237c0e9a041d03df8236405b6070905f980d9c01d3072d06b3403060c3e06230314818cc0fda11270888818bc099e0751035c81ab40c42062b020e8237c067a07bf03a6825ea01671111031783c14215606430366844bc22521127087a818e4099e0751031183e64162a061d03148187c0c660a6f005980ce406760b3707c381cd401d2064502988257409c60501035481d2c0e9a078704af818dc014600c1034981ae40c4207bb021081fcc0c7e038300d780afc0386062d06f38246c179e063b00fa8034c1f1611228060c133c2222062f0893802cc06720b37039a803a40c8a0531078281d4409c6050103a5818cc0676062904af8028c1e960783046d81e1c0c6e095d031183e64162a061d030f821e414de10ab0321844a421ea06390568803040842041b015e81884227a10e88568c18bc0c7e080780d780e2e057e0aea8051c0e2c01461003077b818b201d31127005980ce4166e0735031183e64162a061d030f821e40c9a112f07c3829bc1e0a10ab0321844a42222062f087a818e4099e07510314818cc01d2053d031f83e2403e601f90403828cc0716035103dd83d940c41080787c4807d40c7e01af039a818740c3e062307cc82c5414de0629031981a4c0d2e06b9031081eec0e2607f301c180e2c0c5a0de700238201c0c76003106c3403a6224e00b3019c82cdc0e6a112f07c380cf41e0a10ab0321844a42222062f087a818e4099e075103148188c0c3e0633007481a5c0d72062103dd81c4c1d0e07f301c180e2c0c5a0807021081efc12f70add016d4201e0c6e02b3030e8187c0c460f99058a829bc0c7e0f8900d78076c03ea0047060c8068e00620e908074c44440c5e0f0508558190c05661127005980ce4166e0735030e8187c0c460f99058a829bc0d9a112f0894843d40c7204cf03a8818a40c6600c1031f83e2403e601f90896802f40c6e038b056883d8201831127005980ce4166e0735031183e64162a061d030f821e414de1111031783c14215606430366844bc225210f5031c8133c0ea20629031981e640c6e00c100628284c017a038b005180d44139e062d03dd8444c0c42113d031d40306224e00b3019c82cdc0c460f99058a818740c3e0879019e829bc1e0a1129087a818e4099e07510314818cc223207bb0389810840f7e0add016d8001c20d500b38782842ac0c8611290893844440c5e10f5031c8133c0ea2062307cc82c540c3a061f03158261c0d5a00b30322823e41ea2079b0006807e4228a0f890403818da016700b300d1843d40c7200e90888818bc0c5606ad030e8187c0c460f99058a829bc1e0a10ab032181b34225e112908938133c0ea206290319814c41e9600c1032881c240e060b7f06d4818b40146002903418340407120351041e825ec0e6e000b046d8188417aa0957044c818dc211e063e8680c00a40c3a061f031183e64162a0a6f08498011c0c6e00510896425ee0c5a06830014844440c5e00a303a8814c41e0a04cf07a581ab4215606430366844bc225210f5031c83e640c520623030f818cc06a20737046d82264013e00cd004e8296c14260df308358422c11370309028d422661e420e77004c403062222062f0356818740c460f99058a8187c224e09870782844bc225210f5031c8133c0ea206290319821e4166e0f870006800f40e6a0e31044d80e2c20d6035103dd81882016711270314818740c460f99058a8187c0c560987054c844440c5e06ad053783c14215606430897844a421ea0639026781d440c66063d0060819340ca200eb0006802cc10f60b6307a8804fc1132073503ba819141426003f04bd80e2c105d00c18893818a40c3a062307cc82c540c3e062b04c382a642222062f035683c14215606430366844bc225210f5031c8133c0ea20879038481c340e060b7f03168028c105e0645047c83d440182000b08a281884112f0bd5031b420be0c7a061d030f8188c1f320b150537818bc0a620459031f806bc057e0a33057580314225a0636822cc1164105d00b3831e844440c5e062b0356818740c460f99058a8187c224e09870782842ac0c8606cd0897844a421ea06390314818cc0c9a06510006821ec16c6073503bb81dd4112e0a1307a8819140a62097b01c5828cc0182063f00598340212f704cf03a880d44139e07bb04bd43d460d5a06cd07c6425ee0a62097b028081efc08b20f50844bc44440c5e062b0356818740c3e062307cc82c5414de1129087a818e40c52063300628225c0f76099103104225e018a1127031183e64162a061f032882d8c0eea112f07c3818ac21ea06390006844440c5e06ad030e829bc1e0a10ab0321844a4099e0751031483bfc0706038b03168225c042606450298841ac0f7e06210892810840c7d08978316818740c3e062307cc82c5414de062b031c8003401d6098703288225c007e00cd006581ab4011e11430346844d61166063a8782c44bc224e11110317843d40c7204cf03a88188c1f320b15030e818a40c3e0633089a829bc22760637089f818ac130e021108a0818840f7611370065804fc228a064d0328803ac001a10e5009c8225c1e0e0f0503bb81dd4007a08f90059844e2228b112f031183e64162a061d030f836a410f2064f05bf82de40c591143831e818a40c3a062307cc82c540c3e062b04c382a642285) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cf03a883e64162a061d031a820cc035e11330861403060166112f087a818e40ea2014d00a3818d40c6e08330899402ce225e11290888818bc21ea0639026781d440c520623030f818cc1e0a10ab032181b340166063503f6820cc1f36062d0060814f40a7e0531031f8191403b602b301c1844cc0c6e06e7089883efc05220981031d40e0e0c7e) (ReplayFast.packedGroup 1 0xc183dd802cc21ea0639026781d440182063f029e80e0c028a014f088340e0e0c3e06230319818a40f7600c1031f814f40166112f0893843d40c72))))
def a0 : List (Nat × Nat) := [(81,0x8003e41e60e805e02d81520a402080e406c019), (89,0x3e41e20b6054814006c019), (96,0x7c83c41840b6054828812409104500d8032010), (116,0x19c0ae050823c10c00e), (209,0x14808c044021409a04902280d4032015), (215,0x15502000f107403381920b00538244114088038013c02000a), (345,0x30016c090040014009e03c01b00d4040019), (350,0xe8073034016c0b405802b81520a703e813409003801b00a0032008), (453,0x38018007d03081600a004d02080e0060020), (556,0x3fc1f20e106b831812c056), (1027,0x7003000fa061028013409204101c00c0040019), (1047,0x3fc1f20f107403181800b605802580fa07002b014009203801b00c0040019), (1099,0xf105b02c012208e044013006c010), (1100,0x13408003e41ec0e805c02d00fa03c01c00d4048014), (1101,0x10007c83d81d00b805082640f0019), (1384,0x70030016c07d028013409203801b00c0040019), (1664,0x10007883a016c0b004c01c00b005002480e006c0350180080032005), (1960,0x1800ae03f81f409e041017809804000e), (2202,0x2680d405b02d00fa03801b00d4048019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda90315819ac1dd2000b000d806740a7a0db508868118c1c3e035104f983d140e8e073706ec8443c0c7600d1047c818dc1a0a0cfc80cec0304225200810310843d40c72112700f780ce40c56000b0888818bc0d72061d031183e64162a065106d4819ac003600c5038881c340166062501c48133c0c7e02c100ce8440c04120fc280cec44440c5e063f016080304225200810310843d40c72112700f780ce40c56000b035c818740c460f99058a819441b52066b000d8031403e600b3031280e24099e01fd03d1807b40d9211170542818ec08ce09df07e0823e4033a10b88160c42c4057f02bf032140826220601df00eb83ebc0c7a045b0416407f60c5a063f031280e240c46062903198187c0f9a07a300f6818ec08ce0f3880f7c44440c5e0081031081ae4018200b3031280e240c46062903198187c0f9a1129087a818e4099e0f99058a8187410f20b3707c38001c1b6a098d04bb818fc03e600c5088b818b4122e0643015f828cc2006110303d1807bc0c7601c3057e818da010300c1005981894071206230314818cc0c3e07cd0894844440c5e10f5031c8133c03fa0081010482cdc1f0e073506da816840b3e11050160818fa041301fd0040819b4018200b3031280e240c46062903198187c0f9a11270888818bc21ea063907cc82c540c3a0651037781c3406720da9031583ba40412041d021080b5c0c6a063f0189827cc01a20e11083f822520413008100fe803040166062501c48188c0c520633030f81f34225211270888818bc21ea0639026781d4401f6063f010480d0c0b42059f088280b06220610ab00f98190c038602bf00f7408260ea204cf0059818940c46062903198187c0f9a0389007d818fc03fa10f5031c8449c0672062b000580cfc2222062f035c844a41c3e0351036481d1c0e6e02090160816f416e6064502988382409aa08d1046d8146c0a3a0d9b0230814140c760c3f0321403ee1b6a032b076c402060166062501c48188c0c520633030f81f34224e04cf03a8818dc083200fb0040836d406560ed907a3403ee0c520623030f818cc0c6a0465071582ac20103063f031b810640f0e11110317807f40d7200c1005981894071206230314818cc0c3e07cd08948449c21ea0639026781d441f320b15030e802041e8e07f3077f84394067e062b07088002c044201f30049804f4041202c102de8084422060dc1009c803ec03d902098315844a42222062f087a818e4099e07510855824040c860f510322402060c3a062307cc82c540c3e01fd04f9818fc0c6e0717020c81e1c2222062f035c803040c5206330059818940f9a11290893843d40c7204cf03a88167c0b3a10ab0739824040c860d9d03ba81914010201f9071d83d0c0392063b01fd839340ef606f1019c8139a0103064503178188c1f320b15030e828cc151e0cf50040823e41d2e0339031d807fe15ce0b3680fec03040166062501c48188c0c520633030f81f34225211270888818bc21ea0639026781d441f320b15030e81cb40c7e01fd031b81e1c12c20bd5020c80c54063e070905f98359c06ce0b3707c3813fc0a060735050581acc0bee02c1029b82f6c0c761103032181a9c18a201c103d182434077601fb0040835540c6901fd83198187c0c4606290267802cc0c4a072d031f80304071207cd08948449c2222062f087a818e40ea20f99058a81874070602c100fe818d41f7e0465020e818ec07c60779073a81c441ade0b3707c38397c0e2605f7032280b6c22060bf303d1807fc188d01fd83198187c0c4606290267802cc0c4a072d031f844440c5e0383016080304225210f5031c83e64162a061d00fe8190c2112042500f6807ec0c2a09a902f780824135506158894818cc0c3e062303148133c016606250396818fc2222062f01c180b04018201fd032184224084a01ed00fc81b940d76038903e681d441c3e0f4703f983bfc120e0a850872810641f7a0bf1031d410960c860785031f803040166062501c48188c0c520633030f81f34225211110317843d40c7204cf03a88440c03b605f708018185412f2064501a883bfc0c760743039b8381203fb038303198187c0c4606290267802cc0c4a072d031f80e240f9a1129087a818e40ea201fd0881817dc0c2a0be903f983bfc21c901fd83198187c0c4606290267802cc0c4a072d031f8070c2222062f036680e0c058206bb006081f3422521127087a818e40ea20f99058a818741b12090d00fd807f410260f8702f781092102706510384836a417aa0a4e8212c188c1f320b15030e8187c10f20f870075826a404120813067a40e0e0c66061f0311818a4099e00b3031281cb40c7e00c101c481f34225211110317843d40c720f99058a818742156064303668070c057e0383020e810640c6a042506d48194401d60f8704d4814fc220601ef03598243403f60cf500408204e17720106829fc18bc0c7e02bf0801806b41f6904258212818fa07070633030f8188c0c5204cf0059818940e5a07cd0893843d40ea2053f01c182f540f370709000641cb61b6a032b085a414fe0166062506b8825cc2156064301c48188c0c520633030f81f34225211110317843d40c7204cf03a883e64162a061d031f80afc0706000d0328836a4084b00d1033782fa4220609428006c18ac0c72062307cc82c540c3a061f043c82cdc001a0713079d826e2070711110317842ac0c86063f015f8070c0166062506b8825cc0d9a00c101c48188c0c520633030f81f3422521127087a818e4099e075107cc82c540c3a033903f98257410f20b3703598191401d6071300ed838ec05b601f900ff80a4417e6079b076883892018300b30312843d40c7203830310810941ae200c1031b80524028a09728060c0e0c0c4204250311818a40c66061f0059818940f9a1127087a818e4099e075107cc82c540c3a078704b082f54178a0315038482fcc1ace063f01b38054c09fd00b3805980e0c0182062081c1c43d40c72015700a5805540c6e0831031f403060c3e06230319818a40181) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x100307cc82c540c3a001b051283dec018a0a13088a820820037070d031781ae4203e100303148188c0c3e063305cf80c3c0656031701908006c193a00c5050683eb4116e06428040c1d440c460f99058a818740c52061f03198133c21ea06390888818bc224e11290059818940f9a03890060802040c4206b900f7819440dde033f038681c440672) (ReplayFast.packedGroup 1 0x1b838880d440e6a0743004081904203e001b02118054407c60634800dc18ac0016062f035c836d4187a06230314818cc0c3e07cd0364802040c82))))
def a1 : List (Nat × Nat) := [(6,0x34019c0b605802b8132091044021806c010), (13,0x7883a01c20c005c02d81600ae054829c132088043813c06c035014008002200c), (64,0xf907882d8152036), (125,0x1d00e106802e01600a904c8244110087), (255,0x6a833416c0b5054822010c036), (351,0x1f80b60408184082036), (671,0x3801800b603e81e40a004d02480d8052020), (918,0x3c41d00e106102a41440990490244114010), (973,0x68033816c0b0057029c132091047822006c010), (1033,0x15502980f1058029c12208804381f40c204f026812402000a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62307cc82c540c3a061f043c8190c0c4a10030314829bc036a0c6900a2838c41656003d031d818f4030f0429021e401360012062503178006c0102064108018188c1f320b15030e818a40c3e063305428031c018a011701c181044009a0a6f00da8116c009200290018800bc1b52087b031d800fc0cce0663001e819a40c7a049300c081eec0dee06f303108279c0c6e078705d6406060c3a061f031183e64162a087b06c3818dc1662061d030f8188c1f320b15043d8361c0c6e063d039a802040c8207510314818841be2071304c18234c01a60105010580d4c21ca0a9903bb8274a009b0187012f8031c0c4a001b0040819042006062307cc82c540c3a0629030f818cc0c6a07ed001a811840c7602350017806ac061e07ff0023801341b520879032b8289c0302018b031e40e0e0c5e001b004081904150a00c5031183e64162a061d03148187c0c66063901c181eec0fda062104fa818d20707063903178006c0102064105428061c04be00c70004818942006062307cc82c540c3a061f01c181884084203e30326800a410f2045b031a8289c08c2063d031d8296c034a0235032b8286408c7018100c581ffa08c30081032083f641fa60636822dc29bc084b01b5002340f8e0c420421031c8045c018e00090312818bc0036008103208400c0ea2062307cc82c540c3a0629030f836a410f60651018781cd40e260c35031d80c6c064a0fbb0634829bc036a004700188260c1b0e08d3031b8034c07130145008440e0e0c5e001b004081904150a00c50063818940d921003031183e64162a061d030f82894006a015100da83644109208510024818ec0687003106d4821ec0cc60d870190c37ec0c6d00358312802040c82062307cc82c540c3a061f031a800d41b52087b0187818ec062b045d068a40c3e005e02c180d5826fa006b06350312818740c3e062307cc82c54144a008103208193400520851043c8296c03720d188004c18bc0d92001b00408190420060751031183e64162a061d03148187c0c6607cd06da8407c187a0037035c82a14018a00cd0004800d41b5208790774819ac1056074703a181d1405820639001c818d419d2070b05a7828f40ca60f21062e8190c046a0239029c8267c0c75003984f9805441a8600388160c188c1f320b15030e8187c082200b30272813fc13e6016b001cc2dc414e500358004818bc003600810320800dc0d720a85014380314203e06230314818cc0c3e07cd07cc82c540c3a064d043d800d4058206390208800e40c6e066d06e18438c02ba10ab0879805ce1a82063a801cc00240c46062903198187c0f9a008103208407c006e062f035c8006c150a00c5030e83e64162a064d043d800d405820639027280a1c019a0db5061e81b242006075106098282c1dea10e3031d814e41b860d4f0321834f40d3a0099001c805cc14ce0d4b016bc08140c6902c1830e8187c0c460f99058a8193410f609f50502818d41f3e0d02801ac188c0c520633030f81f340ea20db5039a80d4c0842032b0389837f405be0367001a805c60f0a05390281400d60c3a061f031183e64162a003703a881c4c0c52063303e681084065602df0773818e4050e013f004081904203e001b0321800d40f0e0a0b067e838340c760533069e8438c0b7605b300e78191407f604c7010683a72006b0287006281ae401020641031183e64162a061d030f818dc1a82014b031d837ec13e60fd48004c18bc003600810320800dc0d720a8503648188c1f320b15030e8187c00120879001a82cda006f062903118187c0c66072d0310400d60c5600c50311818a40c66061f03e681d441b6a073501a98193421ca0775001a80d04050e062f0356802040c82101f07cc82c540c3a0005001b838340c6e0d41031d83f5413e60bbe801bc18ac006a062f03568006c01020641080181d440c460f99058a818740c3e10e306de819140a660cfd031b835041bf60b2d031d827cc08420fba801ac1d440c460f99058a818740c3e07850855814e40a060d8100b8810840c6a0e070310400260c5e001b0040819040c5606ad054280334018a0db5061e8188c0c520633030f81f340d92075107cc82c540c3a06510004836a406a60ee903a381d0c0e8a07370664800d40c8610ab029c800dc18ba0235015bc322c04130475031d400de0c8605390335818a40c660653001b8350c0c760503023a822ec09ba063900fec055c1ef50035830e8188c1f320b150328836a40c520633030f81f340ea20db501a981d141992066b0774818bc00360081032081ab4150a00cd0062830f4203e06c90801808c41e420653083f800a41a86003501958249405bd0035830e8188c1f320b150328836a40cd6062f035681904203e1003030f832cc003e0a3d0773818e4175e00b3031e805ac03420d21059981912003700810320842c4202900098386818740c460f99058a8187c0c5609870328836a40c5e06ad004081904203e0629031981f34150a00cb006280a1c003606530791800d40cb2032b018b80c8419120621000f818740c560f990659818840d5a008103208407c0c46062903198187c0f9a06c903a8818c40c4e000b0004818e410fe00b304318279c02d60877031b842ac1a420e0d03218191416b2023105c6807be0d22027e800dc18bc0c5606ad004081904150a00cd0062818740c460f99058a819441b520ee9000d836d4187a101f0314818cc0c3e07cd03648400c1e420c5d0321808d4047207850855814e421a2063b0322811d416a2052308608002c21b6063900598067602d609a6800dc36d4187a008103208407c0c46062903198187c0f9a062f03648400c0ea20f99058a818740ffa0351041e81fcc1dfe0743034281cd419920b63087281ae40e12070d03888006c0c720411007d802cc018209f307a0818dc17520645047c83eb4056e0ca70062808c4134e064300b5834ea0183107f065b402ce14820634800dc18a40c660623030f83e641b6a07cd041e833240ea207f3077f843940cd607fd058a8006c16c5) (ReplayFast.packedGroup 2 0x62f000d802040c82100303a88188c1f320b15030e818a40c3e0633000481894009a0697035d81ae40d6606ad085581884216a062b032181eec0842031b019281fcc071a073301ba80dcc10560353059b80cec067a0df10389823dc0c7202db05f980d9c1c1a04ff03df818dc12be04bb025a8062c0c6a0fbb01e38354c0c75018b831b818e4166e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64103a883e64162a061d034b81a640d7606b30356842ac216a035303158190c06720de1059b818e41f7601af031d812ec1a060a6901e3818dc1a82004d80e5834fa0013) (ReplayFast.packedGroup 0 0xdce0102))))
def a2 : List (Nat × Nat) := [(4,0xf107403841800b605480d806a020), (13,0x1e20b60548204082036), (26,0x118078838416c0a904c022009003801b00d4040011), (27,0x7883a01c20b6054826406c010), (28,0x2aa04401e20e1058026411808a044013c092030010004401800a), (38,0x17d06601f40d8055027813408800c), (89,0xe8070836019e0b6044021c090036), (96,0x1b00b805b026412c08801b00d402a005), (184,0x3f41e20ee07403841a00b0), (185,0xbe03f01a80cc05b01e4082036), (192,0xa404401e20e806f035419e0b6054825812808802c015809204601b00c004c02000a8038010004), (195,0x7a03cc1b80d806b8354128054), (197,0xfc07a03cc1b80d8067033016c09e04e026012808603c8124082036013008001c00c), (206,0x8802400e20490180080022005), (247,0xbe03f010007d03d01d007802b), (254,0x8801c409e02f0100044018008), (260,0x1fa0e106e82d80a8036), (347,0x4001fa0ec07082f016c07903a815006c035), (352,0x11804c01e40aa0380100064028007), (363,0x1900b603c81c40d2036), (391,0x11804c01e40aa03801a8080032007), (394,0x7883841aa0c9054822010a048), (400,0x2200cc05b014006c030010004401c008), (417,0x15502200d505b02a411408802800d806a030010006402e0150088028010004), (441,0x1e20e807083401920c206002d81520a4051024812208a044020009004101b00c4040010), (452,0x148064016009e04d0248118088008), (530,0x11804c01e40920380100064028008), (557,0x155023009804501e4092038010006402800a), (560,0x2820f106a82d8152098024010406c010), (561,0x5e02a80f806a02000f207402c015c0aa044020806402e014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62500da818740c3e062307cc82c5414de001b080183be4201210670233818e205e7075100f481884084205390281842ac0c3e06230319818a40f7601e10004811840c4a062d0399802040c82062f080183e64162a061d0179834bc0c22063b04f481dd40ba60f0f056e811ec090202db031b819c40e2600cf03728056c10f603c9808f8049e024e0a1a80f4c18740c3e062307cc82c540012046103128078414de062f000d802040c82100303a881ae4099e01e90855814e402d6020501e48106c0b620e410895814de10ae050581108087a0793062f000d802040c821003026780f240d72000902308189403c201b500f4842ac040a0b9700b5843440a72061d030f8188c1f320b150537818b40ea206290319838f42012063707d6811ec19fa04df0787407a6099e03c9031781ae4001204610312802040c8201e100da818740c3e062307cc82c5414de001b080181d440c620627032180dd40d9a09fb011782cfc1eda041704248031c055a025f008b80a1c0ffe020501018080400560373073e8284409fe090106d4818f41b3a0645001d8213c04760b050696809fc0f9e00b103708070402ea02a3045783df4093201e88267c18bc0d7200090230818940102064100f0806d40c3a061f031183e64162a0a6f031681ccc0036100303a8818c40c4e0629031981aa40e9a078703c2818dc0c86066d00ae81b3413f60849006380314022e012b01438012413ce0d43001082be40f760e690331819e40636032506d4821e401a2065b00128227c1912087f0431821dc12a606870315820ac08cb059d07b840f260c76062f035c8002408c2062500408190403c201b503168006c079210ab029c80bcc02d6050481e4c18740c3e062307cc82c540c760465031b8105c08e60e4d043d819ac0c5206330378818bc0d7200090230818940102064100f0806d414de062d03998006c200606430366827ec109200c5017b800940cba03c9000c82b24099d03c9831d811940c6e0473020b818bc0102064108078002408c2062500f0806d40c5a07510314818cc02a2016b07f1818e409fe04dd026b8276417fa043b021480f2414bd04cf8312802040c8201b503178400c0c3a061f031183e64162a0a6f035c8190c13f600c7002480a1c022e00c5006580ab4003607510314818cc0032002107fb83dc40f7606790102827a41056051d027f82404067e062b034882d6a08cb062f035c8002408c2062500408190403c201b5030e8187c0c460f99058a829bc0c5a0733000d8400c0c52063303368057408ca041702678190c0d9a09fb037382124018e02ad00628045c050e0049000c800840f760663033c836a410f20025028e814c60b5a0a2a828ec190c0d9a001b0040819040ea2061d03188189c040a020b01018080409fe090106ce8191410560b05047c83ada099f10ab029c8185c1379046580f0805740c5e06b90004811840c4a00810320806d40c5a001b02328133c215605390282c08141fee09bc8267c078402ba066d031781ae4001204610312802040c8201b5030e8187c0c460f99058a829bc0c5a0733000d8400c0ea206310313818a40c6606430366827ec0dce0ff704248031c018a012b014382be4040a020b0101808040092001900108350c120207bb0331819e40c8a0da9043c8196c004a082b044f82c140c56068903438346c0456027e8232c078402ba066d031781ae4001204610312802040c8201b5030e8187c0c460f99058a829bc0c5a0733000d8400c0c620629031981fb405e606430366827ec0dce084900638031402560287057c8012400320f5f0010824ec0b3a00d1032d800940cf206f104158048c113e062b02d581a240d0e0f7b058f40bce215605390308826f203c300090230818940c5a062f0040819040c520623030f818cc0c6a07ed00f081ae405e6063b022e81fec0c6e0fd5023240bce03c2061d030f8188c1f320b150004811840c4a0a25031781ae40c6a041b0314818cc0fda062d03998006c01020641080181d44080a01ab0267818dc06ea0e9b0336842ac0a72076506d4821ec02c605030282839f414220047031e8198c05e6045700108340c19d20125045e80f14155603d703be8146e1baa07708282c18740c3e062307cc82c54001204610312828940c5e06b900288031c0042046707db4133e001204610312802040c8201ab0317807840d720405030e8187c0c460f99058a828940c6a062d000d8400c0ea20fcf00288031c14260821023383fbc0c8606a70350818e402ae05390497843841bd1046186da8387a06e7062500d583f3a03c300090316802040c82003701b9811840c7601e10202c1e1c0f0a037480f0c18840ea200090316800dc06e60461031d8078420820325018d818940c6a041b030f8188c0c52063303f6802040c82062f080183e6408ce025f020280dd407060f35038b83bac1336103f059b812c40776097c8202c1d4420820621031a802040c8206290319842ac0a7210d1070d8191409ba040502588115c1e1e063d063983aba080b0621031a8106c0c3e06230314818cc0fda075104a7833a4166e0405048a4119e0c5e001b00408190420060751050981f6c0c860539086882b4c11f104618312818bc01020641023081196142603e385488190a03c30373001b818940c420635020d8187c0c460629031981fb40012062d0399818bc0036008103208400c0ea20f99058a8187403c2063703c38258417aa07170490812c408ae03f7031e80eec077a06f1043d81c2406a609890340839f41d760f9080f0c18e406e600370312818840c6a041b030f8188c0c52063303f6800240c5a073303178006c01020641080181d441f320b15030e80e0c0f0a053908688386c0c8a03e30378821ec144e002b0337803740c7a0c7300f08240c0c56082b04c481a0411220e7c81f1c1bbc0e2609b9049380b6c06360361061740e0e0c5e100305d58190a06eb062f08018190c170e0d4081b9c18840c6a041b030f8188c0c52063303f6800240c5a073303178006c06e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf99058a829bc167e063b056480f3402090467830f8188c0c66062903dd818bc0c8206bb01028056c167e0637031d83fb403fd02f380f4818840842061f0311818cc0c5207bb00f081d4421560539028180bcc02b6014f031b818e417aa047b038b840d205e702f30317842ac0d7601e90310810840ea205390720807840102064108098002408c2) (ReplayFast.packedGroup 1 0x4cf81fb80fec08060639007b814f406a606b301058133a0a7b077b020181dd409cf036702734133e0c82062f0801827ec022e01b5030e8187c0c46))))
def a3 : List (Nat × Nat) := [(147,0xa682600aa04901c0080032005), (240,0xf107403841800b6054812006c020), (244,0xf107403841800b605480d8040011), (377,0x1fa0f107603a01c20c005b02a406c020), (441,0x118066832416c0b005482600f205502080d8040011), (442,0xfc066030016c07902a80d8060020), (449,0xfc06002d80f205502680d8060020), (484,0x19809803601700aa05002681240880380100064018005), (497,0x3c41c20d505b02d40f8036), (514,0xf1076830016c07902a80d8060020), (560,0x7082a4132034), (562,0x2900a904881e40a004902200a4032011), (563,0x1f00c005b02d415209104001f40e205102480d8040019), (615,0xfe07c03bc1d80e807083701a00cd06002d81600a9052024411e08c04402000fa079037014409804902080d8040019), (627,0x7f03bc1d40e6067029c11e06e), (642,0x8882000e206e03601a00a0030), (653,0xfd07603a81cc0e4070830816a0a405102500f8034), (654,0x5f82f80fc07883b01d00d005b02a414808804381b00d204902080d803c01c), (664,0x14806682440d00580268124022005), (667,0x2220c004802000e206e03401400820380180080022008), (670,0x1fc0ef065829c11e06e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10df015a818ec132605b90249818f4192a02a9052d404c60c3a061f031183e64162a000903a8818cc0c5207bb01a880e140c4a0a2501c38048c0c5609e904c382ae40c5a0025021080cc40a8200810320833f40a0607bf031b81d2c0e9a078502d3819b402c603b5016f8190c1cd205a3077380ae400a20255004983c1c006a02150097c06d4106d0123821080cc40a82075103148188c0c3e06330086803240a0607bf02d380232021b07bb03a281cd4019709ad0378403260c3e06230319818a40f7609e9041580d9c1c160b368046c1eec0e8e074b03a6827a4076a0363016f4009608420331030f8188c0c66062903dd815040ea20025004481abc0d7a06b5031583bb40f7e081703a380ed406ca09e88044c10840c3e06230319818a40f7609bb085a81aac0c550025835d81ae411ad00098040819040ea2062307cc82c540c3a0629030f818cc0c5e10030004818b40e66046103128078414de01b500f4818840f760421001281d340f0e078103c28230c05b60637032180c6c064a0089034b81aec0d6606ad026b83fc413d2062b03df821e4166e0df1016680cf4067604bb025a831a40c72095f071880514007a0b2b031e818ec085202f104ec810f20113002503c28190c0f0e063700f4818840ea20421030f8188c0c66062903dd81d3405b600090230818940102064100f0806d40c3a0f99058a829bc0c5a062f0801827ec06ea00c700628045c0c76045b002480bdc01120145031c80b1c059e08790326800fc0cd20667001e806040926063c8044c187c0c3a062307cc82c540102064103178400c00120461031280784004a07850321827ec018e045b031681e1c06ea063b017b806d414de0049008b818dc03d2062103a8810840c66062903dd81d3405b60733004484024041609e90384821e4166e066904f0823da0113012b008b8097c055a00c903c28190c0d9a0787031b81aa40842061f0311818cc0c5207bb004081904036a061d07cc82c5414de0733000d8400c0ea206310313824ec1fb606f1043d80b1c058a07090337803440cb60639031580d4c02460f2f05de8227c041605ed06c68046404e6024d00868020c045a022b02f881b6c026201930097802241162063d012382e540545002580f481884001204610312802040c8201e100da818740c3e062307cc82c5414de062f000d8400c05e60643023380094011a06bb010283ae40196013e8046c07a40c420025038b8187c0c460633031481eec0ea20bd504b08119c05e6064302108002408c2062500408190403c201b5030e83e64162a0a6f031681ccc0c5e001b0801813fc09f6090106ce8135c097604b504fd8023407f6053d01a98082c027f0b3f080482b240c75008d8040819040c5e10030321827ec022e0621030f8188c0c66062903dd81d4417aa073307cc82c540c3a0383031d82b9c0de2087b079681c2401a20c9907b880d4a004b046701798190c03d2062102108187c0c460633031481eec03c200090230818b40e66062f0040819040ea20f99058a818740c6e06e704408032c09fe04fb0480802341b3a04b502578128c20820c3503ea82f9c12320855031c81bc410f60671026b80b0c004900cb81798190c0dce0467030f8188c0c66062900f4818840f7600090230818940102064100f0806d40c3a0f99058a829bc0c5a073303178006c200606bb010283ae4070610090112818ec127605ef010f81bc41b3a082b070d818ac0a66020f03224023605e60643031b81b9c08ce01e90310810840c3e06230319818a40f7600090230818940102064100f0806d40c3a0f99058a829bc0c5a073303178006c20060751027f813ec12020d9d03228133c0c72039b05f98135c13f60383006380ab404be00cb008b804ac027e063b022d8012416ca02f7031e811440592062b047c83c1c143a008d04c3836a40d1e035300688048c126a020b06c683acc021902c9831d818a40c46061f031981364058a04df01b080b24166e09d904888374209af062903118187c0c6606b30356827a406ce062a81cdc0bcc0c86063703738220408ce01e90310810840c3e06230319818a40f7601e10004811840c5a07330317802040c82075107cc82c540c3a0be7016d80c6c064a04bb025681d240ce207130378821ec004a06b30356820ac0c550025831b803440dce062f0366818740c3e062307cc82c540c4a0a6f0319818a40f760859042d806d4200609fb00638032c022e012b022d80124108a065b00128227c11060c89042e822241116039b04158082c1ee2010d02e6839d418f5039b8322818bc0c460f99058a818740c62062703148187c0c66062b047c80e6c0d0e088d04a98217c10ee088f04318221c10fe067b079f82214130e10708267c1d4403d206210210813fc1b3a0901027d80bcc0c86063703738119c0c5e06cd030f8188c0c66062903dd8002408c2062500408190403c201b5030e83e64162a0a6f031681ccc0036100303188189c20820d7f026e8135c06360325025d818ac1f5a08f903568031c01960117009580a1c0706045b0024818ec143a02f704ec836a410f2043b021e819bc01a2065b001280b1c15f2089f064480b6c0d0e074904a980de410ee079104318297c10fe03bf033c83dc4123a098704f44119e05e6064300f4818840842061f0311818cc0c5207bb0004811840c4a0081032080784036a061d07cc82c5414de062d0399818bc0036100303a88119c09fe04fb048083674099e063700a281b9c0c72104106bf8137409ae04bb025a818ac1f5a08f903568031c055a00cb014380e0c08b60049031d8287405ee09d906d4821e40876043d001280b1c05b6074901bc81e4414be03bf08218082c0a3a09e9033c8261c123904cf83a8807a40c4204210040818bc003600090316811840c4a01e101798190c08ce04ff06ce8240409f6061f0311818cc0c5207bb0399819041f32096105ea812d4099e0145031c83cd41afe0b37031582b9c0d5a0383031d4133e0e2e061f0311818cc0c5207bb03178133c0c81) (ReplayFast.packedGroup 2 0x27f038500ab81894144a002900108014408b600348098c00240246062b03a88187c0c460633031481eec1572062d001281084066205410040819041f320b15030e827a406a2098701c380e140c4a0a250098836740eea0add05b1843941ce20d7d067d800a40c6e074d03a483bb40b4e05bb00b180ed40b460a47031c813840c8a))
def a4 : List (Nat × Nat) := [(4,0x7883a01c20c005b02a406c020), (18,0xf107403841820b6054824406c031), (68,0x1e20e807082d81520a004880d8062010), (70,0x8003b41d00d006103041600af05482881400920488228080028), (100,0x7883bc1d00e105b02bc1520a4050024406c028), (101,0x3401840af05102801240910460228110084), (134,0x1a00c205782a414a0a2050024812208a), (145,0x3c41d00e106082d815e0a904880d8050011), (151,0x17807c02000fa079034012406a019), (152,0x3c41d00e105b02a414809101b00a0040011), (159,0xaa80f107083041720b60548228110079038813c07003601a80c00400110070030014005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1310040819041f320b15030e802b42006109d0053821e4166e062d039a81bdc0de606f503af81e540f8e035501be80ecc19d6072f0284814440ea60327069583a8c21fa072503e880cec0682077503158316c0f7e0005069081fd4096e0f07031c810fc0426076d029640af60c3e06230314818cc006a07ed031a802040c8207cd0312806d4004a06210000804c40012054103a883e64162a061d00b580814043a011108328435c020600ad08018029c10f20b370075803bc01e20665031681cd40de606f5031c818f40ebe079501aa828a406fa041108778124c07660c65039781e3409d2095f020580cec1385021d8310805ac0d7a09e70880844aa006b0131001281884001205410040819040ea2062307cc82c540c3a0629030f818cc1572062d001a827cc043a06250053806d4078606bd00b580814057a063703c3844ac00a210650023821440b920fcc815ec02040c82003501e180814004a062100b581af4057a021d0312806d400120751009882ae40c5a00a7030e8188c1f320b15030f827cc0a820a6503728088404aa1065010f820dc08360e41032140f0e057a0035004081904043a062500da800240ea20131055c818b4014e061d031183e64162a061f00128188413e6054103188189c215607990321818dc046206cf00ae8424c0dce0da9043d81cd406a604670028809540502004700248278c106e027f0013800ec0dae02030582819140546074d01e14119e0c42062307cc82c540c3a061f04bb832c4000e062b031c810f608220429827281efa07870651032081894036a00a7030e8188c1f320b15030f8188413e60d21031c8001c12ee0051012a8011c0092030f041f8278c007e063b031e8145c1306049506c18274a057b0035004081904043a062500da800240ea20131055c818b4014e061d031183e64162a061f00128188413e6054108588190c057202b103cc819140c6e0d2100ae8424c0c720da9043d8001c0e6a097700288011c061e0031031d80a8c0e9a08d304c18034c185902a383a883054119e10e4810ec04c40012054103a880cb419ae0385000d82b1a006b013100048188c0c3e0635001a8333419ae0385000d83962006b0635020d800240ea20131055c818b4004a062102a0802040c82062307cc82c540c3a061f031282894014e01a5001a8014404ae02a3031d80e6c043a10ab03cc83bb40c86063703a38281c1bce066d01a981a4c147a0fdd015e408760c42061d030f8188c1f320b150512802040c820751035e813a42256021d010c82ffa07370621067e81efc06c70a65031b40bce0c3a061f031183e64162a06250512821ec1f1e0dd68151c289408ba0d150681821ec07860dd68098c00940c42000902a0802040c820751031183e64162a061d03148187c0c660db504c68189401560131085581e640c860637013981fb408360eed03df81d1c0f0601a5015180574029606390272813740592045d087940b260c3e06230314818cc0fda0625031d80ab406b2037f031680ad60cfe0de68156c18ec0c3e06230314818cc0fda063707cc82c5400f60b63054c81bbc1aee03e68151c02040c820db50312800940012054103a8804c40f32063701398187c0c460629031981fb4083601a5077681d340e8e06210336842ac0c8606e7005583e64162a061d04c681ad400320051002380a8c006a062d01bf80ab40c76003300e583ddc152d02ad817b8348a034b062903118187c0c6601ab00da806940c7602a98779818f205470621035a818dc0cda062307cc82c540c3a061f04c68006400a20081032081894015600470314818cc04e607ed08558190c0ea20ad502e1818ec1306087b0680818b406fe0d228139c18940156062307cc82c540c42061d030f826340d6a063500da8082c02af09e700ae84192026300810320836d40c4a00ab031183e64162a00250310818740c3e098d0004815040ea2062903198081c026207ed031a806d402d6106500f4404c6010206410103836d40c4a00ab031183e64162a00250310818740c3e098d0004815040ea206290319804c40846021d00b58058c02ae0635031b818e40f0e0cfd0777813841dd606f1043d819140bea0457022e80f540cd60c73031d80f9c1d8e0f808098c02040c82020700048179c1b6a062500558188c1f320b150012818840c3a061f04c681ad40a8207510098818b40e66037f03ca80d6400f6008700f4802140106068106d4821ec048e02f102e280b040c75024781bf81d7c0e660a2901be81e3421f1022d831183e64162a061f03a78319406b610fa8111c1e1c19fa071b010ac369c0e9d01e9831183e64162a0621030e8187c131a06b508958299422010087835a80144010e0aee8098c02040c82020706da818940156062307cc82c540c42061d030f826340d6a067f009880144010e018187258020a0263008103208081c1b6a062500558188c1f320b150310818740c3e098d001a806d40bde0851002484194012b09f106d440096001205410040819040ea2062307cc82c540c3a0629030f818cc0f760331021080094012a10f7001b8410412c20c35048c842d411ae037f01c3818940c7206370378821ec0bce020703168262402920f9503728339c00520131022d8011c0c6a01b90740404c60c5a008103208088c013e021f079084452012b0421000480cc40c3e06230319818a40f7605410040819040ea20f99058a818740262059906da8167c0c4a0eed03cc81efc102e00ab03a6818dc1b3a03b501d980b7c0b2e037f077380dac0c5a062b00c08057402960035031c80254058e01e184ff83c1a0303000902a081d44026205990198810840b3e081701d980dfc0c5a061d030f8188c1f320b150319818a40f760eed03a680b7c1dce00810320836d40c4a00ab04c68009420d60051001a806d40b3a013f810584192026300090012810840662061f0311818cc0c5207bb0040819040ea20f99058a818741572062d009881d1c0e8a0735077680b7c0de2087b077380b1c1d1e066b031c80e1c027d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2bd03cc842ac0c860637009282b6c0c76013d00ae804c41f320b15030e818b406fe02f7069581fc406aa033b03bb81dd40ef20879031581efc107e003f03348198c0822063d031c8274c09320495009c8084c0c8903418004815040ea202bd03cc842ac0c86061f0311818a40c66003503f6818d4004a0621031b8049415b6063b004981f340c4a) (ReplayFast.packedGroup 1 0x1e1c1de40f7e09d3025582a8c1b2d021383a38187c0c4606290319800d40fda06350040819040f9a062500da80144004a0621000080d04009200470004815040ea2))))
def a5 : List (Nat × Nat) := [(18,0x7883a01c20b6054824406c020), (26,0x7883a01c20b6054822006c020), (67,0x23209003401400700290130080022008), (74,0xaa811004801400400170088028010004), (152,0x7883a01c20b605480d8052020), (159,0xaa811106402600f205802801240700290100064014008), (171,0x155019009804801a00b004d02480e006002000c8044014008), (192,0xaa812808802400d005001c00c00520240100044014008), (210,0xe8068032416c08803c816406c019), (240,0x155025c0ae04502180dc03e01780a401c00a), (244,0x8804001e20e805b02c012007102800d8052020), (265,0x2220f107683a01c20b605480d8068020), (266,0x7783b017e0bc058029011808a), (270,0x8804001e20e805b02c012007102480d8040008), (273,0x4001e20e8070833417e0bc0580290114085), (278,0x3b01c20c105f82f01700b605802a414e0a40460218080036), (291,0x1e20c105f82d816a0a904a01c4068029), (313,0xc805b026012007902680d8052020), (337,0x10007f83c41d80e806082d815208803800d8050004), (340,0xe806a83401920c205b028812408a0440158090036), (342,0x1d00e607203501a00cc06482d815c0a9053812006c029), (346,0x2d013007d02c01540700350148080032008), (350,0x7883a01c20b605481c406c020), (356,0x1d00e607203501a00cc064830416c0b005702a414809803e816009003801b00a4040008), (377,0x32418a0b604c02100b003801b00d4040011), (416,0x11107883a01c20b605480e406c020), (433,0x11006602d812007101b0080022008), (461,0x11008003c41dc0e8070834016c0b004800d8040008), (481,0x5002000f607883b81d00e7070835c1aa0c105e02e01600a704b01f40f207002b00d4032011), (532,0x4001e20e8068033c15e070), (542,0x4001e20e8070833c15e070), (563,0x11008003c41d00e105b02400e005001b0080010007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x451004881d2c0ec20759060a82c9c0c8a04c5004ec0ac4180d0091822880ed41012039301c78320a011f00810320818d4036a061d031183e64162a064f06d48001c2156064303a88002400ce062f00018029c1f4e061f031581abc147e0e0100288024c013a020b0790831240d1a004b03338023c168a009106ce819140a0200a183a582502002b10ab0321818740c460f99058a8193c1b52001103a880004006e006703178150400120003002e8014c004a008103208029c1f4e0629030f818cc1dda07bf040b836741d4a0385000a81fb40c6a01b50050818ac0d5e0005051f801440126009d002583c8401cf066703d6402860c6a015d032181b3c0c8202310373819b40c5e062307cc82c540c3a063103138187c158204e50322818e40562000707698080c04020b05013f80a1405020f210044c1a4c003900158000800dc1f4e00670317815040ea203b506ce8190c0c3a062307cc82c540c9e0da9039a800440cda00090001801a4004a008103208029c002a0365027280d4c0c7206b506788052c000e0cce800ac190c0c3a062307cc82c541b520fa7031581abc000a0017003b833c4002a00a1015883c1c12820644800bc281c21c90015832181b3c046206e7033f801dc12c60dc500e5807440416063b0806812fa002307510000800dc00ce062f02a08002400d20025004081904014e0fa703148188c0c3e063303dd8108400220089032781bbc0e2602df000a842ac1e52079903df8205c0c8606a901da81b3c1c860eb101b58359c132604c30690813740c7601d1032284394005e0969015880a14135d0015804481c4c0e6a064f001b80004002a0011000b810840c3e06230319818a40f7607510033818bc0a82000900018009401020641005383e9c0b3e012304f4843940b260a9903ba8140c0e96078501da8190c0b4602b901188039c0086058f00178234c0c7603d104c1818d4040a0a388073c1904046202b903158029c01ce063500da8081414ea0c6d01254039e0b66066d02d880694117203e7031d80f1c14c5008983a880004006e006703178150400120025004081904014e0fa7031183e64162a061d030f821ec0052008900a4809c40102064102108187c0c460633031481eec006e000100018005c0c3a0f99058a821ec004a0683001483e9c014e00670317815040ea20009004480524037a063500d281bc4144e05b30372819b400d203410321843441f260645022e831cc0c7610dd06f58039c18bd03418372800a40d0604210053816fc046206cf078a8258c0c7605b7015ec1174097d01bd82d8806d4040a0c7c80a4c18740c3e062307cc82c5410f606830314818cc0de20081032081d4421560e3f0321818d41e4200d1065e40226004a061d030f8188c1f320b15043d800a40c5206330378810840f760037033681d44000200670317815040012000307d3802040c82059f085583ca40c86074d069380b7c0b3600d103858439a006f00250000802040c820751031183e64162a061d03148187c0c660621001b837d40f7604210199818940de2087b05f38230c21920a61085a80224014e0681001481c2c0c6e098900a4818bc071a001b036481764210600bf05bc83dac1db6063480a4c18a40c660623030f83e6400020df50378818840ea203330530818dc20820639021081eec1376062b05f381c2c004a0037031281874162a087b001480224216a08c30040819040a820eed07118081c0dca014900de8087c04e310b10109c0ae40c8501bd830e8187c0c460f99058a8262410f60681011383ab419da0edb07cb40096000207510316811840c4a0025031b804c40c5e0541019a80dfc001210c88098c1d441f32062903118187c0c660e9f0033801bc0de20035853081882004b046103128000401020641031183e64162a061d03188189c0c52061f031980094084e05390299815040a8606430322818bc0dce06cd080183a7c00ce0055002f801bc0de2087b031082154216a0089033781a040f760c8905f3826ec0586062b047c821fc017e086301438227c10ee068704a982e34004f01bd013e4009608c206250316800040102064103a88188c1f320b15030e818a40c3e06330004818841bea07bb021080ccc0de2087b08208432417ce09bb085a8235c0112063901bf81c2c0c560989010381b940292021103178006c043e0227075683e5c0c7605ef045c4002600ce062f03af80dfc1d4900018040819040ea2062307cc82c540c3a0629030f818cc001205410012818840262003503f681f340c6a06250000806d4057a0799031b80574004e046706d4821e40c9e00d1084e8375c0c5a01e78399800ee06fe07f08013c0af4215606430004815040ea20799031b81b9c004a0621030f8188c0c520633001a81fb40c6a015d0336802040c8207cd0312806d40002013107cc82c540c3a0051009e8049405020adb031d80d0420ca004701018080404260a510280818e41b3a09a30013818b40e66037f017b828a406aa0509028881dd40f6e10ec8013c18e40c6a062500da80124008e064303738188402ba062307cc82c540c3a06310313808c40d9e0a9b08498009c1b52083f0334800ec0cc60c2d031e804ec0272011b008c81264135e027b01588079c115e027105884084e0c3e06230314818cc006a07ed031a802040c8207cd0312806d400a20025031080004068200490023800240a820751015e81e6421560643031b8049415b6063b014081b9c1f320b15030e81d2c0f0207830109808c40d9e0a9b0849800c41b52087b041f800fc0dee063d022880f0c19260c070236811dc003602b1032281254094a0d210496820440c72052904e98136c15510495864280ed20787000902a081d44057a079908558190c0c3e06230314818cc006a07ed031a800940c420637009282b6c0c760081032081f340c4a01b5002880d040c3a0f99058a8084c21260da9041f818f408a2087b037b800040092003f03288011c0062078303a581d1c018a013101bf830ac06aa10fd04af81dd40785) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x149034981ad401320c49004f804a4050a004b056d800f40246063a80a4c0004004a00370033818bc0a820011000a8106c082206390047802040c82063500da818740c460f99058a8193c1b5200070211842ac0c8606cf011881b9c0ea2079903368000c00d200a707d38187c003a0e010028804940502020b056d831240c76004b001e8048e0c7a) (ReplayFast.packedGroup 0 0x560012000300348029c1f4e061f000a8104408360639031a806d4011e))))
def a6 : List (Nat × Nat) := [(0,0x3c41d00e105b02a406c020), (4,0x10005b02d41600a901b0084032011), (8,0xf1074038416c0a9048813406c019), (10,0x4001e20e807083301820b605802a412409004281f40f207403801b009a04001e00d806a02100c8050022007), (11,0x3bc1da0e805b02c015c0a904400d8050004), (18,0x3c41d00e105b02a406c034), (19,0x17c07e02000fa07a036016c09a03c), (26,0x70833416c0b0050021c06c010), (27,0x3c41d00e105b02a406c010), (29,0x74030416a0b0054829010e028), (68,0x8802400a00250088038018008), (72,0x2000e106b83541820bc05802bc14009204502140c0040), (78,0x2f80e106e83540fe07d03c81d00d803c), (80,0x8003fc1da0c1058028007e021), (115,0x12e05701b806002f012805c01c007), (152,0xf1070833416c0a902080d8042019), (222,0xf104881e40e2050026812404801900a0044010005), (243,0x3a01820b505802a410e028), (265,0x1f80b604081e40e2036), (350,0x8003841b80d50680324140060), (586,0x2000ff07083601aa0c105e02c014009c04902280c0040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63703368005c08220423020d810840c7206350003827cc1c02001d010280444050210ab07be835040c8600d3031d808c40dce0c6b060380b9c06220c39075f82f7a002f061d030f8188c1f320b15043d8014c0c6e00370001818941b6a0c49031781ae400020073000d802040c82002503a8818a40c6607cd039a80d440152035306d48407c1f4e04bf000b81e1421560dff0720812040a0610e30372818ec0eea0235087282b4c0c72000700708210c043d00e183a882b4c0c72008103208000c0c4a101f001b8438c0a0600530311818a40c66061f03e6800041f4e0f99058a8187400f2083900a1818d419d20e7507d1403260c6e02930145801e41575001780408190400060625080f80004006e0fa706da818740c3e062307cc82c5410f60c490317801cc097e0053031b819b40d72002503648006c0ea20629031981f340e6a03510054836a40c860c17011880744135e0295014380a340502028b01258093c017e0079027d81efc1b3a0017006482afc09ca0645031c80a7c02960007009c8198400390079831b83c24040a063501e380f8200a700370001818941b6a0c49031781ae400020073000d802040c82101f0311818a40c66061f03e683e9c004a0751020b81e6419fa0ab5025f8438c1b3a0643023f8305c1a7a0293010f8081400230a69031a4000e0002003707d38009401020751031183e64162a061d030f8019c00d2062f02a0800240006063703c38105c0f320053032180044182e087b003c803841b6a0c488070c19040c8602b9031b818a40c46061f03198017408fa0473023f818ec1dfa0bc9053380b5a00bb0637086a8393407760ea68029c0004006e00670317815040ea20003031b833f41b3a078700348009401020641005383e9c2162076308688272416d6047b05af8191403720c8b022783b0c18e6063d01278078c194100118012800a40d06003703358000400ce062f02a081d440006063703cc81af4082e0009002e8014c00d2008103208029c1f4e061d03188189c0c52063303218305c046206cf079080ae404ba028504508258c04fe0997036181b7408fe0b0f06df8130c097e01d503258113c03720bff04e3818f4047a09e28001c1d44000200370033818bc0a8200090001800940102064100538188c1f320b15030e818a40c3e063303368004410f6068300148048c0c860231036783c54210a063b0068803840c6a07ed020d83ad202470025030e8187c0c460f99058a8004410f60683001b819b40002006703178000c00d2008103208029c1f4e10ab085884344024606bd00b1819141b3a04f107c9806e4024a0205031a8117408ae063b0639803741bd50125837281904043e0227013583e5c17fe00148021c1b940c3a061f031183e64162a087b01038087c044e0ead07cb8005608ba063a8008c0044006e066d00008019c0c5e00030012802040c8200a707d381d440c460f99058a818740c9e0da9000a81af402c606e500218190c0f0a10b103b18272402460d9d008d819fc040e0d59010f4048e000200370033818bc0ec610b103c28150400060025004081904014e07510281842fc217a02b6808dc1cd40c9e061f008d4010e00f20015039a8193c000200370033818bc0a8200030012802040c8200a707d381d440c3e02b901188010c0f0a076304e4817e4217e011b86d381d3c0de6035303ba80d9421c90079804081904035601b50025c01040c750043804081904002a02b90372800dc02c606bd030e8188c1f320b150327836a40022066d00008019c0c5e000300128029c0086063b00e5834f41792028301408081c003a0c490331829aa0087008103208009404620015015c81b94006e0163035e818740c460f99058a8193c1b52001103368000400ce062f02a08000c00d200a707d380104040a0bc9061b8183c083602bc8020c18a40c46061f0319818d40fda0314800ac18740c460f99058a8193c1b520735037780044006e066d00008019c0c5e054100018017400a600690012802040c8200a707d381d440c62062703148187c0c6610ab03cc8190c0dce0231036780054008600450020800bc0c76004b031581abc000a007903a581d840eb20ce5040b8140414a20c89031a8108c1b3a063906b2821f402460a3f0075838041a220861032280444027a012500cc80a040212020b010180804094208750467804ec1346086508768046c0232087101ce826bc04f6081f01248191c029204510262811b410da086f04358192c10d2099505fd405260c76063103138188c0c3e063d06b18065c0fca06ed056c822b4012f042d06b4401e60c3a062307cc82c540c9e0da9001b8012c0c560005035780094002a002f031d800040082004308558190c0d9e00810320808c40dce06ef0008819b400ce062f02a08000c00ba005300348029c1f4e075103188189c0c52061f031980ed410120c890091819141a420c8501cb824b407320391031c8117410fe067500a5833740c6a086306948380410ee007901018219c12a608730343821a41146086b004b81924114e012984ca8192a024706430373819b40c8202b10047809fc13b6028106398007408a2014b05e0818e2011f06270314821f410c208750318818cc171a08770431839ec10fd004b801280054005e063b00008010c215606430367802040c8202310373800dc00ce062f02a08017400a60069005383e9c0ea206310313818a40c46061f03198012c076a080905608024407260c890322831cc10fe02b108158276a00970001000a801040086002508558190c0d9e00810320808c40dce061d031183e64162a064f06d481bbc0022003703368019c0c5e054100018017400a600a703a8818c40c4e061f03a583394102e05010528830540c6a042306ce818e40c8a0007007580ac41da6020b010180804160a027f04ed80a340502089d011d804ec19ba033d06ba80464115500158012842ac0c8606cf004081904046206e70000800dc00ce062f02a081d440f32061d031183e64162a064f06d4800440029) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62f002b801840d92001b03a8818a40c6607cd039a80d440152035306d481944203e0fa703188189c008202e704f9803ac040602010188841f4160a033d013f8276c113a02ff06394005e006e00030312836d40c3a061f031183e64162a087b0624818bc0d7200010039800940d92001b039a836a40ca2008103208407c0c52063303e683e9c00a6) (ReplayFast.packedGroup 0 0x53830e8187c0c460f99058a821ec1892))))
def a7 : List (Nat × Nat) := [(1,0x3c41d00e105b02a406c019), (8,0xe8070836019a0b60440214090036), (10,0x1c20d906482d80a8036), (11,0x10007883a01c20b6054816006c004), (32,0x7883841aa0b60548214090036), (33,0x3841b20b604202000f2071037014009a03601800a4032008), (37,0x78838416c0a90428150090036), (41,0xfe07e03e01e20e8070835419c0b605482640fe07d03c81d00d806902f01600a004f01b00d405002100c004401c004), (46,0x2000f807603841b80d005b02801300850300160098036), (60,0x2980e806c03401980b604402140f2071034817006c011), (71,0x169c16c07f03e81ec06c01e), (75,0x5481b60d503901680a8053), (100,0xbe83a01b00d006602d811008504001e40e206e02e00d8060011), (141,0x3bc1d80e805f82f016c0b0054821406c028), (148,0xdde07d03d81980c803b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61039a8043c21d607190644821fc10c608770433821cc10d2086b03a0836e414160637032181b9c02ba066d04f981ae4004a06c9000d81d4406a200a906d48049408da07d1014380a040516086d005f828fc003a09a306d1818ac1dce0951031c404e6087e044702634043e00060625030e8187c0c460f99058a821ec0c52063303e6802040c8200110020806a40c760a0b000b818f4006e000106da831240c5e0073001281b240036101f07d3802c4019200f5820882b0a0193061d030f8188c1f320b15043d80044002e063d0001818940c52063303e6802040c82101f0000800dc1f4e004100d4818ec05ce0311017f8282c0c6e015d0087827cc1b6a0c49031781ae400e6002503648006c0ea2073501a8802a406a60da9031c8001c01c200c9020d8109c20bd00c9831c818ec0ca2081902638191403ca0447083e810fc067a03c105e5402c60c6e064303738049403a20d168020c18740c3e062307cc82c5410f60011000b818f4006e00010001818941b6a0c490317801cc0ea20629031981f340e6a0353004081904203e0fa7031a80104083603e10534833a4156603c707d0818ec0c6e077901ec818e4029600f503ef8012e16ee0642800bc02040c8201a100cd8012a00230001001b8000c0c4a0db5030e8187c0c460f99058a821ec1892062f002b8018400e6002503648006c0102064103a8818a40c6607cd039a80d440152101f07d38005c084e053902998190c0c8a0231000881b8c01620639009c8131c027a029501258278c040a0c73045f818d201630017029c8190c002206e300408190400060625080f800dc0c3a061f031183e64162a087b0871800940462053303228109c1b6a0c49031781ae4000200570030801cc0d92001b03a8818a40c6607cd039a80d4401520da907d38001c041a00e10058804e4098e013d030c80a4c0192021f010281fac0c6901398321819040c6206270314818cc091e049d02498321c18e6086104ed821d4011e0ba1038f832220163020d032181b8c0c820231031781b240c6206270314818cc0246027f0092809bc1ede026d02638192c03ca09c7009c8014e04ca024a8008c005c0a660645029c8190c084e00370001818941b6a061d030f8188c1f320b15043d831240c5e06b900008015c00c2002503648006c0102064103a8818a40c6607cd039a80d4401520da900088014c0c7200070070802c409fe0d9d009e80a54024609e300a58054418e6063704e2818d2027b06430118804940dce0637023e811fc1912013b804781f3a024b064301188301c135e01cf031d4048e0d920295014380a3413c60acb005f402c60c8206430118818bc0d7206c9030e818c40c4e06a903c3818dc0cda014b00e8826bc052a028701458092c13c600bf07978048413460241011d802c40daa0ba68029c14cc0c8a053903218109c0006062506da818740c3e062307cc82c5410f60c4903178006c01020641001281d440c52063303e681cd406a200a9080f800dc01fe04ff070681aa400a6063700ae807440c6a004104d782acc0c760295055e818f201ff0751030e8187c0c460f99058a821ec0e6a035303ba8139421c90053832181cd40c46062903198187c0f9a0081032081aa40e9a0787031b819b403a209af014583cbc21d6063b00678037c15e606348008c02040c820025000b814e40c860231029981914084e00370001818941b6a061d030f8188c1f320b15043d831240c5e06b900008015c00c2007303648006c0ea20629031981f340e6a03510054836a4203e0fa70263803fc00220053012580abc04be0265005f823e41f0600b50091804940c720493024f8139418e604ff015381d2c011e09cb0644404960a66064502138000c0c4a075100f28038402720407020481ee202470d9d014e80a6409fe06a904ed4004601020641000181894203e06230314818cc0c3e07cd001b8048c0c72014b00a8800440c6d0123804081904004a06430118800dc0006062506da831240c5e06b903648006c0ea206230314818cc0c3e07cd039a80d4401520493031e831cc1666024f031580a5418260d41031b818ec02ba0040807fc1904000e06630332818e40926049f031e831cc20b1005380408190400060625080f800dc00020db5030e8187c0c460f99058a821ec1892062f00398005c084e0fa70263800940a7206430118814cc0c8a06b903648006c0ea20629031981f340e6a035100548014c0c720493031e831cc1666024f031580954052a0c1306fe835040c6e063b033683c6c0081005380408190400060625080f800dc00020db5030e8187c0c460f99058a821ec1892062f00398005c084e0fa70263800940a7206430118814cc0c8a06b903648006c0ea20629031981f340e6a035100548014c092604070204818f418e604ff0599820040c5600b504f64014e00060625030e8188c1f320b1506d480384002e05330322802040c82101f001b800041b6a061f043d831240c5e0073021383e9c098e01e50012814e40c860231002b801840d92001b03a8818a40c6607cd039a80d44015203530328818c40c4e107d019d803d413e60203010082c1401fe0053031d82ce40246063703c38435200a70017029c8190c0c3a061f031183e64162a087b0314818cc0006062503e68282c00a606e7031b4048e0c3a062307cc82c540c3e003704f98000c0c4a0da900708005c0a72064306da821ec1892062f0040819040ea20b39006b818dc1efa0e0d00a08377201ff064303128407c01fe012301f480eec07820fa1031b82cac0c7501238321818940c62062703148188c0c3e063301ef835bc08920c6b02468125c06220c89039280b9c05d2087f0339818ec165e086300dd82d7201eb061d031183e64162a0da903288187c10f6008103208000c0c4a101f0314818cc0f9a0001001b83e9c0c6a0ce901f08259c1add00e1804081904203e06230314818cc0c3e07cd0075803d41a1d0053804081904004a0017029c8190c04620533032280004006e00030312836d400a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cd004081904203e0001001b83e9c0c3a0f99058a821ec0022004100d4818ec05ce03110505818dc002e063d06da831240c5e007300878034c02820c390213804e2028306310319818a4000200370001818941b6a061d030f8188c1f320b15043d831240c5e005700088005c0c7a07cd004081904203e0fa70020806a40c7602e7018880bec0c4e) (ReplayFast.packedGroup 0 0xc981888043c0a72047504e6830e401a600c88087c188c0c520633030f8000c0c4a))))
def a8 : List (Nat × Nat) := [(8,0x7883a01c20b6054816006c004), (11,0x78838416c0a904281640ae036), (32,0x7883a01c20b6054812006c004), (37,0x3f01980b603c81540a004d022010406c00c), (41,0xa783e010007903a01a00b0038), (88,0xfc07083741980b604001e409204401e00d806a011), (100,0x3c41d00e106c035c1aa0b6054828013209404401800a804d02480d8030004), (112,0xf107082d8152099027811c06c007), (122,0x7883841b80d806b833c140060), (127,0x1e20ef074033c16c0a904400d8050004), (145,0x2fa0f8067030010007f03e81e40dc058028013c08c04101c00d406000e), (146,0x5f01f80e106e82d810007903600f006c035), (156,0x7083701b00d706a83401880a004b82500c0054), (157,0x169c2f80fc05b02000fe07d03a017006c01e), (158,0x17c07e03841ba0b604001fc0f203c01b00d403c01c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1051079380574208206388007c18b40d06062307cc82c540c3a061f0326821e4000204d1031a802040c820751000781894014e01b500148050c02921041001a818e4028a063680a4c18b4000204d1031a8134c0102064100b58341c21560543065a8190a0287061d030f8188c1f320b150000813440c6a000f0312829bc0c5a064d043c8134c0102064103a8801040c6e0035004081904000204d30268818d40c5a061d030f8188c1f320b1500078189414de0041031b81e1c0152002900da81a0c0c9e064d02668132c0c5206330631831840c7603cd059a829b40e3a0e7f021d83c64047206390649843642156053905b58434c0d7a0f648054c18740c3e062307cc82c540c6a0a6f02118105c008206368007c18b40d06064f0000813440c6a04cd0269802040c82062307cc82c540c3a0629030f818cc0f9a000f027b8108c084204170855818841ef2063706c28190c13e600d1011881b3c0082014300d4806840c76063d06ca8324c0152107f08424050e0c82062d0321808c40c3a062307cc82c540c3e063504f981a0c18c60c7d031d8032605da0c928020c06d420a1000f831681a0c000204d1031a8134c0102064100078029c036a002900208190c004a0cb48020c42ac0a7205d1025f4003e00020db30311818a40c66061f03e6818b40d060f99058a818740c9a08790268818d409a6008103208003c0192004103c2842c40a721053084a81d9c097e062f0645839ac028306c90079c32e418990041804081904000204d1031a8188c1f320b15030e8187c0c9a08790314818cc0f9a000f0064836cc0c5a04d303218009419be062f08018004c103204bf0322813ac008100c980d4806840c76063d01718202a008300810320800041b660cdf03178400c0c5a06430367808c40c46062903198187c0f9a068307cc82c540c3a064d043c8193c099a04d1026981d4419560c4d031d80bb40cba0f23064981c340e0e02fd06b5818f41caa0815035c81cfc1666003781b6818aa002706cf011881a0c1cd601ad0008c32e41901000f83168188c1f320b15030e8187c0c9a0879004081904001e070d038380bf40c7a001103218004c004b0543015d812fa0027062d032181b3c0102064101188000409a2063500d0836cc0c46062903198187c0f9a068303278133409a60f99066f818bc20060cab0626824f40c76065301768197404be0261063f8324c020a0e6b06b5803dc103204c7025f839540c720645027581ae4146e0b83005f8368c20490011804081904000204d1031a80bf40c7a01a1017c836cc0c46062903198187c0f9a04cd02658134c0f0a10ab0858814e421a21053084a82304097e06450317827f41a1601d9082d81aec123e104d031c4003e0c46062903198187c0f9a062d03418193c000204d1031a81334099604d3004081904061a0311079180d14015203850668818bc0036000f031082f9c123208c304dd823a40c5600110321814e41c050011835681b241e420cb50066806b4017e081907c14003e0c5a062f03648006c0d0600010268818d409a60081032081d440c46066b035c8000c0c860f21065a80334035a01a1005f82064098e04bf031e83e0c11f20645027581234092e00b503cb4000e0c5e06b9030e8188c1f320b15030f8000409a2063504f98006c0102064108558434c1a120a8502dd838e200030081032081d440c460f99058a818740c52061f031980004004a003707d38000c0c4a07cd06da8407c187a001103268193c0cd60683043c8043c0152038503178006c0d920061002b801cc008206350686802cc083603e10674818f40c720f8f0388803cc0e1e070b01a980c441e46073d004c82064098e10d303228078c0c860c73040e808c41e420c89084280aac011e0013000782334054a08e3083e402660c46061f021b81cac18ce063a8020c00940006062503198187c0c4606290000800dc1f4e0db5004081904203e0f99058a818740022064d043c8043c070a062f03648006c015206830327830f4008200990321808c41a62063b0239818dc01a200b0804cc01040022008103208000c0c4a101f0000800dc1f4e10ab029c82dac08ea048100b5818dc0c7610dd05c2401060c3a062307cc82c540c3e003704f98000c0c4a06330314800041f4e0db5004081904203e00110326821e4021e038503178006c004a00a9061e81f340082063d00d08026402ba00c903c2842ac0a7210d301028131408360421082b4043e0f9a105c8064c010401020641031e80684013206430373800940d9e02310008803440c3a062307cc82c540c3e003704f98193410f2068303358193c0006062506da830f4203e0629031981f3400020fa703a88400c00360061002b834c4210a063b017683c8c0e1a0353039b8210419260c890064819140a66081906188106c1ad500c983218190418e6008f04ed402660c7a062307cc82c540c3a061f00088193410f2002503418000c0c4a0db5061e802040c82101f0314818cc0f9a0001001b83e9c0ea20637020b82ad4103204bf0321819140a820543011881b3c20360c73080181ae41002024f0599823e4016a025d019c820ac0132073d03e483c8a0083061d031183e64162a061f001b827cc0022064d043c800940d06066b03278000c0c4a0db5061e802040c82101f0314818cc0f9a000107d380bf4104a030d0791802a4070a062f000d81b240d720041031b81e1c082e0ab50321808c41e420d310842803340c7603cd005f82cd41d2608f88020c00dc00060625004081904203e000107d38188c0c520633030f81f341f320b15030e800440c9a0879017e80c34070a062f035c800940d92001b0054820940c8a0f2304f981a0c0cd6064f06da830f402ba00d1044a8421411260231011a802fc0c86063b07c1823e4016a07850855814e41bfe0cf70645813c413ed001180408190400060625080f836d40c46062903198187c0f9a0001001b83e9c1f320b15030e821ec1892062f003980044002e063d0020806a40c760a0b0173803240c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bd019c8058e19ee036c80a4c18ec0f0e062d0040819040c4a00a700008132c0c52063301f68261402920643029c8232c1e55014983168000409a60081032081d4414ea014880a5c18b4000204d1031a8134c0102064103a8805ac02a210ab031c8190c02930d51065a80ac40c8901438014818740c3e062307cc82c540c6a0a6f0341803440cde) (ReplayFast.packedGroup 1 0x14981e681144166a0a6d03c9818f40e92074100a4818e40ff20115008883c8419ba0643069d818ac09de))))
def a9 : List (Nat × Nat) := [(0,0x1e20e807082d8152036), (1,0x3f41e20e106e03601aa0d006002d81520a001b00d402200c), (7,0x1e20e106e036016c0b4054828006c005), (8,0xf806402d010007d03c81d00d006102c014009203c01c00d4048005), (9,0x57e07c03c41900c205a0288140099049022811008003e81e40d006102480e006a005), (18,0xf107083701b00d005002040fa079), (27,0x7702d81600aa053023806c02e), (32,0x190079034014009a04901a8064010005), (76,0x37418a0b605a0254108036), (84,0x3c41c20d106402d80f206801b00d4032005), (100,0x7e03e01c80dc06c03541880b404c81d00a8015), (121,0x7c032016808003c81d00d0058028012408203c01c00d4048005), (135,0xe806c03081700a90510280132092045021c050018), (160,0x3e01900b404001e40e806802c014009204101c00d4048005), (161,0xe106402d81600a905001a00b004d01b00d4032005), (164,0x7883b01d20e106e03641aa0d006683201840b605a02c01520a204c021c10807903401600a8050026012408a03801b00d404801900a0044018008), (165,0x1e20ec070834016c0b405481600a203801b0090028011), (177,0x11007702c015e0aa053021c0a00300170044018008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64d043c8134c039610cf080480c6c064a00a880e5c18bc0036008103208400c082e07870000813440c6a01b5030e8187c0c460f99058a829bc09a6075100ae805ac02a210ab07f7818e40c8600c7012f83544167e00490126819140c760da506398090c201e049301ed80c04089501b980cd8105c0f0e006b0000813440c6a00810320806d40c3a061f031183e64162a0a6f00078133409a607510314818cc0a8203310310806e42006001b035c8433c02d601510855813f40c72064302708297c133206cd00d5823e4008e01bb80638030a037303310310819ac001e075f01bf80c74064e054100cd8105c0f0e006b02a88000409a20635004081904036a061d030f8188c1f320b15053781ccc0c9a087902658134c0c52063303ca806e4164a01cb031580754181601cf0110831c4219e0111005380404126e00db03a981e4c0e4a0ddf03b580fbc0c7209d90557806ea044304d1031a802040c8201b503998133409a607510314818cc02d60151027e818e409c20a5f03228316c06e20509015880dec03cb00a704288076604ae083680e7c188409a20635004081904036a061d030f8188c1f320b15053781ccc0c9e04cd026981d440c52063305c08035402d60151027e818e409c20a5f062d80dc40a1201cf01bd407560c4204d1031a802040c8201b5030e8187c0c460f99058a829bc0e66064f02668134c0ea206290319818ec1e4a0b81006a805ac02a204fd031c8138414be0c5b01b880df4039f00a706eb4072e000204d1031a802040c8201b5030e8187c0c460f99058a829bc09a603310310801ac0aa2019b00dc82c94001e054103ca81d7c06fe0327020b8193c0c6607d30495819140396063b054082e041bbe0151031c4072e000204d1031a802040c8201b5030e8187c0c460f99058a829bc09a603310310801ac164a000f01bf80c74064e054100cd81ccc0c9a08790266818a40c660c0b00e7813940f6e063902848054416a601ca80e7c02040c8202b1019c81884082e07870000813440c6a01b5026981d440c460f99058a818740c3e04fd00b581b8c18e210cf0110802ac136e0c0f04c78083406da0dcd031c4072e0c42063500da818740c3e062307cc82c5414de06290319813940f6e063902158054413ea0111008081fe401b601bb831e81144088101b9818e8003c06fe075f03a8815041d46055f03ca81584066206210335815740a96058b01938105c0ade078700358154c000204d1031a802040c8201b502bb818740c3e062307cc82c5414de054703998193410f2064f02bc8159c09a6057f0266816141d8a062903198156c0d2606af035e81ad40ab2062b02c0842ac1f5204fd02ab8263c173a033905eb824ac0b0e064302b6818e40f6e054902c4819140aaa0701038280544128a0b3b02a7815940372056b00d58153414ee00d5006d815cc0c76056303c9810ac0a12076901f8815c40b06044102bd815a4097a045102be815d40c7a08c702a2406ae0056002900d5406e60c6a01b5030e8187c0c460f99058a829bc00820c7d0015806ae005a063b0284828a20337006b0000813440c6a00810320806d40c3a061f031183e64162a0a6f000781ccc0c9e04cb026981d440c520633031b8066c0c420b2500ae81a4c0d7206af0020831f40c5e062b0015800b4064e037f03af818ec14520daf0695830940e9d019b8000813440c6a063700688193c099a0d8500358003c0c460f99058a818740c3e064d043c8134c0102064103a8818a40c6607bb021080cc40636032503178400c0036019903ed802a40d5a0ff1031581d0405a603390679406660c6a064100da818740c3e062307cc82c5414de00c7012f8045c08b60ea900248092c049a01050016818ec0a260193021d811440c7900a983178006c010206410801800040c520623030f818cc13f600bd032181a9c0f0a053906114003e000204d1031a802040c82062307cc82c540c3a061f03168003c0152063700688065c0c4a00a70537806d42122006b803580662032f00010268818d401020641031183e64162a061d030f836cc065a032f0195818bc0c42001b035c827cc163200c507e2402a6001e062d03418188c1f320b15030e8187c0c9a087903278000409a206350269802040c82062903198105c0152062503e6836cc065a032f0195818bc0c421003000d81ae413e6066b07e28097c018a00cd0699828f418e20ccb031d818e402d60bbb0855819140c8602310790824f404a2063d0122831e4092603db0494402a6001e062d03418000409a206350269802040c8200a700da800a4015201970321832d40292001b0196818ba032f00010268818d40102064100da8105c0f0e062d02668132c09a60623030f842ac2162053900cd8065c065a031702e882d5c0c5e0d1306264066e21a60199819981882032f064100da8029c0c460f99058a818740c52061f03198116c018e02570125808e41c6a062f035d82a120153062d00148000409a20635004081904036a061d030f8188c1f320b1505378029c082e0787000781a0c0c9a0879026981d44061204a900a48190c215600a90277818e41cae0e1307d38052c0d7a0c6108328424c21c20c7100a7c0f3414d901498000813440c6a00810320806d40c3a061f031183e64162a0a6f03168029c09a602310367832d40fc6001b019a818ba0153000f01848000409a20635004081904036a061d030f8188c1f320b150537818b4014e04170326821e409a606290319842ac21a2014f0054818840f760333038b80cc420120a7d07d6402a6215610d10322808340102064100008134c09a206350316818740c3e062307cc82c5414de014f0020806d4014e00290341829d42162000f025d80c24082e078702668132c0c52063307d38431c0d7a1007087083ffc158a0fa503174003e0c5a0683031183e64162a061d030f8193410f2064f0000813440c6a04d30040819040ea2062903198003c203e01b703128029c14de002900548050c0c6e0787001a819ac02960c630630805240c75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62103dd81c5c1fe101cf8040819040372062f08018066c00d600010268818d4036a061d030f8188c1f320b1505378003c0c9a08790269818a40c6601cf031081eec06360325079a802a40c7200c7008b8402408b600f7807b807560cba010480e7c02040c8201b903178400c0336006b0000813440c6a01b5030e8187c0c460f99058a829bc001e) (ReplayFast.packedGroup 0 0xcdc193410f2062903198066c082e01b903178073c0d72))))
def a10 : List (Nat × Nat) := [(7,0x7883841b80b605a02a406c005), (53,0x1c20b605080d8042019), (84,0x14007883841b80c005b02d415209e04e00d8060020), (123,0x2900c803401600a204f0248054010005), (164,0x78838416c0b4054828413007d01b0090032014), (167,0x3b01c20d50668244098045), (203,0x78838416c0a9050826409a036), (204,0x14107c03841b80c806202d816a09804001a008803801b0080032005), (205,0xaa80f1070837016c0a9050826012408a01b0064014005), (213,0xf306082d816a0a901b006402a005), (221,0x8c820008203e01e00e0060020), (229,0x1e20e1066830016c0a904c021c0a20360180080032011), (234,0x14806401a00b00490230054010005), (236,0x11907c02000fa079034016006a019), (242,0x7c026010007d03c81a00b00350100064022005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff501e7830740c75023d804081904015a037f031683244052a0a9b031b81e1c1fea023b886a818ec079e0c1a8110c186c215501e38070818bc0a8200010268818d4010206410001806d40c3a061f031183e64162a0a6f0007836a409a6064303c2842ac212a102703b18059406fe05230316808e42196024b0034816ec17350195831781504002e00010268818d4010206410001806d40c3a061f031183e64162a000f043d8132c0c52063300ca8190c0f0a10ab04e481d8c09ee052302938130c1d4e08cb0398820240f6901958070818bc0a8200170000813440c6a008103208000c036a061d030f8188c1f320b150007821ec1b5204d303a88073c09860ea70227806640c7a0645001e803bc03c60c7300ca8099c106e0b210126818b4015a0f6280e7c000409a20635004081904000601b5030e8187c0c460f99058a829bc001e0da9026981d44082204230210818e40c4200070669809840222083704bb800240c5900e1831781504002e00010268818d4010206410001806d40c3a061f031183e64162a000f043d836a409a6075108588190c056202bb032280384033204c3020881084082e04ed031c818840c6e0007070081abc0c560395041a826cc0337073f047240666094e0e21024883a9c020f03b50404824b201c302b1032280aec0c5e0541031a8188c1f320b15030e8187c004a09cd026281084082e06390710818840c6e000705608380400cf06af03154005e00020081032081d440c520623030f818cc0f9a0db3080f8019c002e0067030e8187c0c460f99058a8003c10f60629031981f3420aa000106d98387c09a20635004081904000601b505378134c00360e9f00dc8337c150a0a7f0062818ec177e0a0b031b4019e0c3a061f031183e64162a000f043d818a40c6607cd082a800041b660e1f0268818d4010206410001806d409a6006b01968065c060a062f031b82824003606b9053f818ea0007061d030f8188c1f320b150007821ec000204d1031a8134c010206410314818cc0c4a07cd06d98387c20aa0003019680cbc032e062f031b8006c0d720a0b058e818ea00070081032081894203e000106d98188c0c520633030f81f340ea20003000bc18bc0a820ccd082980e1419ae04c5032180ecc05620e2103224000e0c4a0003030e8187c0c460f99058a8003c10f60629031981f3420aa0da90000813440c6a04d3004081904037200170208813d408460417031c818dc000e00e1082f83802002f00810000818941b660641000d8337c1c3e06c900dc8400c0006061d031183e64162a061f0268818d4001e087b0314818cc0f9a105504f9830f4203e0da902668134c00ce063700ae819b41d0a0cd9025f8131c0c76053901738190c04620c3706498005c01a6063d0249818e4000e00e1068e8007200cf00810000818941b660641000d8337c1c3e06c900dc8400c0c3a062307cc82c540c3e04d1031a8003c10f60629031981f3420aa09f3080f836a409a60787050581c6c0c7601a9011a829fc04960ba300398434c04be02610299813ac098e0643066d802fc19a60645086a80fec11f20f83005a818e412fe0401002ac0d140f610003830e8188c1f320b15030f8000409a206350007821ec0c52063303e68415413e60db3070f802040c82101f0269810840656005503178400c003601b90001818dc0f0e0a0b086a818ec079e01a9011a840420007000106d98387c01020641080f801540c5e06c90195806e4003610030210818740c460f99058a8187c09a206350007821ec0c52063303e68415413e60da902698057400060cd900d68005c0c7608190263818f41a120db903228124c0c8606390373808c401c2010701308045c0512005f85538094200ab032b021081504199a04be8001c18740c3e062307cc82c54001e087b0314818cc0f9a105503368000409a2063500ae80cac084209f306d98387c01020641080f8134c2006001b066c8337c0c76000306dc8190c04620a388007c0004001e00550312836cc1879005580078000400aa0db306d88387a00ab00010268818d40102064100da818740c3e062307cc82c5414de000f03998193410f204d303a8818a40c66019b002a8150406fe075f01d98006c00be06210820800d40f76042105f3827040c72063704c7819c401a2014300a281a0419c605e903e0800b6005a0f26802fc066c00aa000f03af81d440a82037f01d9806e40036008103208400c000204d1031a806d40c3a061f031183e64162a0a6f03278133409a60067002f818dc1b0a00d10592806640b4e084d085581b340c85005f802a8003c0ebe075100cd8150406fe03b30033819ac0372008103208400c000204d1031a806d40c3a061f031183e64162a0a6f0269818a40c660417002f8433c20ca07bb00e5c1c5c1cd1005f804081904200600010268818d402ba01670683840041d4d005580cd8000409a20635004081904036a061d030f8188c1f320b1505378193410f204d303178400c0372005500338017c164a10cf00e5818da00bf062f00cd8015400ce066b00dc8006c0102064108018000409a2063500da818740c3e062307cc82c5414de000f0326821e409a60629031981eec084201cf031b8017c02ba0e3d04d683fdc0c76074d07eb4073e0842061f0311818cc0c5207bb03178019c0372008103208400c000204d1031a806d40c3a0f99058a829bc09a6075100e581c5c20ca0e68802fc18bc033600550033806e40036008103208400c000204d1031a806d4001e064f02668134c0c6e0d8500688057403320ff707d6843440c8500558317806e40036008103208400c000204d1031a806d40c3a061f031183e64162a0a6f00078193410f204cd02658134c0ea206310313818a40c6606210820800d40f76042105f3821540c72063704dd80b0c01a20145031580404022e012d00548399c00aa005f0644821fc10c6087704a9821140c860539046082f1a0373062903118187c0c6606b90356818841526062a80cdc188c1f320b15030e8187c0335) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62d064880a541536063703c38393404750243830e8187c0c460f99058a818d414de064103af81d840eb2062d051b82c9c19220639031e809840483014d03d9408f601c2062f02a08000409a20635004081904000601b5030e8187c0c460f99058a8003c10f604d303a880654097201e30110808f40766074b03af818b419220295054d818dc21aa) (ReplayFast.packedGroup 1 0x8ee0c3a061f031183e64162a000f043d8134c0ea201e300e7808840992024301d9802b406fe))))
def a11 : List (Nat × Nat) := [(1,0x3c41c20dc05b02a406c018), (7,0x3c41c20dc05b02a406c005), (11,0x3c41c20dc05b02a4132036), (22,0x6402540d0058027812408802400c8030010005), (42,0x7703a417c0b905782a411c02e), (47,0x17c0bc05001f80f806002000fe07d03c81d00d806802080f0070030), (51,0xb605700d8062011), (112,0xf1070837016c0a90500204080036), (131,0x10007f83841b40d506082f01600a0049022810a040), (202,0x1e20e106e036416c0a90500180080036), (204,0x2000ff07c03841be0dc06c83201820b0050026012408a04281800b0040), (205,0xee07482f817a0b905802bc15202e), (220,0x78838416c0a9050010406c031), (229,0x88034019a0b005002441100500180080018008), (231,0x2000f107083701a20b605482000fa036), (241,0x1e20e106e02d81520a003e0184080036), (272,0x7e83c41c20b605481f40c2036), (285,0x4001f00f107483841b80d8064030416c0a905002000f206102c010006c019), (286,0x1e20e106e036416c0a90500220080036), (288,0xa403200d006102b813c092008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af07668126c0c71028d8268818d40102064100da8134c05620837014640a660c520623030f818cc2215028d8310813440c6a00810320806d40e6a04cb026981d440c520623030f818cc0c5a037f03af80bc40f8e0acf06958276416420c09039d818f40f2a08bd0602409be0172031d01938000409a2061d031183e64162a000f06d48134c0c6a00030035818840c3e0a6f004081904036a0b9b0328821ec099a04cb03a8818a40c6610d101ca8190c04de0837031680dfc0ebe079505678302204df04e3015c80ac412720f1104f68126c032b0ee706af405d6000600b900358005c000204d1031a802040c8201b5030e8187c0c460f99058a829bc001e087b06d48134c096e04bb00ba842c400360643031780ac4066206450310806540c760451031e803bc04a2015d07f5841bc015a00a70088818b41962075f03e9818aa032b00b900ba8006c0c5e03310310802040c8210b1032180ac40c8a02b9025d8000c00d600010268818d4036a061d030f8188c1f320b1505378003c1b5204d303a880a4c0c6e0ba50576818ac0c7206af069c405d6017204bb025b8000c00d600010268818d40102064100da818740c3e062307cc82c5414de000f043d81cd41b52065103a8805d4066201950137802b4015600a7031681d7c0f2a028d031d80a4c0c6e0787038d82bec045a03568149c188409a20635026981d4415ae00cf00ae81abc0d7a0c2d0315842ac0c72064307d482d82051b01750001802040c82026f0053818b40ebe00ad005c80cc40c4204bb025b801ac000204d1031a806d40c3a061f031183e64162a0a6f0007821ec0e6a0da902668132c09a607510314818cc08a20937017881f1c159e063d03c6834ac086a00ef086a805741736106f0590804440c8a0a650476409be01720175019881884096e000300358005c000204d1031a802040c8201b5030e8187c0c460f99058a829bc001e087b06d48134c04de063b0228818f41fd6015d0128409be01720175019881884097600010268818d4010206410001806d40c3a061f031183e64162a0a6f0007836a409a60751013781a540d5e06bd0315842ac0c86083b01178098419b60cd3013fc18dc04e30fa9031c409be032a00b900ba80cc40c42031d0193812ec096e000300358005c000204d1031a802040c8201b5030e8187c0c460f99058a829bc001e087b039a836a409a6075103148433c21e20ad7069c805ac21aa0637031c842ac0df603cf04cc8389c1c6e064303a78307c1806079503164065601720175019881884097604b70001801ac002e00010268818d40102064100da818740c3e062307cc82c5414de000f043d81cd41b5204d303a88400c032a03a707f081ae4219e063b031b805ac02a210f1038d842ac0c7204fd03a78190c13320d9d0345820ec0c560257012d8001420d90175805c812ec0006006b000b8000409a20635004081904036a061d030f8188c1f320b1505378003c1b520651043d8134c0c52063303178400c032a063b013681ae40d7606ad0310842ac0c5607bb018d80c940c860df10634820ec045e0257013080a54137e010500ba8308204db00810320818bc20060003005c801ac000204d1031a806d40c3a061f031183e64162a0a6f0007821ec09a60629020282e5c14fe06430316842ac17320765031b843340a4502678550828e2032b1003031a806d40c3a061f031183e64162a0a6f02288403c0c7a003d801e8038601de0feb00248039402260104805cc000409a20635004081904000601b5030e8187c0c460f99058a8003c10f604d30314818cc01c2001b074f806e4032a00b902a08099a01730195005c818a40c3e06230319818741f320b150007821ec000600e1074f8006c0102064108018005c000204d1031a806d414de0da902698073c09860ea7022783f94201e063d03dd830d402ba0fea8133c19042006053902998190c0c8a0b9704fd818ec04be0451063980932032b00e100dc818a40c3e06230319818741f320b150007821ec00060e9f000d8005c1b52000102688134c0102019502a0809940a7206428132c19042006063500da818740c3e062307cc82c5414de0b9704fd82dbc0c7600c7008b84024046202330024818b41716023b8334808861a3e063680cac02e401c2001b00e7812fa017300e100dc818a40c3e06230319818741f320b150007821ec00060e9f000d802040c821003000b836a4000204d102698065404420643011d81504017201cf06488095c052a030f054d818ec04a30637011ec1e1c1c99023b83208400c0c6a01b5030e8187c0c460f99058a829bc172e09fb05b782d240c7610090119818b402b20b8b031b40886032a00e100dc818a40c3e06230319818741f320b150007821ec00060e9f000d802040c821003000b8000409a2063500da829bc1b5204d30855814e421a204f70302805940c8a04c9080383fac2012063d005e8124c0d460aa5031c4065601c201b903148187c0c460633030e83e64162a000f043d8000c1d3e001b004081904200600170000813440c6a01b50537836a409a60751025c806540c8610ab03028059420ca1009005e81a841b8607bb00f1c1c4c1cd101958070806e40c52061f0311818cc0c3a0f99058a8003c10f60003074f8006c0102064108018005c000204d1031a806d414de0da9026980884032a00b905cb827ec0c76100900ac8403a0173062d007081b3403720629030f8188c0c66061d07cc82c54001e087b000183a7c0036008103208400c000204d1031a806d409a6037f03af835ec017200c3012f837e421020acf031d406560c82100306488095c052a030f054d8403c0c7500e18000813440c6a008103208000c036a061d030f8188c1f320b1505378003c1b5204d303a8818a40c66062f02a080384032a01e3011d808f40f76034d031080ecc00d2016703af82e6c049308370316406560c5e054100708073c032a04be80e7c000409ee01cf0121c42ac0c85023b8070818bc0a8200010268818d4010206410001806d40475) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26f031582d8c0d5e0ecd06588433c0c72011100568400c014e106f01ab818b401de00f1033481bd40ebe0795031e8358406fa07530637409be000204cb0266802e4064e031d014c813440c3a062307cc82c54001e0da90269818d40006006b03108187c14de00810320806d402ba0b9b0336805d410f60629031980a340c8a03950271809bc1e22) (ReplayFast.packedGroup 1 0x3be00d600170139805d4036a061d030f8188c1f320b1505378003c10f6073506d481944099604d303a880c9c063a))))
def a12 : List (Nat × Nat) := [(30,0x6402600d005802b81340920380100064010007), (92,0x3c41c20dc05b02a4140036), (112,0xc804c01a00b0057026812407002000c8058010007), (119,0x10007883a41c20dc06a83401900c105b02a414209003c81500a004d02480d8032011), (186,0x3c41c20dc06c82d8152036), (202,0x554067027812008f045021802200a), (231,0x10007883841b80d105b02a4100036), (241,0x8803401600a0048822010a0500180080018008), (272,0x5201980c805b01a00b0051024811806c008), (285,0xa403301900b603401600a204901b005c010007), (286,0x3c41b80d5068033410a04c), (289,0x1e20b605481f00e0036), (292,0x5e01f00b605a02000fa079034016006c019), (296,0x7883701aa0d005b0214098036), (306,0xf807083601900c005b026010a08003e81a00820360180080032007), (307,0xfd07c03d419008003c81a00b00500248110070008), (310,0x4001e20e106e030016c0a9040015406c030), (312,0x100078833416c0b005781c009c036), (319,0x10007882d81600af0380138098036), (329,0x10007883a416c0a904801600aa04d01b0080010007), (332,0x1e20e607203541820b604f02700f8036)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69308674056e0c5e0735032181b9c0c82062903118187c0c6601cd087581894179202bb01588056a039b062f039a8188c1f320b15030f81d240e2603b301db80cb41f4e092b013982d8c06ad018980ae81ef40fed0017839a8000c08ea06430236811dc08f2044300008134c0102064103a8818a40c46061f031981eec0f9a034d037981bd40c4a001705e48006c057602b103178056e0c8a0cef049680c7401530ad903f44005e0c4a00030236811dc000204d1031a8132c09a60081032081d440c460f99058a818740c52061f0319818b41a56000900788188c0c3e062f03ca81d7c0766074f018e81d540e49000f80018000409a206350269802040c820751031183e64162a061d03148187c0c6601cd000b829bc001e07bb03108062408e6047b032182d9c0056002f06d4818b4001202928007c005c001e062f000081d4402b6034f0054818840842029c8054c02040c8200170055802a40c3a061f031183e64162a00010268818d414de000300e68134c0ea206b500c4838f408e6047b00048190c0c5a002f05b340a760c5e06210198825c2031304d1031a8134c156e0b6100968190c170a10aa80adc18740c3e062307cc82c54000204d1031a829bc019e000300e68134c031206430855811ec09ee015b01368040404df012d0784406260c3a061f031183e64162a00010268818d414de00cf00018073409a600810320808bc0172026d055b82d840312047301fa80fcc02fe002b00198252c10f5026d80008134409a60751031183e64162a061d03148187c0c6606210198826e417ce06f1043d81c240286017583f0818b20173063502108105c16c206208054c18740c3e062307cc82c54000204d1031a8005c14de000f03178134c0102064103a8818a40c6607cd06d98407c1c3e019706668414c070a01430321838cc10f6041705b084152002f000f03178000c000204d1031a802040c82075103148188c0c3e0633031281f341b66101f00cb8333420a60385080e80c2c1c660439020b8405a001f00010268818d409a6008103208188c1f320b15030e818a40c3e0633000d8003c13e609a90537818840c4a07bb070f83494187a087b032a832aa001f001b004081904200600010268818d4019e000300e68134c0ea2062307cc82c540c3a0629030f818cc001e064303c2842ac21a2047b027b813bc0d76015b0372819140202022701308045c025a09b7012681fdc18be011f014e821ec0d420df500614003e0036008103208400c000204d1031a8033c000604d3011781b9c14720af700ad842aa000700010268818d409a6008103208188c1f320b15030e8187c001e0da90001829bc036a00b90035802a40c760017014f8052e0c82053902a08150c0c86062f01178400c1a9100178054818ec02ea0003005c801ac002e00010268818d40102064100da818740c3e062307cc82c5414de000f06d48194410f604d303a8818a40c6e0787020b8435415f603cf00a5814e40a8205430321818bc04ca022f080181ae40d5a024b031082f540c560261018d80c9405960c6900824052e0c6e061d030f8188c1f320b150007821ec082e0787086a80f3c000600b900358000409a20635004081904036a0a6f06d4809b40c42014b035781af40c560999031c805ae02a20c2c80a5c02e402d6062f018e80c9c04da0621031b818740c3e062307cc82c54001e087b020b81e1c21aa03cf038d80fec0152063b0001801ac002e00010268818d40102064100da829bc0e6a0da903288134c0ea20d39031c838dc07d6074f039281d541b9a079503f4818ac0c5a00ad000282d04061e002f0028833540295016b8136818840c3a061f031183e64162a000f043d818dc0e360787020b80fec0152063b00ba8000c0172006b000b8000409a20635004081904036a0a6f06d48134c0ea21003035c8433c1a72016700b58294c0c71026d831b818740c3e062307cc82c54001e087b020b81e1c21aa03cf057d81c6c07f600a9031d802e4000204d1031a802040c82000300da829bc1b520651026981d440c520331018d80c940c5e1003000d809b40d7206bb05ea842ac09fa04030321831a4039f0b23041d402a60c3a061f031183e64162a000f043d802a40c6e04170128402a6000600b900358000409a20635004081904036a061d030f8188c1f320b1505378003c1b5204d301378073c0152029f814980cc40c5e1003000d809b40d7610ab06a68190a039f00b90000813440c6a008103208000c036a061d030f8188c1f320b1505378003c1b5204d302088108c084201cf031c8188400360cd30003818bc02220a2c8137c05d4000600b900358005c000204d1031a802040c8201b5030e8187c0c460f99058a829bc001e0da90328821ec099604d30314818cc0a72053302a08150c095a06430322818bc04ca1003035c81ab40c42062b03dd80c6c064a0df1031c831a4028a0bc304d5835b41fd60c7306d28044c13a600ef801f80122015301750001802e400d60017030e8187c0c460f99058a8003c10f60da90000813440c6a04d3004081d440c520633007781eec0e26033103178006c04de02db00548056c028a10ab031c8190c1be2026500c5c1ab40c5500a98137802e40662062f000d802040c821003019280c6c0c3e06230319818a40f7601750001801ac002e00010268818d4036a061d07cc82c5414de000f06d48194410f604cd02658134c201200a9034b81aec0d5a10ab03158190c1be202cd031c83b4c1356023101198044c0c5a0b8b002480bc40cce018b0146c257c0f6e0b908054c02e40662062f000d80c9406360003003580204015206408137c02e40662062f000d802040c821003019280c6c0006006b000b8000409a2063500da818740c3e062307cc82c5414de04d300ae81ae4201200a98542802a40c5900ef8001802e400d600170000813440c6a00810320806d409a6062307cc82c540c3a061f03108057401de062f0078c400c0d7210ce8077c000409a20635031080574010206410001803bc0171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64100008134c0dce0479031781d4409a204cb0221811dc08da061d030f8188c1f320b15031a8057408e609b5043d836a40ca2001704f98062402b60385031282f2405620645015d80e1c06fe02f500a482ab41d56063902608334c000e0421008a83804052706930646405260c4a00010268818d409a6062307cc82c540c3a061f07d380cc40292) (ReplayFast.packedGroup 1 0x19e070e062505e480aec057202b103228045411a6074d03a481c4c092a04b307d3824e400ce10ce808ac000c001e063b023a8190c0102))))
def a13 : List (Nat × Nat) := [(1,0x1e20e106e02d8152036), (7,0x100078838416c0a902c015409a036), (11,0x10007883841aa0b6054822410a06c02c014006c011), (51,0x55408003f01f00f107483841ba0d806a83101820b905b02c01520a404e026012408a04402140fa07903601a00b8058028013409204001b00d402200a), (84,0x1c20da06082f81700b004f0248114040), (92,0x7883841a20c805b01f40d005802a813406c008), (119,0x11804c025c0b00380100064010007), (120,0x15501e20e905b02a413009004501e40d00580280124082036010006402200a), (165,0x2020f8078838416c06802c015409a036), (173,0x2000fc07c03981c20da06c03541900b805b02c015209c044021810a06802e016009a04502000d806a011), (181,0x19009002c013c0920440100044010007), (186,0x6082d81520a604400d8068028), (196,0x33019006c03401700b004d0248110022008), (197,0xb6057010406c031), (230,0x4001cc0e106d03201700b605802a413808d044021810a079026810006c011), (231,0xf806402000fa07903401600aa0490230110070008), (310,0xf107083401820b605482200b004d01b00a0032010), (311,0x52419807102e0134088011), (326,0x4001e40f107303901c20c20578288122070), (329,0x9a02d012a07d03c80d4062019), (334,0x2000e106802e016c0b0044010006c010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49073e8286c005e0033031e836a40c5a0a29001f814540f120f1c805fc18bc065a0625031d802b4014e07e9031681d4c0eaa073301be81d3c0e360f248058c000c00ae04b5004081904000204d1031a8003c0c6e0473031d806a408f606430237811f409a60751031183e64162a061d030f8006c057202b10317819140662032d019a80c7415da092d05ce818840c4a0ad9031c818ac0d5e015101db80e1c219d005780018003c0c6e047b0321802040c820473031d808bc000204d1031a806a408de047f023e81d440c460f99058a818740c3e00b1034f8015c0a86001b0158818bc0c8a006f0496818b4136603b501a680d24070a038703a4818941dfa08b300178061402fe00d5006b839e200af00b100018003c0c6e047b0321802040c820473031d808bc000204d1031a806a409a60751002b818bc0a82006f0316802d40c4a0db3066f402d60d46069f06294015e016206a5034f81a640006000f031b811ec0c8600810320811cc0c76022f0000813440c6a01a902668134c0c460f99058a818740c3e1003041d8095c00ae06250537804c41ece0b97022d81cd4005e00330316801861452037f03af82ca200af00030007818dc08f606430239818ec010206410000813440c6a04d30801820ec052a0261012f802c40dc606a3034f81a640352041703c381d440c460f99058a818740c52061f0319836cc1c3e0c3d072a83f14195609f3002b801841b52013d0669819141aa206388058c000c001e0637023d8190c08e6063b0000813440c6a04d300408190401620db3080d8400c00360af68058c000c001e0637023d8190c010206410239818ec045e00010268818d40352046f023f811f4082e078702668134c0ea2062307cc82c540c3a0629030f818cc0c4a0a6f00588150c003602bb015c80ac40c5e04fd03228135415da092d0468818e41366079501da80e1c0c5a06a70710800bc098204690408814ac0a42027b014180a140512004704e883b2410f6015106fa402c6010206410000813440c6a00030007818dc08e6063b00d4811ec0c86047f026981d441792062d000b82b340c5d006f81bf81e82002f064303208400c15ed000f80018000409a206350269802040c820751031183e64162a061d03148187c0c66000f029c814cc0a8204eb02a1812d4095e06430322818bc0dce01d10801806e415ee063b0239802c401ca0017031c8410402ba07f70068821ec016a01b5074f801bc1fed00b5830e8188c1f320b150068836a40ca2061f043d811b408ee0643031781b34200606e70322818a40c660625067f81f341b660e1f0173836e4068a0125018880a1c050200bf051f823e4016a0e168072c190c0c5e06cd03208400c04c6012b0145802fc04fa0125014b81184049a01b50312402c60006000f025a818a40c46061f0319819c40cda10ac800bc000409a2063500a28000c001e05430269814e40c860081032081b9c0a82062f080182bdc0c760473025a806e403a204af031183e64162a061d03148187c0c66011f0068836a410f600170037818941d3e02648037c18740c3e062307cc82c54000204d1031a8034410f60da900078150c09a605390321802040c8206e702a0818bc00061003057b818ec096a01b90314818cc0f9a0db3070f841541b72023104f9830da002f061d030f8188c1f320b150000813440c6a00d1043d836a4028a000f02a18134c0a7206430040819040dce054103178000c20060af7031d812d4037206cd0314818cc036a00fd031281f341b660e1f082a836e4187601248007c000c000204d1031a802040c82062307cc82c540c3a0629030f818cc001e01b500d6806dc035201a10312818ec0c7a07cd06d98387c032e0473023a82f041b2a101d0321818e4070a06e70367818bc003601b9009280a040516001704f9819b4016200d106d4821ec000e0db9000e4019e0c6206270314818cc0ce6072107a64005e0c460f99058a818740c52061f03198188412ae10550210819c41d9e087a8007c000c000204d3004081904001e063b023a8190c0dce006708018006c0d9a001706d98387c0462093100924005e0006000f031d811d40c86006703668006c0102064108018187c0c46063303148005c0c4207bb0373811b408ee047902398000409a2063502668132c09a60f99058a818740c4a0a6f05e4818b40e66011500a4801bc0636072500ad80d14025a00bd00638097c022e1009002480934028a00e5031c804140cd20193043c818f4039b03010487404b60c3a061f031183e64162a04d1031a8189414de008103208400c0c66062903dd8134c0ea206ad031581ce411f6063900a2826ac0226012d022d8241405ee00d10069823dc10f5015b831681d6c0c4a064108018188c1f320b15030e818a40c3e063300ad824dc0d7606ad01b880a340c55015b8366802f4123e00c70119828d408b50149830f8188c0c660629031081eec000204d1031a8134c0ea20f99058a81874208207d5061a818e40ce2087b00a2826ac01a207c2808ac019c0036000102698000c001e063b023a8190c0dce04790040819041792062d03998005c0c420421030f8188c0c66062903dd811b408ee04730198809b406fe075f05f3835ec0bca09370721825aa00cf00170310810840c3e06230319818a40f76000103a8818bc053a034f01c2809b40c49001780018003c0c760475032181b9c08da0477023c811cc000204d1031a8132c09a60081032081d440c460f99058a818740c3e09f300ae826d41b52087b032881cd4002e018900698019c0c5a0461017883c7c0c4a08d30004803c40c5e037f00e6403c60c4a04d1031a8134c01020641031183e64162a061d030f803c200cf00030007818ec08ea06430373811e4000204d3004081904046206cf00338400c003609328033c000409a2063502698000c001e063b0239811e408ea06430373818740c460f99058a8187c13e60189006980574136a087b000b81cd41b5206510236811dc088604cb0040819040ea2062f00ad80e1400cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64300d4808bc00ae04b10252802c4017e100303668005c1076069903528095c04aa00e5048f804c401fb032f0312403960c460f99058a818740c3e0331019680cd40c420625050d827cc1b52001f87248007a017f06430320818ec045e01a9031183e64162a061d030f818bc0662032d019a80c740c420625056c81c9413e600bf041d8095c08b6) (ReplayFast.packedGroup 0 0xe09a604d10266818d40006000f031b81e1c08fa04730237811ec0c76))))
def a14 : List (Nat × Nat) := [(1,0xf807883a41c20b605802a40f2036), (11,0x3f01f00dd05b02000d806802a8124082036), (15,0x118088026012005801c00c00400190088030010007), (48,0x3f01f00e406a030416a0a905202500e8034), (51,0xb4e0bb05b016806c01e), (55,0x4001820b505802a4140040), (90,0x3e016808003c81d00da06802c015406a019), (120,0x7883a416c0a904c02400b005002080d8040011), (126,0x1c20b605080d8042018), (230,0x35c19e0a6048822010e017)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x639038b804140fde018b05a4402c60102064108558190c04620001031f806b40036100303a88188c1f320b15030e8187c0162062104f981ae4150609fb0269803141f7100b18321800040c7e00810320806b40c46062903198187c0f9a001b020c81c5c020a0b49034c83fc41bc60b370505818ea00af06c90000818fc0102064100d68188c0c520633030f8000c0f9a0075000d8400c0ea20f99010281aec02ca0a49053f82d24123e07dd0112807e404be00c5008b818ec0c860239054f807b4049a0057031b8402c141606f1063880c7c0832071706ed82034079a010b081c8063417aa0f2d0709818f40e0e0639084681e9c0c890057832181e1402ca06bb031183e64162a061d030f81b94043e029b0322814bc119207e703ae8147c1cde062104f983a1200070001031f801d40036008103208400c0c460f99058a818740c3e062504d0806c40006063b0084829bc00ae063700ac802c402b6062d00ae842ac040a06bb08048292202bb063f064d8190a02b7061d030f8188c1f320b150084802c402b6087b0000818fc0c6e01590319818a40f7600810320818940362001b080183c7c01a6015d08558190c1c520aeb00e182f3202bb0001031f818dc02b2061d030f8188c1f320b150312829bc0102064100d88006c20060205035d83664208e0a390568807140c8a064303c2828c202b70001031f818dc02b2061d030f8188c1f320b150312829bc0102064100d88006c200600d1084882fa40c5a064303c2842ac040a0d990823828e40912015185188191201630001031f804240c6e0159030f8188c0c66062903dd802040c82062500d88006c2006075107cc82c540c3a04d1020e804b40f0a10ab030881aec0b6205ef0372804c40de2087b04838372c071a048903998143c0eca082b0464818ac0c8a0fad0107808940162021e8098c1cd41bd9012d831f818dc02b2062307cc82c540c3a061f03218326c17d2011d850f818b200af063b0084800040102075103c381064020a012d008e813440c1a00570743404760002063f00ac818740c3e062307cc82c540c4a0a6f0040819040362001b08018411c1ffa100903228267403d60643008e842ac0a5e0a39035d8184c1c8e0a448096c18ec02120105038b810640c3a061f031183e64162a06250537818cc0c5207bb0000818fc0102064100d88006c20060131009680f2c07a606f107f8805141ffa100900f5807b4144607db04fd802f40cfa0149836581b141cc501458000818fc0ea20f9900b3805341c2606388096c1c5c0832078700848187c0c460633031481eec0002063f0040819040c4a01b1000d8400c0ea20ddb009682cd202630717020c804240c3e06230319818a40f760001031f802040c82062500d88006c2006075101dc820341bb6012d8785812140c8606b900b3804ae0d9a07dc8084c187c0c460633031481eec0036008103208400c0002063f03a8818d41f7e04d1020e818dc1f76071707e980ee40de20ddb07f883f7a0007061f0311818cc0c520001031f801d4134207bb000d8000c025607170084818d41f7e04d10406810cc13d501098095810640c3e06230319818a40f760625000d802040c8210030000818fc0ea20f99058a8187414de010900968056402ce014d05ea83c2c0c7202c7012882cda025b071700d8804b4026205af0802404c603620ffd00f5805dc02f60a388096c182c1ffa0d8a8095c006c010206410801800040c7e063707df8031e02b209788001c187c0c4606330314800040c7e007504d081eec010206410312806c4003610030001818d409a2041d04a3800cc0c6e01bf006f8242c1b32016100a3842ac0c72037506f08062a006700810000818fc0c82062500d88187c0c460633031481eec0c6a04d1020e8251c0256003303c381c5c025a03bb00fa8031c0de2061f0311818cc0c5207bb000d802040c8210030000818fc0ea20ff104fd82a14017a0643031681a9c215607330103808640e9e082b00f5830cc1f5a0a9f0297827f2025b0635020e813440c3e06230319818a40f760001031f802040c82062500d88400c0ea20f99058a8187406e6092105ea811ac07ba03e701dd81bc410f60709075482624214209e88095c18d4083a04d1030f8188c0c66062903dd800040c7e00810320818940362001b080181d441f320b15030e8095c04be00e5038b80dcc12420bd5023580f7407ce03bb0378821ec1fe20709075482a141312062d008ac1ccc13d100e5814a809a400360001031f802040c82063706a0838bc215500338000818fc010206410312806c400361003031183e64162a061d06fc8092c0c8610ab0019818dc037e0d9907178037402fa01f504df836a200670625000d802040c820bff03168400c0002063f06fc8190c0eca10ab03c281ccc0362024b011b818d4083a04d1030f8188c0c66062903dd81d440e2e0be5001980dcc12420f0b023580f740a4a03e7061980eec1e9d0033838b8190c0c7e06410312806c4200600c703ed800cc1e1a015300b6823240c7207ef047c400ce03ea064303208400c0066063e8001c00040c7e00810320818940362007504d08006c200601090001807d404ae0d8b05ff820ec0496063703168190c046e0787085581d9402ca0033874a83b5c0c8900038000818fc00ea09a10084818740c3e062307cc82c540c4a0a6f0319818a40f7600810320806c40036100304c58286c0fb2003306d4821ec0cce0669039a81c4c11a600d70001820ec01ca064301dd83b7c215501098000818fc010206410102804142156063705ee8190a020b04d303c381064016100e5830e8187c0c460f99058a829bc0002063f0040819040362001b0801820ec049601050321805e403f610ab005fc0594105100b18000802040c820751041c8081400af10ab0007c24041ab90003839a81c4c0c3e06230319818a40f7608d3006b800040c7e0081032081d4404d2026106c5818dc14ce010500848134c0416020500b3827a41ce60add05ea400060102064103a88000c0001) (ReplayFast.packedGroup 2 0x1ad0314818cc0f9a001b080181b3413f60d4b048f807e4022e063b0119838a4201602eb031b82824104607ab05fe81bc40eb6079100a2836b41ee605d506474015e0002063f004081904035a0003003a8006c00ae10ab0058818dc02b2015c8058c42ac0c860001031f802040c8201ad0311818a40c66061f03e68006c0162016900b3805340c42))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf99058a818740c3e0b6d083b830041711017d80d6807e404be011700f582ec404950177830f818740c460f99058a8387c1352008103208082c0d66062d01c0800040c7e) (ReplayFast.packedGroup 0 0xc2c28e404aa00d5006b82edc1ed1017f83b280e040c46))))
def a15 : List (Nat × Nat) := [(0,0xf107082d8152036), (1,0x78830016c0a90508260082036), (7,0x4041f80f807883b01d00e00680300160070), (25,0xf106a03341800b60548260122055024010406c020), (43,0xf106002d81520a1024810406c035), (88,0x7883341800b605482640e004902080d806a020), (95,0x16007002000e206102e0124082019), (99,0x3801980c003c81840aa04d0248104070020), (114,0x179078833016c0a902a810406c020), (130,0xf1066830016c0a904881a4092036), (132,0x1e20d506002d8152091024010406c020), (138,0x1d00c205a82a414c0a20490244114028), (142,0x15501aa0c905b024411408801b00d0014004), (149,0x70030010007d03081700b005002080e0060020), (150,0x1f80e006a83301920b6048822010007902c012406c020), (152,0xf807403541920c005802a41300910440214070028), (162,0xf106682d81520880438144092036), (164,0x1b807c02e81680a804c02080f403c00a), (168,0x1fa0ec06e035416c0b503f01f00ea036), (173,0x7883541980c005b02d4152098048810406c020), (174,0x3f01c00b604001e40b005002680d806a020), (187,0x3c41800b605482640fa04902080d8068020), (190,0x2820f8070032010007903401840aa05002480e0040008), (191,0xfd06402d816a0a904c81e40ea06802c01540a004901b0090018008), (194,0x2bf15502f20f806402d413208a04402000f207403401840b005502801240820380148030014008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61d031183e64162a064f06d481cd4000210210312818fc0102064100d68400c0ea20d9d005780dfc074603af031681d3c10720a9d034580d8404ae025b0836818aa015f073503778188c1f320b15030f80d5c1406036705b1401d60002063f03148188c0c3e063300ac8059c0c6e0057831081eec12c10003800d802040c8210030000818fc0ea20f9903148188c0c3e0633003a8000c076203ad01d38015c015e07bb00bc842ac0c86019103c38106409fa0d9d00728059c029a014505ea818e4166e0aed06f880b3c207e06450315823e40d1606ad045a83b2a01cb061d031183e64162a00810320800040c7e1003003a8015c000600af0194803940c4a061f0537805e42156064301d88006c075a03a700c883a1c09a601a103c381d44083204fd038b806b40c52063307fe807ac14ba01c9031d80fec166a025101e681dec10f60101051c826140226023104c5806ac0c5901a180d6805641ffa0e2880c8c190c0d9a063f00d68188c1f320b15030e8187c0c6e0159071482fa40dce01c305ee805740522087b013c818ec159e062c80bcc18740c3e062307cc82c5400ae0003005780ca40c4a0a6f007280c6406460001031f802040c8201ad01d6801d40036100301028179c0b4e016507fe80684099604cd00bc818dc1c520d8b014c818ea02f3008103208400c0002063f003a8000c075a0057005780c8c0632032902f38169c034204f3027b806b402ca001b030e8188c1f320b1501028187c0c4a0a6f007283ff403d606030511807b40e2e0601059a817f402020a390089809840c0e098b03ec809340b8e0179033b819ec0322063b06448019c0c7a100b0489406860c3e06230319818a40f760001031f802040c8201ad03a883bfc0fe607fd055c8439417b2062d084983a3c112d00af8000818fc01020641002b806b4000603b1003a8400c0ea2062307cc82c540c3a061f0310827cc02ce00af0102817fc0bce10210312803c420ca021c8057c015c0002063f03108059c0d72061d031183e64162a061f04f9802040c8201ad000180e9c075a03b1003a8006c200606290319842ac0c860f57031b8062c015e04d30078839740f9a1021031d80d2c141606f1063880954153a024b04a4818b2015f000301d8800040c7e007500408190400ae01ad030e8188c1f320b15030f8188413e606b908558190c1eae063700c581e1c0d9a0167000d8400c0ea20fb902808294403e60051012a8031402220639052e807ac03da0a23006181e9c11e6063b00e3807740c8a08cf0271818ac015e0b1300d08082c0496024d0081808ac0bd60b4280d0c18fc02ce06b9030e8188c1f320b15030f827cc035a03ad003a8400c204210ed03128262c0fb2073307f48064e10a2062c80c5c1e1c0ea204d103ce4015e000603a701d68006c0002063f0040819040c520623030f818cc0c6a07ed0268803940c42005707ce81ae4167a01b100d9818940ff61021031b8179c14e210ab01408190c153606cd03738070c0c5a027903998252201cb04d1030f8188c0c52063303f68000c075a03b103a881074019a00e502f38241c207a09ce8072c107409a2061f0311818a40c6607ed03a88237c0f7e074703a68273c06b202db003d82b72019b04d102cc8169c149a09ce802bc18d400ae04d1030f8188c0c52063303f68000c075a0001031f801d400360081032081d441f320b15031083e740d7200e5031b829c41eae016100f98190c11e210ab031d8179c0ffa0eff03f983f1c019900e5831081ae40006001b030f8188c0c520633031a81fb41f3a04d101d680ec40002063f003a802040c82075107cc82c540f0e041507d5813ec00a205e701b981ff41dfe07f30066c3b7416c5005782688187c0c460629031981fb4000603b10000818fc00ea001b0040819040ea21021019481acc0bce0621085583e740c860f5703cf818da00070001031f801d4010206410801818a40c46061f03198000c0f9a0057031a81344030a00cd020f8062c0c7601930310835c401ca10ab08528259406ea0307035981ab4032f07f30315403960002063f003a8000c00ae018500668062c0c76001b004081904200606bb010c829fc172e00e480c9c18ec0c6a041f02688006c010206410801800040c7e0751035c8058402aa0fd100b6810140c6e063903ed82404182608f880c5c18d4083e04d10311818a40c66061f03e6800040c7e010904918188402c2063680c2c18d409a206230314818cc0c3e07cd000d800040c7e008103208067c167a01a7031e80424214e0ef28066c015c00060001031f801d40036008103208400c0c460f99058a818740c3e018503648062c0c8610ab035d829240fba00cd0103829fc0c76010907e9818841e0606368066c033400360001031f802040326063b008483f240c410193831a800040c7e008103208188c1f320b15030e818a40c3e063300df83f2c0c6d018b800d802040c8210030000818fc0316063b0510807040d3206bb0855831020317063502688188c0c520633030f81f340036008103208400c0002063f00848117c0c4207fb035c82bac0c6d0185802b8000c0002063f003a8006c010206410801818b41c3e073301c081acc030a10c508558190c13f60fb505da818dc1fa6063a80c2c000c1c3e06b3002b818d409a206230314818cc0c3e07cd0000818fc00ea001b004081904200600e506a583ed40c760f53031b4039600060751002b818d409a206230314818cc0c3e07cd03168280407020001031f801d40102064107cc82c540c3a0643082481d9401ca0b6d083b80c0c0de2087b04a781c440c720a4b0851403961c3e075102688188c0c520633030f81f340c5a0a01003d81acc0036008103208400c0002063f07cc82c540c3a091f084081a6c04b200e5004182854131a06f1031081c2417a900578311818a40c66061f000181f340002063f003a8006c01020641080183e64162a061d00d68015c0c5a0e1f0105826a402ee06430824842ac02ca05ef00be83d240d3606a100bf806142101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe583c38000c00ea0001031f802040c8201ad080181d440c460f99058a818740c52061f031981eec1ce20717020c825841dce09f3035c816640b4a05a708108189401ca06f1043d826b416f6066b0315818e4212e0ff9026983fca01cb10ab032181d440c460f99058a8187c0dde07350072813fc09fa04cb01d780ea406ae074f01ae82d8a01cb) (ReplayFast.packedGroup 1 0x8384f981904035a10030105817740d02008301268040c067e018d02ed818f40fae05cb017e82a240c49))))
def a16 : List (Nat × Nat) := [(1,0x1e20b60548284082036), (43,0x3c419a0c205b02a41440a0049022806c010), (58,0x3c416c0a90500144092036), (65,0xaa81780a404a01f00c105b02a412008e045022010e080030817c0a004902080d80600290088030014005), (87,0x1de0b805b02c015208f044021406c028), (102,0x10007883241840c105c02a41440920488228082011), (114,0x1e20cd06082d8152091024810406c020), (194,0x1e20c005b02a4132059024010406c020), (197,0x2000f10668324152070), (200,0x7e03801980bc05c02d8100079024810406c020), (201,0x46016c0b404c01600700360100064022005), (203,0x7403081700b6054828812408a04400d805c028), (208,0x15501c00c804c01f40f206803081340920380100064014008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ed03a883e64162a061d0061807cc00a200c500f68288c0fb60f49033e81b2c0d8a0b090587802140c4a004700e8818dc11e2063b028780bdc06f20525046482bfc1b3e0fad03268175c1c5901d18399800040c7e0643054f801cc09a2061f0311818a40c6607ed0040819040ea20373031d8074c07720ae70306817cc1ca603e68042c0314010a0fc505008081c00f7007b07274030e1f32001907b08030a03530001031f801cc0d720083000d802040c821003036482a141d0600c5031b80064082a00c3833883e841669008380018006c010206410801800040c7e0751031183e64162a061d03148187c0c660083031a81fb409a201a9006184084157206250316806c4036e0f9d035c80744041e0da9043d81cd406a203af0115805b40472064303c2842ec2256002f0028818ec107e0fc70154408e600060083031a8030c036e0001031f806a4010206410810818940362001b030f8188c0c52063303f683e740d7201d103a8813440c3a0f99058a8400c1572020f043d81cd406a203af0115805b40c5a06e3030483d5c1882063700e481e1c082a023781dd8435204570001031f802040c8210ab00c58190c1eae06368107c00040c7e00810320818940362062d0335821440052068300288027c00320f2100b68090a03a300030041818d4018601b702688187c0c460629031981fb40ea2041d02d3807440de20ff3071f407460b4e041d026881d440e6a071301a980d441946059101d78071615ba07be80dbc187c0c460629031981fb40c42082708438067e0e260b368061c020c0c6a04d1030f8188c0c52063303f68000c0ea205e7006181884104e08d9020e81d140e2603af085781eba0187061d030f8188c1f320b1500cf8189413120001031f802040c8201b102f3842ac0c8606cd0359806a40106063502688006c2006075102cc83d5c0c6e0787081b81054018609010322823e41826063900aa82644036b01f307464067e0bce10ab032181acc03520083031a813440c3e06230314818cc0fda0003000d800040c7e0081032081d441eaa038500d583e740b32019f0185823540366045f031e83d5c0c76063700e0808bc0f0e041504808191420460be280cfc000c0106061f0311818a40c66063503f68179c01020641000d83d540356059907ce80e14215606430359806a409a210030000818fc0ea205c100da81bc418ae01b7031e81d1c0e66019f031683d5c19e20231031b80974082a024f0480806e618e6064480dac1704036a000300418187c0c4606290319818d40fda05e700408190400360f5500d5816641f3a10ab032181b340d6601a90801800040c7e0a95017281bf405c2063b059e818b4193e01c107ab819fc198a0963031b8107c0d52096e80dbc0e140c52061f0041818d409a20623031981d4412ea000303f68179c01020641000d83d540356059907ce842ac0c8606cd0359806a420060001031f8285c173e0ce100d983f441eae00c3031b823e40a6a018a80dac000c0106061f0311818a40c66063503f68179c01020641000d83d540356059907ce80e1421560643036681acc035204d10801800040c7e075103a681d1412ea01b500db81be40de20daf050b840dc082a00c30480823e2036f063f018580c4c0366070d07ab82da4166d01b5838c81ca41a8a06f080d5c18d41cca062080d4c187c0c46062903198020c0c6a07ed0001802040c8210030000818fc00da0073031281884104e1021038a8179c12b1008380018006c010206410801800040c7e062307cc82c540c3a0629030f818cc035a007500728020c00da0073031281f3420420e5508268082c0bce05dd031b818e421560ed304d58190c0bd202310130820ec0c5a063b0078c1d7c172500e5831183e64162a061d030f841ca0107001b0001801d401060637030f8188c0c660629007281eec035200f10822818e40002063f004081904035a100307cc82c540c3a01ab03c2842ac0ec6053b02ff83b4c13560607070c406ae0c6e063f00d68188c1f320b15030e8187c0c860bdd04ce818ec03f6012d04d5406a60002063f004081904035a075102698082c040a0ab908558063602ba062c8078c187c0c4606330314803940f760083031b8000c00ea0001031f802040c8201ad000d8400c0ea20f99058a8187413e6059902d28169c204210ab03128190c02ba01a103168134c157100e58041818dc000600750000818fc0102064100d68006c2006062307cc82c540c3a061f0310827cc0d720a71062583d5c03e60255031d8190c03d60785085581d8c0a760bf501028391201070003003a800040c7e00810320806b420060751031183e64162a061d03148187c0c6600e50310827cc0d72008303f681f340c4a00f107f38419403e600510062804440416020500248446c2156064307ab829740c760fe903268214410f2062d038181ccc06fe03548041c03940c4206b9030e8188c1f320b15030f827cc0f0e0003003a800040c7e00810320806b40036100300418193c1b5201a900d584084041605dd078b806341ca101ab8072818840d72061d031183e64162a061f04f98000c00ea0001031f802040c8201ad080181d4401e20fe702ff83ee2035300e5004181cd40c9e061d031183e64162a061f0310827cc0f0e0003003a800040c7e00810320806b40036100303a8807cc00a2011100f5806342042062500788446c1572062d07bf800c4034f07cb031d406360c3a062307cc82c540c9e0da9038d8187c13e6020b02ee8177c0bc201010669805e6079e10288041c18840d72061d031183e64162a061f04f98000c00ea0001031f802040c8201ad000d8400c0c5206330378821ec18e201f3004280954022201ed00bc8082c0bba05e3004182d4c049a0103038381c2c0c7605eb00c68274c0c790179831081ae41f320003003a818a40c660623030f81bc418e20051030e82c5410f60001031f802040c8201ad080181d442042062500788214402270ab903164020e0c42066b035c818740c460f99058a8187c0105) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41500614061601060001031f802040c8201ad00d8806140c490085832181e140002063f00b6801cc0d720083000d802040c821003075082a7c0352062d03b280214081e0415027c818e40c6e0bf508548143c0c7500858321800040c7e016d03c2802040c82100300418006c0d720073075082a7c0352062d03b281ccc09a2061f0311818a40c66) (ReplayFast.packedGroup 1 0x1a987cc82c540c3a061f04f982634144a062507e283f241fa100858000818fc02da007300c281ae40106001b00408190420060ea100428070c039209fb031b803140f0e))))
def a17 : List (Nat × Nat) := [(61,0x14009403001520a704001a008203801800a4040008), (65,0x1e20c105b02a4082036), (66,0x1e20c905b02a412007102080d8022008), (97,0x2200ec06e03401920b604801840a00360180080022008), (114,0x1c00c105b012406c009), (120,0x3d01aa0c105a82a4132034), (137,0xe806082d81600a904400d8068028), (188,0x1d80dc06682d8118085027013008a036), (194,0x3c416c0a902c810406c020), (198,0x3f01c00b605a02000f2058028013406c020), (207,0xb6048823410c036), (211,0xcd05b0290128088042815006c004), (212,0x1f00f105b02a412408003c81840820360180080022009), (213,0x1e20b6050026411007002400d8030010), (218,0x11107001fc0c2058028013c082020), (219,0x78832416c0a905000d8050010), (220,0x1fc0d605b01e40ee036), (226,0x2000f1074034016c0a7051023c0e0026), (263,0xf105b02d015209804800e006c0300100044010005), (283,0xec06e034019a0c905b0214098036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x751031183e64162a061d03148187c0c6600210268817bc00b607ed055c808740c5a01f3012a8020e03d60073812580196153e0c8a802dc42ac0c3a062307cc82c54010206410000818fc0c4a07850001818bc0ec6053b0072800840bde04d100d881d440c52061f031981eec0b620e1b055c806dc1b3a062d019180c640066022900fa8087c008e08030372817240052063b088f818da00670003031781d441572062d029d81d8c0f0a0001031f802040c82062500d88188c0c3e01eb00f682a7c19160e9901258191404ae01db0023818e4005200fe8010c06c41ffa01eb054f8148c1542001b81258006604ae026107fd4000e0002063f0040819040c460f99058a818742006001b00018020c0066063500d6801d400b606b90039806a400ca0625005883fdc20121065080383ff40c8607db005e807b4144610ab035181a840d9606c5033e82c34043e0019001080a840b46008b005b402c600ca0001031f8016c00e606b90001800cc0c6a0075004081904035a0083000d8400c040a10ab032182bac13f606370062804141fcd00658000818fc00b600730001800cc0c6a0075004081904035a0083000d8019404160205070f842ac0162015d031b4019600b601a90000818fc00e606b90001800cc0c6a0075004081904035a0083000d8400c00ca063b00be8288414fe00bd07e28190c0c5a069b0350842ac02fe059f0541401960002063f002d801cc0d7200810320800cc0c6a01ad00418006c20060065048f81b340d92106903214019600b601a90000818fc00e606b90001800cc0c6a0075004081904035a0083000d8400c022e06430855801940b6a017b07504019600b600030019818d400ea0083000d8000401020641031183e64162a061d030f8019410f6066b005d8042c0c6d01178000818fc00b600730019818d4010600810320808c402ed010b802d806a40002063f003981ae400060033031a801d40106001b0040819040c861049054280314207200ed820c800620177063f003981ae40c6a01ad080182bac14560bd30824401960c46062903198187c0f9a063f003981ae40c6a01ad080183e64162a061d03278282c1b520637033682bac1766104a802dc000c00660635003a800040c7e00810320806b40106001b03a8818a40c46061f0319818840f7609610822818dc0c72006503c2842ac0d7606e50102802ec0216005b011380984043e108106ce80844041a0aa10315819141b260e5b029782b84166e0713016e836dc00da063b063a81e9411ce05f9083a401b6046a107701c0818b200b700bb004081904006606350032842ac040a000303108187c0c460633031481eec12c206370372841140c7200750000818fc035a100307cc82c540c3a09ab04d48387c187a06c9002d818ec1bee01bf0067808d41b521019032c8238200b70065085581aec010206410801800040c7e0751000d8000c00660635003a818840c3e06230319818a40f760961031b841140c7200bb008b8020c0c3a0f99058a806b4040a09ab04d48387c0d9208dd061e8042c00b60af50036818c40c4e0c75008f81bc410f60b17065481a0c002600d1032983cdc01da0bef0462818f4153e0aa1017e8115418f608f902978383c11d209b0808fc193c1b720bd0808bc19040c6a0205037281aec0c3e06230319818a40c4207bb00d683e64162a061d01128097c022e021f0840826ac0422020d04d4818ac0c8a0e1f0570808d410f21079059b4042e0c6a0205031b81b940d76061f0311818cc0c5207bb031f806b420060f99058a8187415d60979031d84124150a022500fc8045c043e01ed0099832a40216011986dc821ea00db0205035d806b400da0a6f02e783f14022e09aa805dc02040c820033031a8019421560205035d8000c0c42061f0311818cc0c5207bb04b0801d40002063f00d68020c20060f99058a818740c4a0edf0036829bc02b610090524818b200cb000303108187c0c460633031481eec12c206370019818d400ea0001031f802040c8201ad00418006c0c860065034b82cac0c7600bb0312801b402ba015b0316402ee0c420623030f818cc0c5207bb0001801940d5a062b04dd800cc0c6a09610040819040c860637003a81a5c1656063b0359800040c7e01c3070f8364c15360e1d014582cdc01370db90482401960002063f0001818840c3e06230319818a40f760961031b8190c038606cd0822818e400660635003a802040c8201ad00418006c2006075107cc82c540c3a0aeb00368019400b6062500c28387c187a0231054d80a44052a0287014280a3c051601f108408278c11ba0a4f00ed8077c03ae02030100836a410f6063d032881cd40e2602dd03228145c09a6035306c1818740c3e0639031183e64162a0bf306d4819440c7a087b03128190c0c6e06310313818a40c66009b031d8033c0306080503748046416e9009b854681b9c0f7602e706dc8269408aa011f0226823a40d3a042f06b38258c01360369058181afc017600b680c2c18940c7e01c30320818d4035a062307cc82c540c3a0629030f818cc041609a90769826ac0462022f00fd818b40c7601f101c08075c1f09010984618003c11ad003380418000c00360001004081d440c460f99058a818740c52061f031981fb409a200330310829ec104e08ef00db810740e9a0713031c81acc137607af0378821ec0c56070b0042842ac001e08d88042c00040c7e063700a3813440c3e06230314818cc0fda00810320817bc040e06e50108822e4043e0f3d031d400ce09a2061f0311818a40c6607ed00418006c010206410801800040c7e06b9003980614010a041d00e8816c40b3e0109031d83f441f8a062504a3800cc0b5201d38730818da03a30001031f801cc030a06b90041802040c82100303a8842ac0c8609fb00fc83d640c6e0787000783a1a010b01a90000818fc00e60185035c813440106001b004081904200607510042842ac0c8609fb07ab803140c6e0fb9081b406a60002063f003981ae40036008103208188c0351) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78b0287814340c7601bf0818818da011706290040819040c4a00ab00568188c0c3e06330053818b40e6609cf084a8000c0c5e0763029d81d44076e072f03c2800040c7e01b100f582a7c0a46052703c58143c0a1a063b03d4818dc205e102d032281f4c1d320c33052a4016e000200030317803940a760763085581e140c7e00810320818940362) (ReplayFast.packedGroup 1 0x5bc18ec0c7200cf006b818dc13ae0ee48058c1ccc0006062f029d81d8c0f0a0001031f802040c820a9f02918149c1542))))
def a18 : List (Nat × Nat) := [(1,0xf105b02a4082036), (12,0x5540bc832013006802c01400920380100064014008), (13,0x2aa03e019009804001e40e806802c01400920380100064014008), (16,0x55408003f41f00ec070032017809804001f00f206803081400920380100064014008), (25,0xb003f41e20ef07402d815209e04e026011008003e01a00a003801b00a0040008), (45,0x1fa0f105b02a413008003e01a00a004901c00d8060020), (50,0x10007e83b017807903a81840ba035), (54,0xfd05b02a413208503c81d40aa036), (57,0x2f010007e83e01d80bc04001e40d006102e8160070035), (65,0x1780b004001fa0f8076038017808003c81a00c205802800e006a020), (66,0x3c41a00cc064831816c0a904001c409e03601800bc052005), (69,0x16007e83c416c0a904c02000f805002480e406c020), (77,0xa603541980a904c824411008502e014009a031), (88,0x5841fa0f105c02d816a0a904001f00ba04901b00a0040019), (91,0x7e83e81dc0ec07583501a00b604f027012408a027012408a036), (118,0x2200f106883340a00300100044018008), (132,0xfc07c03c41d00e006803001600a004882200e0010), (140,0xaa80d5054826412208a0440114014004), (143,0x2900d506402a413209104402140d00580280124084028011006002000a), (194,0x7c03801900b6054828011008003e814009e04d01c00d8052018), (233,0x7003301800b603881840aa04402080e006c019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf99058a818740c52061f0319804140e3e032303b082584181a09e5069a805141dce0879059b818ac206606af06d080fb4029a099d00f9837ea029b063f003b80ff40c7603cf05f0404160e2e040d03c3800040006062f0072800cc00360643031f802040c82062500d881d440c460f99058a818740c52061f0319804140de2087b070980344028a011700f5807b41446080f00e48071c1dc6063b01fd8389c1912085301f580534063209e480a6c000c0c5e0001031f818a40c46061f031981c940ce6006707d8836ec0c8a063d029a80e44127d01178320818940362062307cc82c540c3a026907fe83244015a062d039981d7c022e074e80a2c16c410350117831681ccc03f60625031183e64162a061d07fe80404108e00ab006d818ec141e03fd0089c24dc0217077f06d540346133a00d102d683292020b040d03c3800040006062f00728190c0c7e00810320806c401aa015d04ce818b403f60ae7031d82a2c01af060d040d403560e2e0643031f8190403620077031d8203c189e00d700fd8031607760100803bc190403620ae70726818b41ee600a70661400ce003606430000818fc010206410312806c40006062f03a88188c1f320b15030e818a40c3e06330019801d402ce016500ac8053402d20621031b818e40f760319019181e1c0e2e014505ea82ba41daa07ef043c82cdc0c8a062b039a802dc09960bd90062813f4074a03ab081f80d5c0d1600ab003b81aac168a025b0125832441076023303168033e0f8e063a8062c18dc0e2e0643031f819040362040301fd80ff4039203d301e7818ec09160c1d0391818b41e02075f0484402de0c3e06230319818a40002063f00b3818840f760159031b80514166e073507cc82c540c3a08790001818bc00ea0323018c805340c72016503a883ecc1d0e0dcf01d580d620067001b0321818940002063f0040819040ea2062307cc82c540c3a0629030f818cc0c6a07ed02688107c006600b703108058402aa0637031c81e1c09fe0eef0378821ec213a03d50067402de0c6a041f02688187c0c460629031981fb4003606430000818fc010206410312806c40006062f03a8802dc0d52074703a581d340f0e0783031b8058403860147016c80b6c17920639018c80c8c0596062d016380dfc166e0359049d82f640c76094703b7808bc0dfa096c805bc00cc0c6a041f02688187c0c460629031981fb40036064303128000c0c5e0001031f802040c82075107cc82c540c3a09010322802dc0de2087b084e803140c6e00cf079680f5402aa06388067c18d40c8201b1045c80f9c0c7603bd0015c00ac182100c58320818a40c660623030f81bc4213a061d07cc82c5410f6063503f68190c0c7e01b100e181b9c028e066f047e82f240c72063d031680f541de60ab901f3818ec13120ec706fc402de0ea20635020f800cc09a209010322813fc11be061f0311818a40c6607ed0001818bc0002063f004083e64162a061d032781cd41b5200b7031b83cc4028e0319019180eac0c720dcf01ac402de0c3e06230314818cc0c6a07ed031f819040c4a01b101dd80f9c07c2094701ee82b9c1fea063d05a6818b200670635020f813440c3e06230314818cc0fda0001031f802040c82062500d881d441f32016d00af8054c0c420637031c81e1c12420e13059b8299c0dfa0ff504a34006e0006062f0000818fc0ea20f9903148188c0c3e063303c2842ac0a76001b00b2805b402be015300b7818d40c420637031c81fb409a20e1b070983bbc166d001b83128000c0c5e0081032081d440c520623030f818cc0036063503f681344006600ab00538044a00670625000d800cc0c6a04d1030f8188c0c52063303f68000c0c5e053b03b1842ac0f0a0001031f802040c8201b103a8802dc0c7600c503ca801bc1572072f02ec8091c0e4e0d79019b824241b4e0e1a8062c13440006062f029d842ac0002063f00408190403620751031683154046a0bff005a823fc04d60637005ec087c082a0e40805bc18d409a2061f0311818a40c6607ed0001818bc0a760763085581e140002063f004081904016e0a9f02438120c088a01eb031b807cc04d2024d00458447418e60645005dc3bec15bd00b7831a813440c3e06230314818cc0fda00030317814ec0ec610ab03c2802040c82075102918391404aa005b020a810740c6e008b831083e7414c9005b83c28148c0a160503045c81dcc11750033831a813440c3e06230314818cc0fda00030317814ec215607850000818fc0102064100d881d440bf20ab903168029c153a026900f582674101e01c9031b818ec082a03b9045c83bcc0a06079301ff818f414ae0638800dc000c0c5e053b03b1842ac0f0a0001031f802040c82062500d881d440c460f99058a818740c52061f0319803940066061102fc8006c015a00a7084a8022c076e062d039781ccc016e01fb00808016c1ca207bb02df80c8c157207e10265813dc20ce0639005d818ec019e00d5031b836a41c260bdb05fb402ee010206410053818b40e6610950001818bc0ec6053b03a8802b4076e072f03118187c20c209370238825aa00b7062d03c2807240382005a805bc18b40f0a063f00f58203c0392005b831d824dc20c605fb06cf4006e03620ffd00f5809dc0035003380008000c0c5e00e5029d81d8c21560785031f802040c82062500d881d440c460f99058a818740c52061f03198016c0d7a06b1035b818840c5607bb00458008409a20e1b00db82ae409be0323018c818b400660c550134818ec1c8a0cad084c802c6077e08ea8045c187c0c4606330314842ac0d7a062103dd81ac40c5606b70001818bc0a76076303c2802040c82075100568029c076e0e15031680d6c12120bd6802dc00040006062f0072814ec0ec610ab03c2818fc010206410312806c40ea2062307cc82c540c3a0629030f818cc00b600ad00558029c212a03b7031681cbc0e6609cf0045807ec020200b1072881eec06460ab905788132c099a04ef027b8143c0a0e077104608419c016d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xee0806ac1c5c01ca0625031681ccc06fe075f03a783c040eae071f049b80df401aa0d79031d405160c860001031f802040c8201b10001818bc0ea2061f00ae826740c5a0269039980dfc0ebe074f06d383c040eae079501bd813ac04660d8d055c404160e2e040d03c3800040006062f0072800cc00360643031f802040c82062500d881d440c46) (ReplayFast.packedGroup 1 0x1ab063f0040819040c4a01b103a88188c1f320b15030e8187c0e2e010502728051401aa00a7054e809a404ae026100f58203c08b6004900e4818ec101a))))
def a19 : List (Nat × Nat) := [(13,0xfd07882d815209804001a006c020), (21,0xf806a02000fa07903401840b005502200e0032005), (25,0xf105b02a4130080034014406c020), (45,0x4001fa0f107403701aa0d006483081780b005102200f8048), (59,0x1f00ec06a834019a0b6054822010a08003e81a00c205002600d8040019), (69,0x2200c105b0240110080038813406c020), (88,0x3f41e80e807283541920a4), (91,0x3c41d00b60548144092036), (93,0x10007f83f41e80ec06082f013809204882280f8040), (94,0x2e010007e83c41d00cd06482c010007103601a00a0030), (98,0x2900cd06282140d00580280124088008), (103,0xf405e02e016c0b5042815006c034), (104,0x38019a09103e81e40d006102c014009a0490100044010005), (106,0xfc07883b01c00d006783341820b6054826012208804001f40d005002480d8040008), (107,0xf107703b01a00cd06482a409a049), (133,0x6582cc15c0ab), (137,0xd506582f01700b505702ac148034), (139,0x2c20f8076034019a0c806082d81600a904c023011008704001f40d006102801300920360100044010005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62307cc82c540c3a0629030f818cc0de2087b038880442015b061f0311818a40c66063503f6818fc0c82062500d8818ec128e022f040780eec04d206f1084e8092a001700810000818fc0c4a001b0321805140066064100d88000c0c5e062307cc82c540c3a0629030f818cc01ca000b03dd803440c76022f0407807ec04d2024b06c6802b4139e0ec90545818e4019e06368068c187c0c46063303148002c0f7600010001818bc01ca0033000d8190c0c7e008103208189403620f99058a8187401a2087b006d818dc025a015d04ce818b403f60f1f00698040201a3001b0321800040c7e008103208325c0c460f99058a818740c3e064d043c803440c660629000581eec000200030317803940102063f03128006c0c8601450019819040362075103c38033c0832071704b082f541e5a0639018c80c8c0e0e0709008183c4c022204cd00aa806841ffa011680aac02b40156098e808bc18f40c7e062903118187c0c6601eb00f68288c1ee607a700e38077c03ba03fb03228322413a60067058d820420223062307cc82c540c3a061f0326821e4028a064100d88427406b2035301bf8339c026a062c8081c1d4409a2035901a980eac01b305ef00c5403460c3e06230319818a4001607bb00008000c0c5e00e50040818fc0c4a001b0321805140066064100d883e64162a061d008181bc410f6066b006c813440b3a012d020e820ac019e07170068804140c560f7b031c4040e0c3e06230319818a40f7606430000818fc0102064100d88036c0c6e015d05a5818b401f300d3078f4036e0c3e06230319818a40f7606430000818fc0102064100d881e1c0832007785738063400ed00d9830f8188c0c660629000581eec000200030317803940066001b0321818fc010206410312806c40ea20f99058a818740c9a066b006c821e40c6e07870067810640e2e0639008b804140f4e0f7b0322818ac09c600d581ca8024e0672004f816281ec2001700010001818bc01ca0081031f818940036064300a2800cc0c8201b103a88188c1f320b15030e818a40c3e063303108002c0fda00d500a98024c0c5a01550326821e40dfe070300ac832bc0c7600d9002780954196200db031540366133a01fb05154013e0016062307cc82c540c3a061f03128006c0c8600330040800040c7e00030317803940c52063303f6803540c8201b100a28054c0c42009300aa8193410f207050380819ac0c62062700ad818ac196206af00f98014402220e5100f68288c0206010100e38197401b2065f0027819ec031e063d0580803e4161606c703438228c0dc20275012981b641ae608a900ef808fc13a5015b83a8802040c820001031f8189403620033000d8190c028a00030317803940c3e06230314818cc001607ed006a83e64162a061d00a981884012601550326821e40e060159026581c140e0206ff031681d7c01b601f300288044403d601ed05118040c020201c7032e80364009e067b00c782c041616067300ad80bbc02be0535027582d5202b7062d049b819040c6206270314818cc06ee084b02848276404a60dad036981b640dd608a8806dc13340996075f03a8832c4134e0693006d80ddc0a120d3704ec4036e0f0e0751017b80bbc18c200db00ad81d0402be04f5027580fdc185207b080afc1e5400de0393019b4056e0ea2036f01b680e4c09d603370037405660c420625031183e64162a061d01aa842740d6a10650638405560006062f031681d7c0f0e061f0311818a40c6607ed03108000401ca0081031f805140c8201b103a883e64162a061d06d4821ec16fa0b9b037a81bdc0de601c300e48070406ee084b01be80fe40e9e063b0284836340efe075706d082764130a0133819d80d52012701b100538024a01ab06210320818940362062307cc82c540c3a037f01c3818b401270a9d012b82e6c1b8d000b8310800040006062f0072800cc00360643031f802040c82062500d88188c1f320b15030e8002c06fe0387031680574153a0637012b80954019e085104bb839b40c71000b8310800040006062f0072802040c7e0625000d8190c028a00330320806c40ea2062307cc82c540c3a061f00a981e1c019e0639006a818ac196206af00058309c03e602550049804440c8a01ed0407832440a6a063b031681e5415ce015501cc821ec130e0f0703358443c0266106e80a9c188401ca0643031f8188c1f320b15030e8187c0c6e0b8f00ae83d5c038606e706e5818ec0c5a06950663821ec05e209dc80a2c19040362062307cc82c540c3a061f034281cd40e66087b03168029c026b00290640403560c4200010001818bc01ca063f0040819040c4a01b1031183e64162a061d03148187c0c6600d5005581ad4219e09f5050b8014420ca0b3706ad8116a01ab09cf05078330410f100cf80008000c0c5e00e500198006c0c86063f0040819040c4a01b103148188c0c3e0633006a81884026a015d07ab8070c133a062d034a81ad40d5e01fb039980dfc0ebe0cc704e7818ac156e0233006782f5a026b00d5031081034000200030317803940066001b0321818fc010206410312806c40c460f99058a818740c52061f03198051403e602550082807b4101e0c9103a4819c40e820745038d83b8c0c76062d037880dfc126e015303578056402aa0c59019f81c240e1a0711009a813840c8a07c5031e8274c048a013783c781462026b0001031f83b8c0c42040d0001818bc0ea20b47020581914026a0137084f4055606fe075101ac805540fc10159819c827e417ae015580558433a02a7075103158053605a204e505214051601aa0621020681e1c000200030317803940066001b0321818fc010206410312806c40c460f99058a818740c52061f0319832c412ee062b077381394028a0879059b8198c00ee063b0407807d4197e0ebd0027405160ea20c71019c81af40d6a07b101b6813f4073e09ee8082c1e1c0c7e01f30088807ac101e01c9031d82cd4101a0a86806ac10340f0e00010001818bc01ca0033000d803540c85) (ReplayFast.packedGroup 2 0x1b10001818bc0ea2062307cc82c540c3a0629030f818cc003606430019805140016063503f68134400ee063700ae826740c5a01f5013480dfc0ebe0ab90055826241bf2024b0023818ec015b02f70425401de0016063502688187c0c460629031981fb40066001b0321800040c7e008103208189403620003031781d440f0e04150056822e400ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61f0311818cc0c520001031f801a40c4207bb00388000c0c5e008103a883e64162a061d02688209c083a071306f781bc410f6070900884002e0002063f0040819040c4a) (ReplayFast.packedGroup 0 0x19c076c0c5a0645029a801ba0037))))
def a20 : List (Nat × Nat) := [(5,0x7882d815209804001a006c020), (13,0xf106482d815207d03400d8042019), (25,0x78830416c0b005482800c205f027810006c034), (39,0x3b817c0af053024410e02e), (73,0x3b817c0af054824410e02e), (86,0xd505e02e016a0a403e81e40ea015), (106,0x7f83b81820af054824410e02e), (108,0x4001e20cd06482a4092029), (124,0x6a82d41220880428134092045), (130,0x2220f1070034019a0b604602000fa06802c014009804901b0080032008), (153,0x74039c1700b005782a4148028), (154,0x7c02d00fa07903401840b003801a8090032005), (155,0x3f81f00f707302d8166076), (166,0x78833c1600af05502a410e02e), (169,0x3f01c00cc06082e016c0a404802000f2058028012406c020), (170,0x5802a414808f04381e4072019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3031781d441f320b15030e81074009206f1043d84274013e00dd055c818b40d0600290790807dc01be0637038b8062c1b920219052c803ac03d500df8001818bc0c3e06230314818cc0fda0751000d8002c09a600dd055c818b4010206410312801240de2109d0019818741f320b15043d81a0c00520f210142807dc0002063f00d882a6c215605bf010c8421c2076099c806ec1d440066001b00058134c083a009f060b802040c8206250314818cc0c46061f002481bc4213a061d07cc82c5410f607ed0001818bc0002063f01058081c1312007d006f842ac11be063703a38070c01ba035901bf8040a013f07510040819040c4a001b00058134c0c52063303118187c009206f1084e818741f320b15043d810740fda00330001818bc0002063f029d8027c04160989003e8037c0c6e01c30373803740206011181bf825320207062d0080c08c401ff06cf00148258a01bb066f076e81c2401ba0def07c84037e0036000b003e818940c3a061f031183e64162a0989004081904040e020b03a88134c0c520633002481bc4213a087b020e81fb400660001031f806c40006062f03c381c5c1ce60dc9006f818b40e66037f03af80d64142e074f076e81c240e22077d06d5839c4147600e3879280df201bf02310367800a40fc6073301bf8165414f1009f8001818bc0a7607510040819040c4a001b00058134c0c52063303118187c009206f1084e818741f320b15043d810740fda00330000818fc03620ab9031681a0c00520f21004f80a1415360637038b8372410a2108701d58241a0093041d030f8188c0c52063303f6800cc0036000b0269800040c7e008103208189403620003031781d441f320b15030e8193c0e6a071306d4837240092053b006f82ae406a2062d01c380eac046206cf00db83e7401c608d30018826fc0fc601f5014181a7c1eb2098104d7818dc01d70955031d4038e077603c706e9818da01bf00030317801240a7607510312810740002063f030f8188c0c52063303f681c4c1b9207350377800cc0036000b0269802040c8201b107cc8082c01c6063b04a3808bc038203bb01e280f1c0dfa063706f281b9c028e0f3100b0818e40632032301d580e941be2035905ec81dbc0a2a002f006dc0ddc0c59002f8367800bc1a8d004983a881894083a0001031f8187c0c460629031981fb40e260dc9039a8193c0066001b00058134c0102064100d88000c0c5e0f99058a8187401a600db0024802ac0416020704c4842ac11be07bf03c18038c0c76094701178037c1bca0147031c8139409ba02c88071c18940c3a061f031183e64162a098900408190401560751020e800040c7e0629031981fb40e260dc9039a800cc0036000b0269824ec130611230316801de013e0cf08024c10740e2600d303a8818940002063f030f8188c0c52063303f6837240c9e001b00058134c00920076806dc187c0c460629031981fb40066001b0005802040c82018b01038185c00ed00d3830f8188c0c52063303f68006c001604d30000818fc010206410312806c40ea2063703c38299c077603f7041c80346128e043101f0401de0006062f03a88006c001604d3055c818b40002063f0040819040c4a01b100ae80864028e07bf007f818e200930713030f8188c0c52063303f68000c0c5e075103c281d8c010a0e1a8019c006c001604d30001818bc0102064103a8818a40c46061f03198190c0f0a10ab03b1814ec040a0207031a81fb400ee0e1b001981c4c010900338019802040c82001b00058190c21560205031a801dc083a00030317800040c7e0049081d8081c0ea204d3030f8188c0c52063303f682ae40c5a0219010b814ec0c4a01b107cc82c540c3a06f1043d800a4019e02db05ea81d140c6e035305f683b72019f062d030f8188c0c520633031a81fb40c86063f032081c2c0e1208b901f380d4c0c7600e3065d808d4188500338001818bc0c86053b03c2802040c82001b0005842ac040a0635003b8386c083a0001031f8012420760625010381d4409a6061f0311818a40c6607ed055c818b4014e021903b1806c41f320b15030e80b5400660085832781cd406a6074f03ba80d7c21c900778001818bc0002063f0024840ec0c4a008103208006c0016064308558081c0ea204d3030f8188c0c5206330102818d40fda0ab903168029c0432021b029d81d8c0f0a01b107cc82c540c3a0621085d83e74005e00310014844ac0c760da9043d807cc00a203c1041f8282403d6063d031b82a7c1de2045305fa818e407ca050b03d380f5c213500498312802040c82000303178006c0016064308558081c0ea204d3030f8188c0c5206330102818d40fda0ab903168029c0432021b029d81d8c0f0a0001031f806c41f320b15030e806dc1f3a0069003b8083c225610bb06d4821ec00a2002f0018820fc0e6a0049031d818f406a6066701e08260c08a608f501f281c641d820a98803bc00040c7e06250040819040036000b0321842ac040a06350103806dc00d200030317827240ea204d3030f8188c0c52063303f682ae40c5a00a7010c814ec0ec6078500d883e64162a061d020e8386c02360033843d80bcc10a2094700fa82b9400b5001b8000818fc01020641085880aec0c85000b8312800040c7e062307cc82c540c3a0629030f818cc001600690038818840f7609610822818e4003606430855800cc0c6a082700db810740e2606b706f7826ec0de2087b031581c2c0109003383a88000c0c5e053b0037818b41392008103208425421560621030f8188c0c66062903dd825840c6e10450019817bc036d003380008000c0c5e00e5029d81d8c0f0a063f031c8051c0c3e06230319818a40f7600810320806c40ea20f99058a8187419b200410769818ec1b52087b06458194401d607350389831dc20f60644800dc00040c7e00690310801c40c3e06230319818a40f760961031b841140c72014700408190403620003031781d441f320b15030e8070c003606350072826ac03f6026100f8832440065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73501a8803740c6e0787020a81c6c14ce03bb01fb8034c039200d1029d80eac00ea0cc4806ec00040c7e062500248188400d2000303178006c0c3e06230314818cc0fda0f9d0019802040c8201b107ab8070c0dce0161035e842ac21fd009f8341800a40fc50049830f8188c0c52063303f6800cc0036000b0269800040c7e00810320818940362) (ReplayFast.packedGroup 0 0x758269802040c8201b103a883e64162a061d055c818b4014e023103678027c10f6))))
def a21 : List (Nat × Nat) := [(5,0x3c416c0a904c02000d0036), (13,0xf105b02a4102036), (23,0x7e035010007d03a01b00b805802a811006a019), (25,0x1e20b605482600f8036), (36,0x3c41920b60548260122036), (58,0x1e20e006483081820b60548288130092048022811007d034818406c0280100064022008), (59,0x46416807d03c80d4052014), (66,0x7783b01d00bc05b02c015208c044021406c028), (79,0x2d013007402c00f00700350100064010005), (103,0x10007c03a01c00d005b02d01600a9047821c10007c02c01400900360140080028005), (104,0x7c03a01c00dd068032418809804a82200b0048), (109,0x7a02f01700b6052025006c034), (113,0x6a02f01700b505902901420980420154068019), (127,0x7e02d010007d03a01b00b803801a8090032005), (128,0x7e02d010007d03c81b00b803801a8090032005), (129,0xfc05b02d010007d03c81b00b803801b0090032005), (136,0x3a01820b505802a414c088)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x330312818fc0ea2062903118187c0c660787027f820e40062006900388015a006306cf011881894014e063f00d88188c1f320b15030e818a40c3e0633064d800a40e36003f03dd800c40c41003f839a80d44074200848018c1eec15f601c90662400a60de2087b00f38027a000f0033003e81b3c01020641011881894014e001b0005801240c6a020508558134c016e00010001818bc01ca063f00d881d440c460f99058a818740c3e0633005580dfc00520787020c810340c420639003483314013e01c106d4821ec0c76000704bb807cc00a2025500f681e9c145e0d8f00238278c03be0645031e800fc00620535028b8233c14120aa904e9400a6015600290312802040c82007d00538006c00160049031a808142156020b0269802dc00660001031f806c40006062f03a88188c1f320b15030e818a40c3e0633031b8070c19360a9b0034801c40522029501458188403e209e303dd827a40826063905278075c03b601df0409821ec0c7a06450389814d40a2e02dd015183a2c17e6074b0069c3bec1acd00298001818bc06fe0033003e81b3c01020641011881894014e001b0005801240c6a020508558000401ca063f00d88188c1f320b15030e8187c0d0a073501a3821ec0052009f0790801a400e20285031082584153606368055c00cc00fa06cf0040819040462062500538006c00160049031a808142156020b0269802dc000200030317803940c7e01b103a88188c1f320b15030e8187c22120c9b031b81064081a06210662807040c7600ab039a81ccc013e087a8055c18e40c42063f0312844240c8200a7031a806c40c460f99058a818740c3e035503f8821e41b06000704bb807cc00a2025500f681e9c145e0d8f04f18077c0c8a063d001f801fe0a2e09d2803ec02040c82001b0005801240c6a020508558082c09a600b700008000c0c5e00e5031f8189403620751031183e64162a061d03148187c0c66062d039980dfc0ebe0ab9088480d540fe207bb043c82cdc0c420153037a81bcc0f0e037d03a781d5c00ea04ff0280810340a6a063903228001c13aa07a6803ac0d7c1e01004980198006c001604d30000818fc010206410312806c40006062f03a88188c1f320b15030e818a40c3e063303f6801240c420f9d0034801d40156007f0105801f41eae0637020a8034c0c5a073301bf8037406b206f1043d83b740e22066b0075c31141f2100d38000818fc0c4a00490310801a40102064100d8800cc0006062f000d8187c0c460629031981fb41f3a000b003a801fc1eae0637020a8082c015604d303a88034c0e66037f01ac803740de202f3006fc1c4407cd00dd81dd82b9c128d00d3801981b3c010206410118800040c7e062500248188400d201b10001818bc0036061f0311818a40c6607ed07ce8002c00ea007f07ab818dc00fa00ab07cc82c540c3a020f03f1821ec00620a66803ac00040c7e062500248188400d2000303178006c0c3e06230314818cc0fda0f9d0019801d40015) (ReplayFast.packedGroup 3 0xda9043d800141aae0b0700d98011e0da201f08022c1b3c0cfe059502cd8258c0b1a065d07ae821ea00670001031f8000c0c5e000701c28409c0c8601c30311818a40c66061f03e68006c0102064103a88188410aa0beb048c8256c1e6606390571806cc209e01f08018c000c0c5e000701c2800040c7e103b08138190c20420081032083e640c520623030f818cc1b62006900228395419e206370005c0a1415350007800d800040c7e0081032081d440c520623030f818cc0c4a01b100058134c00660049031a802dc041602050855801f4000e0031031b8326c00d20071031081eec007f09b90859400c6000e007d0040819040036000b0024818d4040a10ab01058134c016e00010001818bc01ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x121045280114003a000505fc81914009202eb0028c3dd40c75004981858235403660c7304f1400160dbe068b003180164004606cf0118802940cfe096307ad819740d82) (ReplayFast.packedGroup 0 0x160dce0a9b014880a54050a02810145800cc1f3a066d06e981ad40046))))
def a22 : List (Nat × Nat) := [(2,0x2aa03f01f00f107003401980c206082e016c0b00548288140099049022811008003e81e40e806102e013407803801b00d4052024011008403000a), (3,0xf105b02a4130036), (5,0x4d41f807d03c818409a035), (20,0x55407403081820b0054828813009204502100e805801e00e006a0280100064014008), (24,0x3c416c0a901b00d4042019), (31,0xe806803081600a905102801240910450220050010), (35,0x16007002000c205c02d81600a004b), (36,0xbc03e01700b6050026412808804001fc0fa07903080e006a018), (40,0x2aa03501980b605a826412a08a03601700a004d01b0030014008), (58,0x7782e81560a7), (63,0x7f83781ae0d506302580ee056), (105,0x4001fe0ce06082f015c091047821808000e), (110,0xf807403801a00cd06482d415209804402140b0048), (111,0x7403401920c4053822010e048), (117,0x7403401920c604c02200f205502400e004802000c8030010005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2211 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2211 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2211 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2211 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 14, outRef (256+i.val) < 2211 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 270) : outRef (i) < 2211 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_2 : i < 128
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
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 270 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 270 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 270 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 270 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 270 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 270 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 270 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 270 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 270 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 270 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 270 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 270 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 270 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 270 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 270 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 270 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 270 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 270 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 270 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 270 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 270 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 270 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 270 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 270 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 270 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 270 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 270 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 270 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 270 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 270 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 270 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 270 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 270 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 270 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 35, newAt (2176+i.val) < 270 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2211) : newAt (i) < 270 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_17 : i < 1088
  · by_cases hp0_8 : i < 512
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases hp15_16 : i < 1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9473
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9473 < 270 := by omega
    have rr := routeEq (i-9473) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9473+(i-9473) by omega]
    change Replay.Sat f (wantedMask (i-9473))
    rw [ne]
    exact good _
