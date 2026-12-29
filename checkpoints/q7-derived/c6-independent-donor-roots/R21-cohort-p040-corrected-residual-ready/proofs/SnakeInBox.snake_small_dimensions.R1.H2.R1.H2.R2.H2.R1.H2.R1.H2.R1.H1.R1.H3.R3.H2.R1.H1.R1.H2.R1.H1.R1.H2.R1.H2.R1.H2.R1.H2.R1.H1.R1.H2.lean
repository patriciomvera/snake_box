import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2084b3320a487521d0b616ebdbc16e7c49f1280b20128c4b812acd2a14204f71411b9e0c5c3180c801ef07b81ed07a8b482a6467819b8914189499d18f09ce18fc63e18881e407881df037421b0878224102c23a13a44ed13c81bc06e81b813a04e513904dd13701b406c41af0dd819e else 0x6f45bc56e8d20b433c3470d2434c0d7c3570e410e144781fc07ec1fa449c1f8448c1f6447c10c042d0f604290ee04210ea041d0e56fa1bd06e88a1035aca2b2860a9a3daca932a50f682a38d28349c9d13c38f05274cd193484ef96f68f69221892d255cbed24b0be62f94ef62f90f0f) else (if page < 3 then 0x21191344e9087c4e8dc066ff5bd46e990d61ef90ff43f90fb4e753831d7872f47c072e47bc74b1d292e01c7d1dc1d593441d553431c9d1e81d252dc4b6d1d96ff1bf312f84bf13344c944c851044c4519495512f44b5bfb6fc9bea6f49bc66e9044c119445843e10f3493924d4931bf1 else 0x7051c0d7021bff6fd5bd56ea0a734db0a7f29f4a7829d4aa92a80aa32a84aa46fbd4ac271c9c44d5134a4d2534f52a89dc4d4c9d74d4144d276544c4d214774d394904ff09a84ba12e74bcc9a54bb93f7269d3f24b9096b25a920747e13e747d920051211ff4f813df6fadbc8511c844)) else (if page < 6 then (if page < 5 then 0x7005bf76f5dbcb6ea94593d80f5e3d60f5c3d64f6e3dc4f7351915813cc0f213ca4f2c514cf2b384140c4ffd6635009c1e7039c097001bf66fb1bd66ea4da136e4db436a157755cd30c3500d48353535c34fcd4c4d6cd474d64d4a4d68c2c3184c2b30a8c5a488d21e55592205585c18 else 0x177877f63f477a63a590b149c523148984260fc52663f98fc63ec52060f583c60ed08a4215090421d532427962e422509f42916d37091c217045c036fe5bd96eb0fdb3f64fd77095c237081c0b7009bf86f61bcc6eacfbf3ee0fb65255c1d7011bdd5bacf9b51e55935941c22707dc16) else (if page < 7 then 0x641d906354190935459056890b9a2e6cb9d6805a1067fd9fe2dc8b6c2dc5a0f615cb70682d8566828ab065fcaac64619736455977645998061c08e123888e323c08e8262c98a65f89866530985652196165799436508882658087f6125848657595c611c81720497f95fdd86617685db else (if page < 8 then 0x63cd264498dafc4989afb6be988046b51af46d51b16bb1aca48f9ada450d142618185e6175109442180c4439107602910c6025acc602106241790a842a8fdf40299ab66b5a4a6a11a4866bda4d6a15a973ded984662998366099883b60ed33b5cde9699d8f93378cfc3380ceb354cd4f else 0x6631992663db3e50d143e50e945865b996d65b13cc4f493d165559546cb9b2d6cb13794e4139564b5393649d9266bb592a64a5b096491ae86b9d92c6c559256ba9ae964a1b066c15ae64ce53264cd132f4ca53634d993614d9590d6b7d36264459106bf590c6b798e74ab12bd4ab52b2)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x689d58b68b1a2568a9a296d9da260001a2b6bd9b6f670952a5461521547951d54699c65521b23671d54b528d4a566c99b452d5b186c69b3f52e99b652d99b16c6d4b866cdb406c5db51520d499527d9a3526d99e6c3949d6681b396c29b4f6c31b37663946b665198d664598b6641993 else 0x6d69aa16d61b596d4d6f26e05b905b1d6dd6d316e05b85b4b5b956715a05a896a2db426a1da8d6d11a886a39b4559556706cf1b6d6ceda5d588961a587d61c5911641591db2a5915b285919b296ddd5a156895bb56f95c1694da576949a586c85a546c75b1f6df956e5621a28562558a) else (if page < 12 then 0x4b6124b6b95ad74471ac2437daaf6a9cfe36a40f6769fcee33961a63373da422ec9a092d159c32a20904656c85765047d318284d86211c2870a5c2a5ead7b56ac1b606d85b886ad9b626e25b656e29b966a997a45e8179e5e7579c5e69aa86aa5aab6ab1b5d6d797625d7d75c5d79aa5 else 0x25c896225847771dd87721dc076f1db876c1dac7691d507521d407471d187421cfc7151c3870d1c3070b1c087011b4463a18e463818dc6361865b9a5ec1b995e9db985da9b976e55b9359d1b915969b8758b5b84569d5716d7d52c6d6d4a76d554865179b3d6cd5b2b6c89b134cf1b04)) else (if page < 15 then (if page < 14 then 0x3228b1d27587e83e749dd26ac48702ec47811d00b807c01e306ec1b706d41a3068419f066c0ae02b00aa02942010459c4c712dc4a711ce2e38ace293870e163850e113834e0b3804e5337e8df437a8ca32dd0e4e2b88e3e38e83f354d15304d5925e47810834204ddd3518d3634d4a8d else 0x5fd18ec63a97f0616984d612d843610583e5ff57f35fc57bd5f393aa4ea564f377d2fa55652f95661558564158f325d13d5590b68594559451e125a4e992593f149a23e50c92376cc903e60dbd1bd469a2ef4d0e2ecd59c3f384863f304832c7047e3704482326047f324cb163264c8d) else (if page < 16 then 0x6b89b706db9ad46da19e86e01b746d99b016bf9b526c01aff6675a9e6671a966a55a3968e9a68648da5f687d9206879a46686d8e163d9aa363c9a0763bda0563c5a5e6811a4163c1a3d680da3868eda3768d9a0260099b06411903640196365418ed65398a06a659b566b99a2666d996 else (if page < 17 then 0x132947d5bb4faa5f291ec47f588854302294cf92ae4ae4a6c295141058ac46967b97936754ce9179ce02625988511858a53cf091133f4cbc629da2d29c0a6956c18ba545c366318048f2b14a30584ccf40ca92d369b5a6b6cc9b8d6e2db126c3db116e0db106c09a176869a196dcda18 else 0x4b7c4472e54f4241345cf47011914168cea33a15fa50ecb8946f0dab257c5df58a14f071155f7534d519588c9480d2d93b58459e523090d3435c432434964b35a157b5d84ba253c997d41ec71254018af605cb902e305e145ed8a663e183a0ac551c2848a4960545e00a4835262e56c8))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x65f13e367f172d33854365d748c135688e66260b1f468d19b3c704aa02bd73b5d691b45c6571c3830acf2b34acc2b1cac12c2043910d041f1088152055406e01d09bc2b6c042049d55c3e48f913958e5542ed0b9511147351d1c487119c44710dc3c70ed3963668df312dd57012d8d79 else 0x461057c285450c27c449129a85f76778ee457ace9d23a981e5c6ca605f4518d3508a4d36f8a5a291561b5ba4a61290142833c8a6626f541d33b1a3150c96155801820114d81a6288ef14604a64296c5d223ed7133fd4cdf67a8d6a67acd1e31cc8e761157cf33599ec57d4d3232b48f9) else (if page < 21 then 0x5e6cd034cb0d9f22ed37229388ac0978ed66ae527614bcd24348d82a5ac45eb27ddaf93df45f83e293be465d19467bcedb3c5853762745fd49e0eed410161832f57e43d7cf874695661463160423d90d0226960d209d1055e28a3f11495ff3f4cdef34404b41140f1440fd8b127fd899 else 0x5848898470531362dd8225f48f851741778556cece17440d306ad06541e45b106646c660508dc090ce540864fad465519c0dc89ae12244686970f2e0a8021129711d838dd7db46742175820bab41486824d60fae614c8fe545020d2e2d53b5864f1d0dbd9d00f64f15673c9ca06e4b3c)) else (if page < 24 then (if page < 23 then 0x29c986d287c8ef2391753693973e5fac29f24396f72e20f0662d435c2ea58975f681c267c425b04a09ef3f1d78e28a00ea036983633b4cef54993e13d1c7140ea436e5cf4cf029bc45b15198dc2a00ba80a557dc3b2c0b45d1c6ff093143957993552e4da9f2ea8fd035e8d82413d1c3 else 0x290d8ab3330d973fe85f336712b408882370b183700e643b11b3875136d917c5fb021823493815c1c09e5afd861585ca8146e454134f91b323b18501f6c70008bc0d9462d1924abc1cf05a4ee9080c33f020828062b4a2532e842a150c5cc0c78a4846c943350dd29807d466917380d6) else (if page < 25 then 0xa44ff469109f653902df5decd78342d5fe41e06ec5c615200b7550d540d11d1750f0d242527735cc6f05df8d754144244089d07c54486ee19c5502286950a624582b2781666282ccd15cfcb56582949128d56c5361d182336505f2d0cd815f4c6585ce4a2e135836328c4f170abd1fe else (if page < 26 then 0x198543d51844a80964d313414513183823f27854e74e2c1c11234b7a1c107090b558ae025d201291c9fa0b299cd10319310f343cc0f243c80f143c30ee803f0ed43bd04a48580e78cca11194fd3cf40fe5d55826271569823e905816eca774140d1828757893f54ba1417459115458be else 0x1c280c71320096574825108d490c19d07cb543935109b03aa0b7150f5e1d27c53e064a2e9428707486344b00eca59ed23748d80c402146e312497d519497711d3849934958901230495125c4961de4eba105841728b41a703c8a6d11acd803f48140479c6533fa54ad0e94494124c90d)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x4caceee35902ab06a04a103202cf4cb8d61581c6770d3c75704f94eb495161657f42bd0894490588421f0ab42d005e881c4cc0833283014e68c13ad3cf952935886cf0edcee83b9d2102838eec53dca4257b586b42e1183298cba6097425a0ad0a5819bc0b728bc9f536cc1790841823 else 0x4bc439f03cca684f1c95d110134029944984a840f528d85d503d04441034d1317a0593110c1e629285e207947bc2cc05fa3c9544517b003c28b0f181eecd0217a89df2cbc4b334481fe34545ef54404bd1ba884a53d846310c174011706fb4558a201bd0f2668d01a60414a0d6064106) else (if page < 30 then 0x334056004513e949d127356795a368b81c85630290079c03d132d9bf15003a303a40cf37f8e3015145962ec53b163194ef29741770714ecc44851da53b959a57f043f34294f519140c235981c33f059c063050ec0ead56917941c629ec1ff3c78a3955fc14d0eb118a0ae42470814fc8 else 0x677d5d059494891a44215083030e04407d93ad11d661392cb619166252357c55c40bb010bd5ae678d2ca32d4ca146c006a53812c955a17d42b6499a26f922e06f94de607d91425ecdf53810b8428cc3731510542164849c5dd17de5b497c638394121314e170444b8a02f45e45f2ca00)) else (if page < 33 then (if page < 32 then 0x691c17e61dd4dc052d29b37d82aa05bc0c016f0e1858a8e1338195f90a74e0038208200a24f0b35717250b0d69757e1186544c04d37b51a63c688bc56bd4c8327d7480a20cbb2d2c24f2fbc37b40a51a72c54629052424808802d22e0826115882cc05fcb7e17f92b52ebcdfc59d53c8 else 0x879e10f8601fc57f35fb98565fd97ef6156817e1d985e6178879a0dc849e15e856e12980d603280d20ac80ce1d5854a17b7e15f957ea9f987d8df927d2decb7b3ddd27a71ddc7895dcd7741dcc7799e177861e847b4ddf37915edb74fdd007361c8274d9d457611d867259c787245d9a) else (if page < 34 then 0x8c5a2208cde2198b9236d8d062628ac221189f236c8d5626189962a58d463608ba6268868a1ce84b210e87261e184061cc87da12487be1ae86b60d17ede1f086ee13886ca05e84ea1a5833a0ba81de05b838605985fa0cd85560c28096184833e16d834216f85c20b986da1ee86d21da else (if page < 35 then 0x923242891d647191fa51d8e9e3f78f823df927e3b791ce425924e46d922647291da3e490764a48fe246392f63fa8fee45793e64c692fa3b8930e38a90623d093d247b938e51c93ce3c28f6a419946252090ea41093f247d8de24048d1e26789d22c7894627388a22c98cda2368d262cf else 0x252c8ece49a91c249d8e9a3b2904641791d24a092523e18f1246f90b24b9921e3ef924a5298fd249b8ff63f9916641c))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x392438741da3b81183f06607028cb20d70900601a8370ac510a114b1be1848a0b64d40806184a0547205005d0f808c238d404a702174570bc4ac6094302c29c969f10da7188c2912520c0f611055a24c1783906209c43821 else 0x4461600f8020068103b05204c0386309e0280a40d8710a80180d0070ce2ac0ba6f588070078ad2364340f0d81280b41100a120bcd7506e013aa72990f2f48d42b95910272903a3623abd1418c423220c8fb391d272c91891) else (if page < 3 then 0x9a9841906424c5f07008b166188058683321dc400450f45ec1d8b00003b586302550254060d12544045f33111aa90f10862f05dc281121de2dc7a8650fa9b03005f21831c170bc0a2bb085a100800fc9282818a2d05f9c5 else (if page < 4 then 0x468640420e212c1d0cb8880320f0ad26d4b21e0818c9130b28eb0435201c04d95f008b0547b000666bccb00d112690dd84c10a26831b3f41814c5d1b9234020921390978b00aa3c1d823c3a83d03a16809a0f4a8ad8c79bf else 0x16a238759890aa5e43d922074108460991241bc3932609e208089330201248b9924cac84af05c0242c4be85b06c5603c86a12e5f8e3a0e0023741a03e36051c4e06b2001fc541132ac49c028fe)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4343190f656cbc08371845c630d71af4060a02a34bd389c08ce484011dc37380f17400263e9858e66389b5ee323484d9a7362c6e4b23329d9c0a55a970aed2361ba02e73d9f21eab else 0x830e5261f98abe2af2591e592fa9c4a4e0ea951601f388445270b4358e128bc6cad854914805c411c8c31a707e288be666f6b1e1169993ce17edc6789244330e8e96138764ba7087) else (if page < 3 then 0x40a86708c9c35671384b0a26e825bce234ac9c4e0c938354e27105094e271381b4e270219c1d2710974b6a58ef89bed4c5f034ac805b654d93f2d5c4e1bef800a71b6fd234989eb1 else 0x9c40271389c4e271389c4e12b389c4e271384bce154cb9ace0863d9c4e271389c3f270b915ce21d389c4e270601a4e2701c9c4e149389c4e271389c4e1e138471d5064812ce02b38)) else (if page < 6 then (if page < 5 then 0x9c4e271389c4e1a1389c4e27138924e271389c4e023380b28c1738812ed0ad120cc2713822ce0973831b4c8e0d90ce270298226270082a0f8c48f44ce271389c4e2713878ce14507 else 0x9c44a32ba5714e649b4d4e271389c4e271389c4e271389c4e271389c4e270359c4e271387447671389c3d4a1169c40e71389c4e271389c4e27138164e27138854e2702e0a0b67138) else (if page < 7 then 0x604e271386ece1a9389c4e271389c4e2710b714e271389c4e271389c4e270de9c4e271389c4e271389c4e167387cb8671389c48270fe60ce271389c4e269389c4e271389c4e27138 else (if page < 8 then 0x9c4e271389c4e271389c4e271389c4e021389c4e270099c4e271389c4e271389c27671389c4e2703b9c0f271389c3b671389c4e271389c4e27138211387e228883901389c4e2701a else 0x9c4e270cc9c4e271389c130a4ff9c4e271389c4e271389c4e271389c4e271383fce271389c4e271389c4e271389c4e271389c4e270886244270d79c4e2713826ce2707a9c4e27138)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x9c4e271389c4e271389c4e271389c4e27138344e1e8929c09e71389c4e23f389c4e17d389c4e271389c4e1e7389c4e270c39c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c30a71389c4e271389c4e00f389c4e270a79c4e2709e9c4e271389c4e271389c4e271389c4e271389c4e018eb72ce271389c4e271389c4e2713824ce27138) else (if page < 12 then 0x9c4e271389c4e271389c4e2704a2d4e271389c4e2708a9c16671389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c3ba71389c4e270679c4e1cd38 else 0x6c4e271389c4e089389c4e271389c4e141389c4e271389c4e271389c4a271389c4e23d389c4e271389c4e271389c4e271389c4e271389c4e270a99c4e271389c4e271389c2a270e4)) else (if page < 15 then (if page < 14 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 16 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 17 then 0x9c4e271389c4e271389c4e271389c4e271389c06671389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271380c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 21 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 24 then (if page < 23 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 25 then 0x9c4e271389c4e271389c4e271389c4e271389c4e270ce9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 26 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271382ace271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e0ad389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 30 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138)) else (if page < 33 then (if page < 32 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138) else (if page < 34 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else (if page < 35 then 0x9c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138 else 0x4e271389c4e271389c4e271389c4e271389c4e271389c4e271389c4e27138))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x26c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037013005bb80fc06e017ee03901b805edc072037013ccc22f2f094cbc2232e03700f806002f015009801d2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e06f01f80bf780fc05e00fde02f013803f780bc05600f948446500a801c00c00520260120022500a803400c00520260120022500a803400e006002901200229c06e027003ee02f013801e9c052027003de029013801f701780a404f42061020808684082021008e102080840238408202100cc101080640238408202100ec101080740238408202100fe1010807c0230404201f008c201f00c80465c0ae017003cb80dc02e007ae03700b801ea806402a005880140060020008803801800888024006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401800891028804401f2208f008803e780bc03e00f8f027803c00f1e02f007801e780bc01e0078f027804401f1e02f008803e780bc02200f9e01f008803ef00f804401f1e011007801e7804401e007bc02200f003c2019008802648044012007,0xebe0e5a0df60d920d640d360d070cf10cdb0cc50c610bfd0b990b350ad10a6d0a3e0a1009e209b4099e093a08d608720843081607e707ba078d075e072f070106d306a506770649061b05ed05bf059205630534050604d80474041003ac034802e402b502860258022901fa01cc019d016e0140011200e500b60088005b002e0000) else (0x29212fa484a692111f206902c8126900c803401600a00490230112900c802c01400920460220022900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a004902200228812408a009a204902381168813c092047c7027811c00f5c09e047003e3812408e007c702b812408f5c092047003e3813c0920479e049023801eb813c092047c5026811400b5409a045002e502a813408b8a0490228017140aa049022d5024811400b940aa049022cd024811400b5409a049022d0426f41097d0422340060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203c01c00c00418208102080870410204101ce0810407a0218102080fc0438204101f80e6080fc072021bf02080fc05ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b807e080fc06e02f8203f01d80be080fc0760379c84ce040f204101cce017007801c80d806802800c7901c80a4033e408203900cf902080e40530407202900cdc80e406e029f203901b80a7c81040720378203901b80a7f81dc07e037,0xd3a0d240d0e0cf80cca0c660c020b9e0b3a0ad60a720a440a1609e809b9098b095c092d08ff08d008a208740845081707e907ba078b075d072f070106d306bd06a70691062d05c90565050104d204a304740445041603e803b9038b035d032e030002d202a40276024802320203019f01710143011500e700b8008a005c002e0000)) else (if page < 3 then (0x15606b01d80bc05802b811802ddc0ae053023eb817c0ae053be057029805fb817c0ae053aa8536aa149aa84beaa111aa03500e805c02c01540a4044aa03500b805802a8148088014d502e815408bd40ba055022f502a814c08b6c0ae055029e881c40c2051e2061028804788144092011d10308144093840a2049008f10308144093c40a204d008e10288134023c40c2051026d10268124023840a204d024f1028813c023a2061028813f0814409e011e2061028813e8813c092011c205102781268813c09a011e205102781370814409e04da204f02681269e149a785069c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f023df027811c01fbc0be04f023df027812c01fbc0be04f025e7813c096047be04f025811e9a149a685069a137a684be9a129a68446980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340ba04d022dd026812c08b9604f026812f5813c09a04bb604f026812e92141,0xc6d0c090bdb0bac0b7e0b500b3a0b240b0e0af80a940a300a0109d309a509770948091a08ec08bd088f08610833080507d707a9077b074d071e06f006c2069406660638060a05dc05ae05980582051e04ba045603f203c3039503670339030b02dc02ae02980282026c02560240022a01c6016200fe00cf00a10072004400160000) else (0xb08556c214fb08536c2149b08506c212fb08446c008003081780b80580280082c00e004001840bc05c02c0142c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b8058028008384102061010f081840a2021e10308164043840ba059010e102f81740435f09cf0837c0c205faf03780fc06002f81680ac01eaf03780fc05f02d015809c01edf03f817c09fbe05f02b813ff817c0ae04ffe05f02d813f7c0fe06102fff030817c03fbe06102f813f0817c09e01ffe06102f813f7c0c205f02be102f815c03ffc0c205f02be102f815c09ffc0c205f02de102f816c09fc20dd0308177740fa05d02afd02e815403bba05d02a8137e81740aa04ddd030817409b840ba04d00efd030817409bba06102e8157081740aa01dfa06102e8157081740aa04df2059024806708164092019f206102c8127c81640aa049f206102c8157081640aa049f205902b8127c81840b2057c205902b8127c81640ae055c205902b8156ae137ab84a70817c0b2057ab03580ec05802b814808c016,0xc840c6e0c580c420c2c0c160c000bea0b860b220abe0a5a09f6099209630934090508d708a9089308640800079c076d073e071006e206b306850656062805fa05cb059d056f0541051304e504b604870459042a03fc03cd039f03710342031402e602b8028a025c022e020001d201a401760148011a00ec00be00a8009200640000))) else (if page < 6 then (if page < 5 then (0xbc8526f2141bc84bef2129bc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81d40b2039f207503480e7c81dc0ea039f207703a8167c81dc0ea069f703c81dc06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0afe40ee07301bdd01e807c03a81c80c805401a7a81e40ea055f20750328157d40fa07903af903a81cc0ab710b0dc429f710a6dc4293710a0dc426f71097dc42237004001c40dc06c03401400617007802000e206e03601a00617007802000e206e03601400617007802000e206c0340140061e207103781a7881bc0da069b703b80fc07003781a80cc04efe06f02780bff81bc0ce02fef03881bc05fde071037813f881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04fe206f03580bf881bc0d604fe90348124053d207903480a7c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca049f20710348197c81a40ce049f2071034819ec2157,0xcc00caa0c940c7e0c680c520bee0b8a0b260ac20a5e09fa09cc099e09700942091408e508b70889085b082d07ff079b076c073e070f06e106cb06b5069f06890673065d0647063105cd0569050504a10472044403e003b203840355032602f802ca029c026e0240021201e401b501860158012a00fc00ce00a00072004400160000) else (0xd0058028012208c04400434412208f008e8828412208f910478234023a20910478237bc19e0af047e782bc11e00fcf047821c01f5e08f043803f3c15e08f043d7827c11e087cf048823c01f9e0af048823f3c13e091047d7827c12208f91047821c01f9e091047821ebc12208f043cf824411e0878082040c20418103c8184083020790388106040fa061020c081f40e20618103e81e40830207d03c81c6040fe061020c081fc0f20418103f81f40830207f03e81e6fe171bf8586fe14fbf8526fe141bf84befe111bf03f810007f03d01d80dc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa14dbe8526fa141be84befa129be8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f40fa07502edec2bf7b0a5dec267f607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2155,0xafc0aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072806f906ca069b066c063d060e05df05b005810552053c0526051004fa04e404ce04b8045403f0038c03760360034a0334031e030802f202dc02c6026201fe019a016b0155013f012900fa00cc009e00700042002c00160000)) else (if page < 7 then (0xef057829c11f7e0af053823ebc15608f017f782bc15608faf055829c05f5e0ab053823fe41d20b9054dc02c01520a60520220051d00b005482981480880147402e01600a90520220051d20b90548297a41720a9053f482a414e0a5b9054829c14b6e0af053809ea414e087013db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f84142099010f08304142099a104c8244043c20a104c82478414209d04cd08274132091e1050827c1334209f04c8247841b20a104cec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4132019b90508264033b20b90508266e413209500cec82e4132095a104c8254033720a104c82576417209904bdc8284132097b904c825c12b4209904b8256dc13209700beb82dc1320979904b821c02fae09904b821edc132097043eb827c132097b704f826412f3e09904b821f5413209500acc825410a015d504c825410b3a09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010,0xd940d650d360d070cd80ca90c7a0c4b0bf50b9f0b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f06e90693063d05e70591053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (if page < 8 then (0x3341960c5046f5833419604bdb066832c097d60db066832f3c19a0cb025f5833c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d806483181880880247403601a00c90630220091d00d806803241880880247483641a20c9e9068832418bd20c90638127a41a20c9063eb831c10e047cf063821c08fae0cf063821f5c1920c7043e7832418e087d5062821408b9a0c504281179419a0c5042ea833418a045c9062821408bca0c90628217541920c5022ea832418a085e506a832418b9a0c90628216000c105f02f01600a00204001820bc05c02c0140040c105e82e4083820bf05e8107f81800bf05b02b813c03eff05f827c07ffe0bf057827ffc17e0b704fff82fc16e0afff05f82ec16f7e0bb05b82bffc1820bf04fff830417e0afff06082fc16ffe0c105f82eee415209901cfc82e4152099f906082e4133820b90548266e416e0a904ce082e416e099f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbcc1760b3019f982ec16e0b3ee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbbc15e0a7017d7829c11e02f,0xe320e030dd40da50d760d470d180ce90c930c3d0be70b910b3b0b0c0add0aae0a7f0a500a2109f209c3099409650936090708d808a9087a084b081c07ed07be0767071006e106b2065c062d05fe05cf05a005710542051304e404b504860457042803f903ca039b036c031602c0026a023b020c01b60160010a00b4005e002f0000) else (0x6c835c192099e106c835c133b20d706a8267841be0d906bef03601ae0d206302580adec0de06c035c1a409602b7b03781b00d706302580adee0d7063815fdc1ae0c704bef835c18e097d7069831c12fb80d806a834818809402a7a03701b00d506902500a9e80dc06c035418809402a7a835418a095dd06a831412be60db06a834fcc1ae0d5069ed835c1aa0d3f0070034419c0cc0640143c41a2091028f883841a2051f10708344123e20d10648147c41a20c9048f08344192091f10708344193e20d10668247841a20cd048f883841a20cdd10668324123e20d10668327841a20cd064f8834419e091f1070834419fa20cf0648247c41a20cf064f0834419e0c9d10678334123e20d10678337841a20cf066e8833c19a0c9ee06f034019e0ca063013b781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013b7c19e08f027f7837c19e04fcf063823c09fbe0cf063813f7c19e0c7047f7837c19e0c7cf065823c09fde0cf065823f7c19e0cb047f7837c19e0cbcf065831c11fde0cf065831fb01b80d0066832818808cec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804c,0xe570e280df90dca0d9b0d450cef0c990c6a0c3b0c0c0bdd0b870b310adb0aac0a7d0a4e0a1f09f0099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c061d05ee05bf0590053a04e4048e043803e203b303840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xf10748324153f20f107481a7e41e20e9054f483941920a9f90748394153e20e907282a7e41e20e9072f4839c1920a9f9074839c153e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c03401410007083781b80d80680183841bc0dc06c03401400608003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106e8344143c20dd06c8187841ba0d9068f0837c1a20a1e106f83740c3c00df06d035819c09e02f7f03801be0d606702780bdfe0df067827ffc1be0d704fef835c19e05fff06f835c19ffe0df06d833ffc1be0db06bff83841be05fff070837c13fc20df067817f841be0cf04fff83841be0cfe106f835c0bfc20df06b827ffc1c20df06bf0837c1ae0cfff070837c1b7f80dd06d035019809c02e6e835419a05dfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0e106e836f841ba0db066f083741b60d5f906c8324133c20d904c8167e41c20d904cf08364192099f906c8354133b20d50648267841b20d504cfc83641ae099,0xd4c0d1d0cee0cbf0c900c610c320c030bd40ba50b760b470b180ac10a6a0a1409bd0966090f08b80889085a082b07fc07cd0777072106f206c3069406650636060705d805a9057a054b051c04ed04be048f0460043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x10107e83d41bbfa0fb06e82f7f41f60ed06efe83ec1ea0ddff07d83cc1b7fa0fb07581effc1fa0fb075ff83f41f60f38003e41ec0e806c02e00f1f20e906c81e6020f90748367e41ea0e903cfc83dc1d2079f907b83a41b30107c83dc0f3f00f707903981ac0b603b7f83dc1ae077ff07b835c16ffe0f707382dffc1ee0e706bfb83cc1ae0b7ff07b83cc16ffe0f7079835fe41ee0d705bff83e41ee0b7ff07c83dc1aff00f507903901a80b403a7e83e41ea075fd07c83d41abfa0f907a8397e41ea0f306ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41d80e806802c00e10107883440e3e20e906881c6020f107481c6020f10748347c41da0e9038f883b41d20d1f107783a40e3e20ef0748346020f107783a7c01de0ea073033815c06efe07783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bffc1de0eb057f883bc19e0afff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cff107783ac19ffe0f107783afe01e00e90730390190068e906482a40d3f20e906482a7c41d20a9034f883a4192069,0xd790d490d1a0ceb0cbc0c8d0c5e0c2f0c000ba90b7a0b4a0b1b0aec0abd0a8d0a370a0809d909aa097b094c091d08ee08bf08900861080b07dc07ad077e074f06f806a1064b05f4059d056d053e050e04de04af04800451042203f2039c0346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000)) else (if page < 12 then (0x39a04ce5812b920c8e3831b8e046e283138a044e083037e0bedf80fb720b8dc80e36e0b6db80db6a034d982cb66032d782bb52028d3829b4e026d0828342020cc80632e096cb805b2a094ca805322010c7803b120888003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888083f01f00f007003001010107883841030107883841830107c83c41c30107e83c41c30107e83e41e30107f83c41830107f83c41c30107f83e41e30107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0ef06f82fffc1ee0df05fff83dc1de0bfff07d83bc17ffe0fb077837ffc1f60f706fc001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c8083f41ea0bd,0xffe0fe80fd20fbc0fa60f900f7a0f640f4e0f380f220f0c0ef60ee00eca0eb40e9e0e880e720e5c0e460e300e1a0e040dee0dd80dc20dac0d960d800d6a0d540b5c0964076c071506e506b506850655062505f505c5059505650535050504ae0457040003a9035202fb02a502760247021801e901ba018b013400dd008700300000) else (0x1c20d304c81840a6019f106082640e204100cf083041320610208067fc1e209103f81c4023fa0f104881f40e2011fd07082440fa061008fb83841220770308047c41c20910388184023d20e104881a40c2011f906f82440f205f008f8837c12207102f8047c41ba0910388174023fa0cd04881f409a011f106682440e204d008f083341220610268047c4196091038812c023c20cb0488184096011f906482440f2049008f8832412207102480478418a0910308114023e20c104881c4082011e906082440d2041008f0830412206102080477418209102e8104023e20bf04881c407e011e105f82440c203f008f882bc1220710178047c41320910388064023c20990488184032011cd04c824409a019008e4826412204900c8047041320910208064023e209504881c402a011804201008203fe0feff81fbfa0fcfe81f3f60fafc83e3ee0f6fb81dbea0f4fa81d3e20f0f881c3de0eef781bbd2068f08383c2060ef837bbe05eee8373ba05cec8163ae0d6ea8353a60d2e883439e0cee7813b9a0cc,0xc150bcc0b830b3a0af10aa80a5f0a1609cd0984093b08f208a90860081707ce0785073c06f306aa0661061805cf0586053d04f404ab0462041903d00387033e02f502ac0295027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 15 then (if page < 14 then (0x7602f015d28096f80fc03f7403a015bb01dcf807e7403b1a00d9a00d002cd0088037a011006c401a0058e027003c700b801e3803c00f3803c00f7007801e3802400f3802400f7004801fc0120078a009002ca009002d4012005d00480161c00f0a005e2c703e046efddc6dbd886b1fe05a01f8069f80b403e00d3e016807801a7802d00e0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034b402180d30016804001a5b02d006c034b405700d005d680a801a00a2d0146034b401a008ed0126034b404580d2d006800bff07883840fe071030fd83c41c207b0388187c41c20cf038818409ffa0e106581f40c204bf106683240e204d024f883841820710308107a41c20c10348184083ea0cb05981d4096033f107082bc0e2061017ff830415e07f02080bfc41820af038810405fe20af05081c405e021,0xa5f0a3f0a2a0a0909e809d309be09a90994097309520933091408f308d208b10891087208510831081207f407d307b3079407760761074c0734071c070406ec06bd068e065f0630060105d205a305740545051604f404d204a304740445041603f403d203b0038e036c032302da0291024801ff01b6016d012400db009200490000) else (0x19a08d042e6824411b3a091046c8823410b8e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8a095042e2823410b2a08d042e1028812408a04302121c10bec0e6053ee073029fb03b81cfa81cc067f40da04dfa06d032f10368137e81c40dbc40da065fa06d035f103681afd81ac057bc0ce047ee06f033e9033809fcc0e7d606bf605f02ddf02d812ef816c0a7740b604bfa04101ec101e8076080f4077ec07602bf603b019f6033015fb01f80ef8810406304062011c405201182031014c101880bf101780a7b40db7a03dda00dda03df401bb404b28037680c71006ed015d600df405758096ac057ac05e02b,0x79507730751072f070d06eb06c906a7068506630641061f05fd05db0592057d055c053b051a04f904d804b70496047504540433041203f103d003af038e0379036403430322030102e002bf029e027d025c023b021b01fa01d901b801980177015601360121010c00f800e400d100bd00aa00960083006f005c0049003600210000)) else (if page < 16 then (0x3a41ce0c7f7074839fbc1d20e7e90728317d41d20e5f207503981c80c20517983afcc1cfce0e5fb06d832f6c1a60cbfb06f836f7c1b60cbdd06d832ff417a09dfd06082f70417a09dfd05e82ef0417a0bbbb05982aefc1760abbd05d82cfc4162091f106082c7c41620a9b10548247041620a9f105882bec415e0a9ec05e02c01540a4046768237b417b7a08ded052d28236f414b6208dbd058d88297b41575608dbd055d58296c4157d60bb055f582bc157760af055f282a414b520a5042ef82fc13fbe09f047df827c11f3e097047d0827c12fba09d04ace825411b4209d04aed02e813c09c049022b6c177b609fbb04fed8276ec13b3e09d,0x7ca07a8078607640742072006d706c206ad0698067606540632061005ee05cc05aa0588056605440522050004de04bc049a047804560434041203f003a70392037d03680353033e0329031402ff02ea02d502c002ab02960281025f023d021b01f901d701b501930171014f012d010b00e900c7007e00690054003f002a00150000) else (if page < 17 then (0x2c20ce03701780a004f023003af80fc04001f40f407402e7e83ec13c09c04902280f77c07e02000fa07a0360154079840af054829c1440920450212c00e004001f40c205e02a8140093c80d4064031418408402a8127081520a204c82481140898003841bc0d806682800c171048014006001100700300116007002000c205c02b81540a004fec06e033c19a0c40460133b01b80cd065032411804cb0038010007d030815c0aa0500105801c008003e81840aa0500248083ba07d02ac001e20ee07403400e14c064831410a06c02e01540a004d0067e83e41ea0ea07303081450007f83e81ec0cf05f01fbc81e20ef072030815e0a2ee05f02bc14c08e01768028012208e04400435816806102c8124069fe0fb07903981c80c2051027813809204561028813209204882281134c07403601920c604401b00b8055028013409000cff07d83ac13c09c049022bf81f008003f81e40ec06e03401780b003e01c5801c008003081540a004d0100067fc1e20be05802bc1540a60177f82f81600af05502980de02eff07e83ec13c09c049022be817c0bc05d82c81556007002000c205e02a81400416007002000fe06102c014009e020be05802bc1540a603f81c40dffa0e106e82e813c0920454001c20db06c0340140060a403200f206802b814009e0490044001e20e8070833416007903480a75819c07603701780b0057028013c08c0160074cc0e406a0330190084022a003000fe07d02080f80600208003c41d00e106682c00e1dc0da05f02c015e0a604f027012402e9402a00d00380148098011b80d0066832818804cfb07982cfd41e60b3f5079834fec1ea0f3f707a83cff41da0cded0728337c41da0cdfd07883b7b41d60cdef075832f9c18e0a7f7073829fbc1ce0a7f7077839fa41ce0a7,0x147a141613bf1369130512a2123111ce1178112110bd104c0ff60fa00f2f0ebe0e9b0e510dd30d7d0d260cd00c870c3e0bf50b6b0b150a700a1a0983091208af084c07f607ad074906d80675061f05c8055704e6044f03f80394033d02c00269022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x72c09e04dfc06601f40f206c02a814009a0440208033a01700a904682200517807c02000fa0790340154092038f907883041780a004c81033c1840b005102801240910460228110010f9074033c19a0c906102881320920450123a01b00d0064831010e0488003fc1820bc0578280081dc0ed057829811c02eff07702dc15e0a604700bbe41e20e106682a40e1fe0f906f03601ae0c604b015ba015e0a9052022010e028f9078835419a0c90440122e00f004001f40e206802800c2c00e004001840b80500248104033e20c905002441180880087f83e41e20e8068033c0e1fe0f107083701ae0a004c8183581a27c41dc0ec0680324152070fc07c03c01c20dc06c03401800a00400183fc1c20dc06c03401400608003c41d00d005e81c2800c0040010407c03c0180066900c803c814009204602200238419a0bc05002741290007c83c419a0c905801c3fc1ee0ea072035c1840a2d806b8280132094044021c0317d06601700a004d0250112fa0d403a01700b005502901125206c01e00c005402400653019805c0280134094044e860f20397c030010007903b01d00b004101f00f0070030b8054829811007903881a7f41f40f4076038417807ce805c02a414c0880144001fe0e106e035c1400990307f83e41820be05e02c0140099be03f00fa07903601700aa041a603300d805c02681240880118003f41c20d80668324140060ff070837c17409c049022b1816e0a604c8238110087e806102e015e0a905102481140880147402e01600a9052021c051a00cf057824411808800874036019e0cd064822010a048ff07d83cc13c09c049022b7817c0a004f825811dfe0de05b828013e08e043de418009004001400820380100044011fa0e106f03601a00a003070030010006102e01600a004101e00e0060020a0030010004101f00e00418c0a604b0238110087f1070828012208c044004320120068030815409a0490180080022008a403200d00570280124088008e106e835417409e049022be41ec0f40788360170078,0x17471724169a165115e0158a15001476142013c91380132a12e1127e122811d2116e10fd10a710510fee0fd60f800ef60ea00e560df20d8e0d450cee0c980c350bde0b7a0b230acc0aa70a1009ba0964091b08b7085407f0078c072806d2067c05ff05a9055304f0049a045103fb037d03270290023901f0019a011000ac00560000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x10007f83041780b70580280133d302b8157d01d80e807283101490007e83e81aa0d304a81f3fc1600af055029811c02eff06c035c1a40c604b015bfc1fa0f4076037017807cd70648280132094044021c031fc0c004001fc0f206e02f010407c03c01c00dc061b00b7050026412808800c7e83ec1cc0e4061028813c09c049022bf815c08003f81d80dc05e01f00c005e02a01374035c1a00cf0648264110048d7068033c1920c404c82200917e07f02000fe07903701780820379482b80dc03e01800bc04c00eaa03500e805c02c01540120058003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f3a01aa0d00648318110048ff07e83c41aa0bc04f027012408a03e7f83f41e80f105e027813809204501f3841be0b402b01380697b03901a80cc064021008aea07203501980c80420115bc0e406a0330190084022a281c80d406603201080450903901a80cc064021008af20e403a01b00d00650220092fa06c01e00c00540240065040d803c01800a804800c9482700b803c010007402800cb082700b803c010007402800c88821808c02600b003801000797821808c02600b003801000788821008802400a0030010005a0821008802400a0030010005ba45a7051027804401eba05a7051008aaa022810800a0025540450218014006e8471707503980d4066cc463905d00eb3018dc17403ac7060f05a00d31b1834168034d14661061010b44197c184042d660d602b6ee36283680b5b6c1b405adb46b3d6468bcc0639cbc637c1c5d3c185d1de06d03601ae0d4063030812c09202b014bc01c007f03881b00c205c02c014009e030bd04e81000692e05701b806e03001780a801df00f007583a41900689702b80fe04f01b80c005e02a0077c03c010007903a01c40d806802c0140070030,0x14a91445142213d91382132c12d61280121d1179112310a6100f0fac0f490ed80e740e100d850d2e0cd80c5b0bde0b950b3e0ae70a900a3909e2097e092708d0086c080807a4074006dc0678062c05fa05bb057c053004fe04cc049a04680436040403df03ad03880370035803400328031002f8026e01e401b50151010800970000) else (0x1d00d706803241320880438123a01b00cd06483081600a204902441140880240043e018008003c81d00d005802080f00700300106702d015c08f01a003e800c0040010407c03001580830015c080037010407c03801800bc04c0200075801c008003081700b004f0106802f41400910440043f41f60ef07303901840bb0517f03e010007f03c81b80d005e02c00f8070037ff07e83c419e0910387f03d81800b805b82b814c09e04b00f806dae0d505c02dc13209404400635c19e0a604b0244110087ff07e83e41e80ec05e027813809204501f2c00e004001fc0f206102b8134041aa0c90520264118088042f4035c1aa0d0064822010e048c7813c05f4c0a0033018008002e014009a04402080e00414c06601700a004d02200c6820e004001e40c20550280134041c00c004001e40c2055028013408203e01c0083fc1e20ec0740340160070fd07983b01b80d505e01f00f76007002000c205e02c0134041fc0c004001fc0f206e02f01040700370107b03781ae0c904c821c0ade20cf05802bc1540a604880baf20e004001e40c2057028013c041838b4e0a204f008803dfc0f807303781b00d706302d812c07602b7f83c417c0b005782a811c02efa07703b01d60ca0556d83601ae0d5067831812c056ff07e83c41a00cf05801c3fc1fa0f106802c015e070c605b82bc12c091044021e980cc03601840aa05002681100198c0b7054826411c088043fe835c1aa0d305e82781380920455e01f008003c81a00c205701c00dfa01b00cf06482441100870245801c008003c81840ae0500278082c00e004001e40c205502801340419e0c906102c01440a004902441140880086c03541840a2050027c132092048823c1140188003fc1fa0f406a82e813c09c04902280f9dc0bd05782980fe04101ff883a41a20b005782a814c08e0177f83f41f60e6072030814540060018408203e01e00e0061fe0f907b83a81c80c20515f81fc08003f81d80bc04f01b80bfe01ea0e90730320150079014eb82e014009904a0220031bc0be050027c132091043e2029012808c0440217b81600af053023811a02eff07903c41de0e4061028a000ff07883b01ce0b005481c2fc0fe04001fc0ec05e027810405ffc0ee06002d81600af053027811c03e0176b83241700b70500264110018,0x1a4119de193a18a3185a17f6175f16fb16b2164f15b8156f14e51482142c13a2133112db1278125511bd116610f5105e10080fa50f410eb70e610dfe0d8d0d410cb70c540c0b0ba80b520afc0aa60a3509df096f08fe089b082a07b9072f0698060d05b7054704f1048d043703c60363030d02b7026e021801c2015e00ed00630000)) else (if page < 21 then (0xff07e83d81dc0de05f01fa800c003c818408203c01b80c005fdc0de067833418c08e0275c01e007d03881a00c20500186c03141700a004c82140317007802000e206e0340143801980c003c81840aa05002681240820380107c03801a80c805c028013209404401600311004801400400110070023cc17c0b805b829812c036cc60c2fc07603801a80d0066831013808c02e0132701320800380120030010bf03f810007f03b018409e03e017df81fc08003f81d80bc04f01f00bf3c18c0b70578264110087ff07c83c41d00d805c02dc0f1a00cd058024411c0880085001800bf04001040780300178083e81bc0dc06d8348195f00c005b02a0073e20cd0500244110010bd03fc13c09c04902280fc07b03901a80b403af406e03601aa0c404c82140a9d00d506683241320910440123a01aa0cf06482881320920488228110048f207883b41cc0c20517c835c17c0b805b8298132036bf03f810007f03701780ae04101bec03401840b8058028814009904902441140180087f836817e0b704f027012408af10708308144099049024411808a0087603841a00cd06202300ba04cbc03e010007903a015c0aa03801bc001fe0e106f83681820b004e026412408a0207e83c41d00e106802c00e1e20ee074034015e0a604701c005dda0d50648264110085be83e010007903b01d00b0038c720c202d0108075e20e806b833c1920990440123601aa0d206202500fa07903af883a01b00cf064822010e048f107603a019e0c905781c35c1920b7054828013208800c53019805f02e014009e04d0238113e01aa0c906002801320910440214070018ff07883b01a00cf06082c00e12905b01d807c03801b809802daa0a404c8230110085022c001fe0fd07b03b81cc0e406f030814407efe06002000fe079037018409e04101c00dc0414c06601f40c204f0268110019fe0f107603841a00b005781c2fc0fe04001fc0f206e02f015c07dfc0b4057010407e034fe05a010407e034017cb815c04101b80c005e02a014803a980cc036017009e04d0220032fc0fe04001fc0f206e02b813c0820378003fc1b40c105e02c01380990490228081fe0da06082fc1380920457f03bc18008003f81d80bc04101c00bc041fe0ec075833c19a0aa04f027012408a,0x19ec1996192518cf186b181517be1727169d164615f015d8154e14f81487141613c0135d13071296124d121111c8113010cd106a0fe00f970f340ec30e1f0dbc0d3f0cdc0c6b0bd30b7d0b0d0ac40a600a2109be095b08f808a2083f07ce074406e1067d0627059c050504a1043e03cd0384033b02ca026601e8015d0107007d0000) else (0x10007883b81d80c905801c3d81b00c205f02e016e0a2050026412c09204500d8031d00d706803341920c2051026412408a0244041e20de067831811c0710277e837419a0ba04f02481159e0cd0580280122088043ea8334148099046022010b8dc18409d02d01080759e0c20580288140092048823c1140880087f83f41dc0e106782dc13c09c04902280fdc0c0fa07903a81a80cdec0b805b82c813e09904780db401840af05102801240910450220021980c803601a00b80580280134092011002c4012005002480c005e011006001e000c105f02e0140040f807802e410007903a01c40d806802c01400830007e83d01b80a0048823811007c008520190068030815c0a0049004001e5c0ae038813c07c03001780a8023a00af0500244118088043fc836018209904b02441100188801840a004f02080c005e0110060022bf82d00695502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003ce807083241880990488220091f20f106803241880990440122aa022809202900500271c169c1680a204f00d004401e97044015c09002800f806002f013008002200ea603300fa06c02d814009e04d0064001fe0fd07883a01a00cf0584001fe0ee06f02f80f207701bf002400fa07903081600a004d0180080022008aa814806402280d0058028013c09a04900880280116007001f40f206102c014009a020a403200d005702a814009e04d024f302d81680ae0538218069880b104a022010bc20d5066832418c0990440122aa04a015008a03400e005e0290050022000f1076038419e0af0387c83241840bd05c02a414409204500a3fc1f20c105c02c014009f0204001820be05c02c00c2021008f0303901c40de064027df01f808003e81d00d805b01e6f02f814e0a004f821f601840b8053828814009904b02481140188003841bc0d506802800c1550220090045014009e0300100044014008b805802a414808f04380a2000fd07d03b01c00cc05d81f00c30007883b01ce0d005801c2fc0fe03f81e80f206e02080deaa02280520190050027e41e40ea07483081520a2aa80a9053822805e0270055f81fc07f03d01b80c204f02080dfc81e20ea07483081520a2ff07082f814009f04b023803da00b0048823011002f007801fbc16c0a7051023c10c026,0x1a8d1a36198518fb1897184117eb1795174916bf163515e915861509147f140e13c4132d12af123e11cd11771114109610710fd70f400edd0e7a0e2e0dc80d300cbf0c5b0bf70b600ab90a4809d70981094508e20862080b078e072b06c7067b061705ce054404ed0460040a0399034202de0292023c01e30172011c00b900560000))) else (if page < 24 then (if page < 23 then (0x2c00e004001840b605802800838419a0b0050024411c088e006001f40c205802a81400820380180083541700a004c8258110018d8060826412c0940440063f41f40f406a833417807cff07d03b01d60ca057c001fe0fd07c83981b80c205e02880f9880c20548288132094049023011408588024009e04d0180080022008a003000fa07902080c00400198003fc1fa0fa079833c17c0bc05d81f80f9700af05482901100870147f83b81600af05502a410e04101f80dffc1fa0e106e82fc15e09e049022a900c803401540a00490230023e41920c205782a41440990490228051fe0fb07a83981c80c205102781380920456a83341520940440216200900278134060020008801ff41e40ed07303081451004801b4060020008803801155016e09904b8228014006a0030008203801b80c005e02b0104001fa0fa076037008203d8003fc1f40f606f02bc0fd4006001f40f204101c00c0041b00b804c825811005500a8016900c803c81a00aa050024804400b9e0c906102dc14c0a204c824811c08a043ff83b81760b0057823805ddc0be05e82bc11c02eff07e83841bc0d806803340c17807c02000fe07903a01a00ae055bc03e010007d03c81d80ae05501c5301e00cc03e818409a044008d54088024011404f02480c0040011005554045012402200a004c001fa0fa07c83981b80c205e02880f9dc0ed05f02bc11c02ea0838010006102f01540a0020a603c019807d030814009a0440067403081700a905102801240910450220050010fd06a828013a09904670035419a0c0054828413c0880428083a01840a9053029014409204882280511004801340920300100044011aa0c90588250110085f605f02e016e0a904c821c06d4c06601b00b80500268124018005fd07d03d01b80a503e500180080030810407c03c008c4012006102481040600110060023d81bc0d706a831812c056ff07883b01c20af04881c2e00f004001fc0e2068030813fa01840bd05b82a41440920450220051f40ee075832817be20c906102e01520a40510248114028bf03f810007f03b01c40c204f01f7c03c010007903b01c40d806802c0140070030fe07802000fe07603881b00c204f01f00c2000ff06082f015e0990207403601ae0d506803241840a204c8248114048,0x1a0e19aa195418ca1874181e17c8177f17011684162015bc153114db145e13ee138a130d1283123a11d6118d112910d0105f10080fb10f4d0eea0e790def0d990d500ced0c7c0c0b0ba70b270adb0a5d0a1409b0093f08a8085f07e20765070106b8065505e4059b053704c60470041a03b6033902fd0280020f017800ee00970000) else (0xf806002000fe07903401600820370107f836817e0b704e0248115fe0e705f02bc11c0870175c01e008003881a00c204d0185f82dc08203fcd06482c01400910440042e00f003f81c40d806102780c3f41c20d0066831011804c880184092041018004401c00c0044401a00b00500230110050018008002200c0044401200610268104060011004554045012403200a004d540a082a011406802800e005202000880300155502500a804501a0082030014809003200ab803c0100071034013c05e011b803a41920a904001c409a011b803a41920a904001c40d80500187403841b00cd064822010a048cd06483081520a204a0248114085aa812805402280d003801b80c005200a0046c02e014009904a021c031920b0048823811808803881840a30007e83e41d80ea07303901780bb04381f25208402681240480140040017f41f20f107403601aa0b803c7903c41de0e4067821e000f107603a019e0b003870030014209c048023c041f20f1070832418c0880247403601a00c905802a41220880438120050010b803c0100071036014009e02fe806c03341920c60440123e41ae0b704c8250110018fd07d83e41d20a904f027010fb00d505c026412c08800c0056220f006002000e2068030814008203e008d701c40a004f01f00c005e0260100044018008a403200d006102a8140092011002f403841b00cf064822010e048f107403601aa0cd064821c091d80e106a834019a0c4046013220090026812406002f008801e220b704c825c10c057024809801c008003de01f008003c81a00ae04901c00deaa044012008a02780c00400110060028011f00c804001e40e806802c014009204401c0022a010806802200e006002900a0030010005c0054024010006802801040700300148080022008e106f833c17409c049022a800c003e81840820380180083c01d40e606702c015e0aa05302380dc02ef0066030010007d030814009a04402080e00600200067402bc1520a0048822010e028008578280132091046021c0212805401a006e030014809001111060020008203e01c0083601aa0cf066832418c0880247f83e41b00d7067831812c056f907983601ae0d506302580add60cf066832411808502652019006802c0140092044003d801c008003c81840ae04f01000474019a0b0050024410e010a403200d00580268124022005,0x1b081a8b1a3519df197b194c18f61892183c17cb173316cf168315e9155c14f81494142313c0135012c3126d11fd1172110e10ab1062100b0fb50f5f0ec80e640e0e0db80d550cf20c670bd00b5f0afc0a990a3609d2094708d6084907b207280684062e05ca0540048f041f03c90365030e02ab024801e5018f012b00ba00640000)) else (if page < 25 then (0xc804801a00b005502681240600200088023b816e0b005782a814c07f02080fe000f107603a01c20cf05802bfe018008003f81e40e806802c015c08203c01800bc0410007f83841b80d005d02801380920450182900c803c81a00aa04d02480440110007f83f41dc0de05f027813809204501fbe01e008003e81e40e206802c01540a00380187c03c010007f03e81e40e206802b815406002fff07883a01c20d005802bc0e17c07e01f40f20550268106e008003881b80d004d0180046000ff07e838419a0bc04f027012408a03e7f83f41c20de06c0354140060a403200d005802a81340920110047e83c41c20d806682800c1fe0f107083781b00c90500183a01b00d70648310110048023f0833c1840b0051028012409104502200210007f83d81dc0de057810407e037a0030010004101b80bc040019fd076033c19a0c404601840ba04cf8078030010007903a01c40d0058028010407c0380185c01e008003881b809a030008c001fe0fa07b03b81c20af04e024811407ea003000fa07102080f8070030ff070830416e0990206402400f206802b814009e04901800bc02200c004524120050018004401c00c0045f01f80e106e83340fa0790360154083fe0f1070836019e0a00305c01e008003881a009a030008ec02e013209404401040420118003fc1c20d80678324140060c004001c40dc06c034014008203e01c00c0041fe0fd070833c19a0a00307e83841ba0ba050826412408acf06482dc15e099044021fc01800ae04001c40dc05002080f805e0260107e83d40f2075a0030010004101e00dc060020ff06782f815e0a604380ba000ff07e83d01d80e607203081780a203e54029c144087014809ffc1fa0f107402bc0e1fa0dd0308177c01c008003881a00c205802a8134060020ff07c83d01d00d805c01e2e00f003c81c40d80610248104061b00d0064831012e0880438122000ee06082f81700b0057828011c02efd07083041700b005001031c16c0ae053828804d7007802000e206802800f4061aa0c90548264118088042f80240100071028013c09a02f0100046000ff07e83b01cc0e406a83081780a203e50018007d030810407c0300106702fc14e08f045021801d4806401a00c205502681240114006002f410004101f00c00417807c02000f2068030815c082037f8060024010007903a01a00b005002080e00400110047483501900c506102100aa049,0x1b8c1b021a921a2e197d18f2188117f6175f16c81665160e15aa151f14bc144b13f51392132f12a5123411d0116010af104b0fc00f5c0f130e6f0e0b0d8d0d370cd30c700c0c0b750b1f0abc0a6609cf09a0093c08e6085b081207c9079a071006ba064905e60568051204c90465040f0392030702a3024d01e90185011400630000) else (if page < 26 then (0x1c00cc04001e40e206102a8134088020008ff83d81b00d7067832412c056d406401e40c2059a083f015c07d03c81700aa04101f00c005e0260076401a00b0055026812406002000880380117e07f02000fe07602b813c08202ff806002000fe07903a01600ae04101e00e006002fcf05b82a4132088043811c01f7104e015409a04100e805002310067823c10e0300100044018008f006002b810007f038814008202f0130083841b80d8068027c13208f0307883b01d00cf05781c00a3e009004001fc0e204d01800bc040011003c4012007102680c00400110076c03401920b8054824811408804201a4090028fc06601f40f20550268124082011fc07802000fa07903881a00aa04d0208047f019007d03c81a00aa04d0248104022008e106f835c17409c049022b2012006802c01340920300100044010005bc03e010007f03c81d00d0057024f8030010007103701a00a004101f00e0041e00c004001fc0fa071034010406002f0104401c20a104c81340920300088023c81d40e906483081520a2b882400a0030010004401c00cafc5550495bc0b403a00f00700155f02d00e803c01c00552c0b403a00f00700154702d00e803c01c00545c0b403a00f00700150f02d00e803c01c0057203501980c805a02100e804401e00e002a900c805a01d00d0050025011007803800a0025501a80b403a01700ac04401e00e002bf81f40f6066032010804401e00e002a2c09602b007803001700345812c05601b0078030017aa80ee05f02bc11408902780b802200f0057f834015e0a004b82441100870175f02980fc06602000fa06c02d814009a03c0067f83841b00d50668324140060fc07c037410007d03c81b00d005502481040712805401a009203801800a400b0007e83e41aa0cd05e01f33c1920af0530258110087bd83780fc05f02d015809c01eff07e83e41aa0b805b82640f1f20d705c02dc1400990440063fc1f20c105c02bc140040b0050024411c0880428042820e004001840bc0580280083f41e20c105f02c0132040a003000f206102080f006e02fe006002000fa06102c014009a04101c00c00410007f83f41ec0ee07303901840be05101fafc0fe04001fc0fa07603a81780ba03eed07402c01520a604400a3fc1820bc05c02c0140040f007003541900b00520280132091046022010a0500087f82c015e0a905002441100870170043fc1fa0e106f82f412408a,0x1b8d1b031aa01a6419bf193518c4182017bd175916e8165e15fb15a5151b14b7142013b01326129c124611bc114b10c110370fc60f700f0c0ee70e9d0e530e090dbf0d750d2b0ca20c0b0b8e0b120abb0a6409d7096708cf086c07d50771071a06c4066005fd059a054404ee048a043403d0033902ae023001da018400d300560000) else (0x7e03800fa07903881840aa041008f0035012008003a01840b805802a81400600200088016920ce03701780a004f023003a220cc04201700aa04d0248050022008002c001fa0f107203701a00c205e02c014407c0384401c20a104c81400600110060022200f1070826411008502800c00400110060023e018007d03c81d00d004902080c0040019d505c026412c08802080840235408003f41f40ec070835017807902a81340920148003f41e20e106c03341400608003e81ec0de06b02f80c205f027ea03200fa07903401600aa04d0248050022008aa8149048022809e049018008002200acc06401f40d005802a81340920110044001fa0f1070837819a0a00304001fe0fd07703981c80de06102f814407e8003b01c20db068033413208c0300132000e106f03701a00990307802b8120080038814009e02f0130080023ce0c905c02dc152088014780240100071034014009e02f0100044011e00c804802000e206802c012408802f008801fe018009004001e40e806802c014009204100c8047b01c20db067833411804cff06b82f81700b7054826410e036f705b81e40efd20d6067032018e0c2024f3035819c0c806383080939009003c81a00aa05002480c0040011002fe035010807d03c81700b0055022010402800c0040017f81e008003f81d80e206e02f013407c030008e002b810007f0388104070030017809804000ee106482a4132091047022010b4d0780300120080038813408203801780800230007f83d81d20de067832417c0a904f027010a07ea6032418a08503881700aa04d008f8030015c08003f81c40d004101800bc04000ebf03f810007f03c81c40bc05701f00bf841b40ba050826412408ae906482a41200800388134060020008803bc01800ae04001c40dc06802080f806002f010003ae20c005702000dc04101f00c005e0200076002b810006e036810407c030017808001d9c0ae04f024011e08a008ff03e01cc0d605f02e016e0af04c821c0ec03688031816e0af04c822010e050018008002200c8802bc12008f043814006002000880338018008003e81840bc05802a810407c030010440120050018008002200c003f0033018007903081540a004d02080e0040005b003fc1fa0ec07002f010007903a81840b00550280082980d5066029013208c04402140d805c0280134019f80f004001f40e807103401700a003c0187f03c010007f03c81c40dc068030815c0a003ec803401600a004902200c00400110070030010007e406a03301900c5061013409361078030012008003881a00a00410178080023fe0fd07b03b81bc0b702f810407ffe0df030817eaa032012008a04301a00b0050024811006002f01000440156106002b810004101f00c005e026010003a8012e06002b810004101f00c005e026010003be018008003e81e40d005502080c0040019,0x209720271f761f121e871def1d7e1ce61c5c1bf91b541af01a7f19e8196818eb188717fc177e1727169d164715bd15261482142c13bc138d133712e1125711a6110f107810150f7d0ed80e670dd00d520cfc0c720bce0b430ab90a6309cc093408b6081f07bb0724067205cd054304ac040803a5030d029d026e01ad0122008a0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0xff077035c19e0cd063023809d7807c02000f207302c0154070037f8078030010007903881a00ae055028010407c0370187883841840c0051026412408a042820009a04902080f006e02000880230012007d03c81400820380100044018007a082b807c03001780a804c00ec004802000a004902080f006e0200088017841800a104c820009a04902080f006e0110047f83c41c20cf066831811c04ef806002000fe07903a016008203c01b80c3fc1e20e106682bc0e10007083701b00d004c8104042011a403200ae055028013c09204400467027812008f043013c02355019009004501a00aa050027812406002000880280100078003fc1c20d8066827c132060ee075837819e0c60470138097fe0fd078838419e0b00387f83c41c20cd05802bc0e1900ae04801e40dc06802b813c09202f01300440112f048014006001100700300111106002b810004101f00dc06002f013008001dfa0f107703a01c20b00386002b8120080028010407c038017809802200e006002300120080026812408203e01c0080022008e10600284132080026812408203e01c00440117906402400d00580280124040011004001f0016c08003f81e4082037013008002dfe0f106f034019e0c6047013a6c0b603f81e4082037013005a920c0040010407803701800832010c06802a813c09202600b004401c008003fd03dc1e60be05e02ec155c20d904c81580a9f80f806e82000fa07903881a00aa04902080e3fc1e20e106e03601ae0d00307c030010007f03c81d00d004101e00dc0617007802000e206c02780bc0237e07f01fc0fa07903701980c804202080dc04401e00e002ae20f804001e40d005702480e006f4907c02000f206802b8124070037b8050026412c08803c81640937f078030010007103701a00820370180082f00f804001e40d005702a80e006ffe0fd07083701a00cf04c8182f00f806002000fe07903401540820370104001e20ee0760384122070f1070834019a09904882381118e418407f03e81ec085f20f1074033c192099044021c091e00e004001fc0e206803081540a004f0107c839c1700b705482200514907802000e2068024808002200e0044400da050018008002200e004584180090040014008203e01000440116007001fc0fa06102b8140092020d805b82a413208702080840234c078033018a07d030814009a00c002dc418007d030810407c03001078030010007f03881b00a004101e00c005e020a083c010007103701b00a0030e0064024010006803081700b00500248080022008003d5407803b01c00cd064024010a08003881a00c205802a81240820110050023c419e0cd0500244110087,0x1e781e151da41cf31c0e1b841b201a9619ff199c191218c9185817e7179116d0166c160915b3155d14b9145513bd136712b6122c1195110a108d102a0fc60f620ecb0e750e390da20d3f0cb50c510b920b210ab00a4d09c2095108ee0863080c07a9075d06ed0663060d058f052b04ad043c03d9035b02f7026001fc014b00560000) else (0x8003f41e80ec05e01840ba04daa8091047822809e00f00570033010006c03081540a004d024808000be00e004001fc0e206803081600a004f0107a03701b60d706a8264128054e006603000f206102a814009a0440208067801980c804001c40d006102e01600a004f02681240880300065801c0080030816c0b0055028013ee20e004001e40c2057028013c041c00c005702000fe06e03081600a004f02080c005e0200077e83b01a00cf06682e813c09c049023011404ce006602000f206c03081540a004d0100017c01c008003c81c40dc06102a8134060020f106783081440a004902441140880087003300fa0790308134092020002d302800cc06001840b8050026811008203e01c00329812e06602b80dc05c028013408803e01800bc01c00cb8830010004101e00e006e02ff1070828012208e0440043c01c00cc06402c015e0a004882301100500087c033010007d03c81a00b0055028013409203700670032010007d03401840aa0500248110040007a4830010004101f00e0041e20cf0578244118088008700320100068030815409a049022008000ff00d404001f40f206802e01600aa04d02480e00297906002b80f2061027810407c037017809bc41d80cd05e02c015e0a70520244110010a083e010007903a01a00b00378003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301940c80638310056f106682c012208e0440042900c804401a00b00500248110084028011006002000a00270030010007d03081540a004902080f8060020bf03f810007f03701840ae04101bfc035010007903a01a00b805802a8110070014f806002000f207402c015c08203c01b80c005f9a0c9058024411c08800878030015c080038814009e04101f00bc04c0209702b80e206b01f00c005e0268003c41dc0ec06802c015c08003f81c40d805002080bc04c00ea0030010004101e00e006e02fa403541900a404c823011008503401600a0049003f8030010007d038814009e04101c00dc05fc20cd05482641220880084001e20e106c035c19e0a003053419c05e028013c0940460075c01e00ef04001c409e04d0180046000ff07083701b00b6050026412e092043018002dfe0f107083701a00cf04c8182980cc03e81540a004d02480338019808003601840b6050027813404000cff07e83d01e20e607203081780a203e5301c20dd06a83300d80500268110019c00cc06002000c20550268124082037008fc83c01d00e0066832414e09904902401140880420140091c00c003e81e40c205502801040700300105c01e008003e81c40d00610180046f00f804001e40e806802c00dffc1fa0eb06783341554106401a00b005002480c0040011006001fb01aa0d006682300ba04c024811400b610780300100071034014008203701800835c19e0a604c8238110087ec06e033c19a08c026012408a005,0x21b4215020f7206d1fe31f801ef61e2b1dba1d491c8b1bf41b6a1ae01a6319f3194e189c183817e2174b16a7161015b9156314d9143513aa132012bc10c4106e0faf0f180ea70e100d790d230c8c0c280b5c0af80a5309c90973090f08ab083a0795073206ce064405c7054904bf04010377030602a2025901ce015100c600700000)) else (if page < 30 then (0x77033c1600af055029810e02ed005a02c014008804280d0021a80b404e025412408402a8017e019006102c8157f01c00d406803341880bd04e01840aa04cfc07603801a80cf066831013809104601840aa04c8003fc1ec0f0073037819c0be05701f80ddf60f0077839819c0ae0377f83e81820bc05d82c8155e00e906482a41200800388134040011003c001fa0fa07c83b81cc0cf06683081780a505101f00d5c009004001840aa050026812406002000880238019008003401840aa04d024808000f5501e00900450220100071034018409a04802100a00440200088028009e00ce04001fc0e2068030814009e0460077f83f41820be05c02c0141d00b805a02a41440a004902281100340140042aa035011408403a01700b005502480900280110055c0280132096044015402a005a4032016806802c01540a00340088017e41d00e406a02d014e09904402100aa04801a5a0218108034b805782a4140099048821c050010b0050024411008703881840a2010b504c80a2000e106e03601ae0d5062028012e0940300153ec15c0ab0454001e20e106a83341400990305802000fd07a03b01c00bc04001840b0050026808320120058028013c0920440100044010007e0064024010006803081700b00500248080022007f607502e016e0ae055828812c08a01b53025811c088043813c092047e006402000d006102b815409e04d024c001c20d506803341400990304001e20e806802c00fa06df1074033c19a0b005781c3801980c805702000fa06803081600a004f026812408803e01800bc04c00cb802000fe07d03881a00a0030017c001c20de06d834019a09903057024009e04d01f00c005e02a013008002390090034016009a0490180080022005f807802000fa07903881b80d005802a80dc061c009004001e40c20550280134060020008801ef80e106e835410007d03a01b00790007083781b60d80680334141d40bf05702ac14408acc045021c0aa049022d540b8832012008a03401540a0049018008002200af807803a41cc0c805e02cc1600ae052028811808a0346682c0140091047022002148088032012006802c0140092020008801ec00e006f82000fe06102c0140041cc0c205b02b81520a70510278138092045021800f7807c02000f206802e81600aa04501bf8038010007d03881a00c205802a8140060020e905481c40d310048014009e0300088030010007aa80e0066024011408003601840b80580280134060020008802ba01b00cf06683241100870245241e009004001c40d00500100044011e009004001c40d805002780bc02200c0045540a68228108044012005001800a00453019805c027813408803d,0x1eab1e481de51d821d461cbc1c181b8d1b371ae11a5719a5190e189117a9171f16c91632158b152814aa141313e41374130412e2124a121b11b7111210880fe40f670f040e870e230dcc0d760c840c130baf0b250aa80a11097a090908a5085c0813076c06bb066505da056904c5044703b003810310024201df016100d700570000) else (0x10007e83e81d80ea07303701aa0c205e028a000ff07e83e41e20e807203081780b005482880f80708003f41f00ec07203701a80bc05a01f00e90007e83e01a80b405482940f807903081765c0ae03f813c06e02f0130046bf044012008702800bc04000a0045540880240114050017808002200a00470032010006803081600ae0500278124040008a403200d0058028012408c005d706a82e0132088043806002bcc0e406b833c19a0cb05c02dc14c096044021c0ac036e406a034019a0c805a029412a08702a8130093ee0e6072033c19a0cb05f029413c09c043ea834019a0ca0528133c41920b0050024411c08c0446a02d00fa07903aea03300fa06102eea02d014409e04e025410e0848003f41d80e607203541840bc051027813809204501f3c01820a904c80a38019808003e81b00c205802801340880200065802bc1540a604701fc0e206ffd07683981ae0d50698308145fa0d506783341920a50265f02c015e0aa05301c40de04f0177f82d01600aa053023806802ee806c033c1920c404401232010806802b81400920440120050018008002ff83841b00d506082f01700b0050027012408a03070835419e0cd0620294099f00f007483981aa0c804c823011008503472835413208c0440216e8028813c09c0115a604e0072e8028813c02200f74835819c0c8061029812c08e044021c09371043013c09202600b004400f0007f83841b00d505d028013c09c04902280c18c0af0548258122088043fe835414009d04c8246f00ff07c03dc1ae0b404001e40d005800cde01f00b605a02000f206802b8124082034b405802801220880438138098034b805b82c015208d044021c0515f822009004381400920300105802980e006602000d806102e014009a04901000300137a0b805802a4140091044021c050010b805802a4140097048822010e0280087803801980c8058028012208804281400217c09703f015c08003f81f40aa03c01800bc04c0250074001fe0f707203781ae0c205f02bc14409e04e024811407ec40520274132088042c001fa0f806e03501780b405482940f8079d806a02e01680a004e026412c0880425201ac0ce066032016806802a8140069a80b404e025412408a0420157c019c08003881b80d005e028013c08c00ef806402d00e206901a5301ba0cc03601540a004d002dc02c015208f046821c0519006802c01400920440120050022005b0050027412208e04400439c1520a70510248114084f0070033016808003881a00c205802a80d0060020,0x1cd91c4e1b9c1b111a861a2219af192f1898183417d11720168915ff15b61553151714db147813c6138a12f31290122d11d71167110410ae10170f730f1d0e930e4a0e0b0de60da70d1d0cb90c210bcb0b820af70a6c09fc0999093308810804078706fd064b058c054304b8043b03bd035a02d00287022301cd015000fa00a40000))) else (if page < 33 then (if page < 32 then (0x1fa0fa05f02ec1640affc07c03b01c20d406803341900c005a026411808003c81b00d004c024810407803801a00c0022008003fc83c41520a605202641110007f83f41c20dc06802f413209204501832012006802a814009e0490180044018008003fe83841a00cd04a82140997c07e02d00f20550268104069f00c004802000f206802b814009204101c00dc04001100444410c04f024809802c011004001f2013209004201a009a0490148064022005f107082641220880428042000ff07c83c41d00e106a82e01520a204c81e00e0034ff07883a01c20cf0387b03781b00c605a02580ac034f107082d01520780380130069fa0f107083241520708803c41c20d1048021c0920300100044011e20e106c03541680a90440218090034d505a02a41320880430130069800b604001fc0f204101e00e006e030013005bc41c20c004c82140fa07902681240820380180080022008ff07882c015e0aa053010407e037f1077837c18008003f81e409e04101e00e006e0308003f41e80ec07303901b80c2051027812408a03e60024010006102681040780380180044011f20f407883841b00a904c81e3fc1e20ec0708324152070f107083601ae0c9054822010e048fd07883841b00d506802800c16808701a0013f016804101e80d3c41c20d806483101520880245041fc08003f81e40dc05e02080df601aa0c205c02a41440a004c822810c018ce05802a814c08e03f81c40dffe0fd07883841b00d5050027010e07c0305a02c015e0aa05302380fc0340174001fa0fa06e02940f9f80cc06002d012008003881040700340180080022008cf05802bc1540a604701bc05d6c0b40490218068029013c4015e08f04381400600110060022d816804101c80a6d012408a01a00a4022009ff07083601aa0c105c02c01400920450180081e20e106c032418c0a90440122d010e029012e60320168099048021c0d005802480d0052019008e402400b0050027812408803000880300100078802400a004f0178044018008ae04801b80a003e017809802200e0060023f019008003e81d00d005802a813409203c00880230415209904402000519009003401600aa04d02480c002200e0047883841680a00440218068010cc06402d00fa06802c015406801100452019006802c013c092011004001f0415209903080a2bf03c41c20c2051026412408c0450043c41d80e106a833418808c0267003041520990145a029013208c04402140a804501a4001fe0ee06f02f816e07e03c81de000fd07603a81cc0e406e03601aa0c205e0288128054,0x1d551d0c1bbf1b691ade1a4719f1198d18cf185e17d4177e16cc1683162015bd157414e9146c1409137212b4124411a010fb1071100e0fb80f480ee50eb60e7a0e170da60d1c0cb90c2f0bbf0b750ac40a610a0b099a095e09080871080e07df073b06a4064005b6051204c9043f03dc035f02ee02b2023201cf0193012300b20000) else (0x3c41c20c105f02f01700a0ce057025c11e08602780bfb019e0cd065032410a04c9402a00d0029013004400b0e047013803c010007801a10048014006002000900252819406a02d0138096042a303180cc056027011c00d44062019009804802280129406a02d013809804b0216802a413a09904880435c1920a604c823810fd40da067032c18404aea06d03301960c20257e030017a0ba05a02739816c0ae053821804d3203900e806c034019f203501980c80628113501980c806282100893205901c8074034019e702b813c08f043003ab813c090047821801d9c0ae048023c10c00ed605b027812e08600b67027812008f043003b541920ab04c8217fc1c20d806803341820b8058028012408a0204001e20ec07083341820bd04f027013209204501800990007603841a00cd06082f413c09c04c82481140600267f83841b00d70668304140060fd0708274132085ff07883b01c20d006782c00e1c0c2920f807801e40e206802c01540a004f0248104070030fc05a01e40ea055f806001f40f206802c01540820380180082000fd07c03701a80b405482940f8079ff07e83d01e20e606102a414a0a203e4401e20e106880c00400110060023f41c20cd064821409910070832415209904402140e204d0180080022008a603fc1fa0e8070836019e0c904c822010a071030015409a048008d702400dc05002080dc05e0260088038018008ae038814009e04101b80c005e0260100044018008a081400600200088038018008a603300fa06c028013c09a04b01d00b805602200f007001800af807803841ac0d405a02a414009904282000f207103401800aa04802080e006803000f0070030011f807803841980c905a02a4140099044021410007903881a00c005702a80e006803000f0070030011c720c2027813409604201d4001fe0fa077038417c0ba04e024811407e9702b80dc04101b80c005e0260076c035c16e0a904c8250110018fe06f83681ac0ce04f73035819c0c706102d010c034d806a02e016809e04e026412c08a04402100311006703301680ae04902400a00340148047e019009004001e40e806d03401600a004901c00c0022008003fc03c018008003f81e40e206802c014008203801b80c3f81e20a6047013808203f01bfe83c41c20cd06102f01600a203e01c3fc1e20ee07603841a00b003870830014209903e81e40a004101c00c002200c004554064024011406802a813c0920300100044014008003d5407c032011408003c81d80d005702a814009203800880280119e0cd0578280122088,0x1d3e1ce81c921c3c1be51b8e1b371ae01a891a3219db19921949190018b7186e182517db1792174916ff16b6166d162415db1592155614bf140d135b12f812bc12591198115c10d210540fd70f660f1d0e780d9f0d080c640c000b3409f408b4085b07d0075f06fc06b3065005b9052e046303b2034f02d2026f01cb011700490000)) else (if page < 34 then (0xf007403801b00d506482a41320850280122bf04401200500180080018007c9054828814009104401c40c2051f107003241800b4058028012008804282000f206102a814008203801a00c0022008003df01f80b403c81b00b805502080d3fc1fa0f107703b01d00d00587e834019a0c904602140c205d02af403801ae0ce066032413208804282000c205c02d81600a004f026812001dbb81840a202d010807402200f00738010c08003081700ae055028013c06e026007002000fe00d506402d0152099046021810a08003881a00b005002480d0023fe0f907883b81d80e806802c3f41f20f60740360170078ce04001fc0e206c03401840a004f02300c001dfa0ec06702c014e0a404e823c1180860077f83e41ee0d805c02d8140099047822006e018ff07e83e41e80e805c02dc0f1fa0cd050027413208c042ff033816806102f80d3241680b0050022010a04c01a0043f41a00cd06202300c205d02ac001fe0fa07b027c11e07efe05a02b80e206f01a7f02d00e206f01a00be000fd07a03981c80cd061028813c09204501f3f41d80bb05802bc14808ce10548264053f80f907b83d41c80d405a01f7c81b40d606a034fc81740b405980cba81660ae055f482a40f2069f907481c00d3420910208086aa002800c004ea05d02b8157f20f503e81d7fc17e03f01bf883bc0df5f8120010d605b025c11e037d904c81840b3c00cc06002000e206102e016009a04402080e0041ae0d506102e01440a004c824811408800c7703781a00cf06502b813c09002700bc023840af05482941400990490244114010e806102e016e0b0054824811408801468033c1840b005102801240910440042000ff078836c19e0cd05f02300fc04cf007001fc0e206c030817009e0300105c01e007d03c81c40a0049020d00180079030810407c03000cd3019806c030816c09e04d0065801c0080030816c0b004f026d801c0080030815409a0490105801c008003081780aa04d024d801c007d03881840bc04d0107483301900c504201340939c0c8063829c10c04f024ec02dc1520a004c821c031fe0f107603a01c20af0384001e20ee07603841920a9f107603a019e0af04881c3c41c20a00488238118088,0x194018b6185017e016c7165615f315831491141e136d1295123211dc114510bb10240fc10f6b0f220eb20e4f0df80daf0d660cce0c780c490be60baa0b6e0b3f0b100ae10ab20a800a510a2209f309d109ac09700941089d08130789070c068f06120594051704b3044f03eb0387032302bf025b020501af0159010300ac00560000) else (if page < 35 then (0x140060020008203b01c00dc0617106002b810007102781040700370178047e41c20990388104068028e80708360170099043820009a04902080d0051f20f105c02a414808801470833c15e099048822010be00c804001fc0e206802a814009e049004001eaa02e01600a9052022811002f014009c0157106402d0148099046022010a068028012408c0340045201900b4052026411808804281a00a004902300d0011c20b405482640e205102480d3d81c20d805b82d013204902380d000f3208103881040680288883c019c0cc05002640e206002e01540a004801a00a002378070836416809904001e40e203801b80d2220b00570290132071030810406e0340144441d20cf06002d01600a904401c40c204902080f006e034017dc01e00c905c02d015c0a404401c40c20500278104068028b705782901320340145002220c004c82180e206102a814009804101a00a0040018008803001311078033c1920b4054826410a08003881840aa050026012006803001000474019a0c405a02300f806102e815406940088830013208603881840aa050026012008203d01a00a00400180088032c00fd070034019a0c404602000c205802a8140041c0c2f00f804001e40e206a03481600aa03801bc441920b4054826410a08003c81c40d806102c01540a004d02400d00600200088032980e806a8324132086036018409004101f80e806802800e00331c18dcb4e0c205a02880b404201d00d004401eb803bc1d208003f81c40d0050bc03e00fa07903401840aa038bc03e00fe07903881a00aa03801bd2019007103401600aa04d024801ef00f803e81e40e206802a81240715f8220090028013c05e008002d7e078833c15e08804280432012005702a814009e04d02480bc022008da06703301960c20278137e41d00c205b82c015209204502200514c06601840b60500278134089aa0c90548264122088042f0836c1a00cf06683100991007703781a00cf063021c09c0300100044018008f805402000fa079034015409203801800a4048008cf0668324160091044021c021fe0fd07b03b81ae0cf05f01fbc419a0af0500244110087f106703341920c70610244118049008d7e07883a01cc0c906102e015c0a905382481140880140098021fc0f807303781ae0c906302d813208703b015be41920b005482901320880145501f00f0070035018808003c81d00e206c03501840b805802b81540a004c024010806002200a0013c015c08003881b00d605001800bc04c00e8003e41e20e806c03401840b805802880f0070afc0e807303401840b805702a414e09204502200500260085c02200f0057824010007102680c005e020008f4030816e0b0054826412408a04400a2aa04a01c209904501a007003701800a402200aa003000fa07902080640234e06701fc0e2061028013c04e007f106483081700b705802a414409204500a2c014009104602200e2061028c400a0030015808002200e0044001fa0f107483701a00c205e02c014407c0387483240d2029,0x2281221d2192213c20a5204f1ff91f621ed51e231d711d0e1c911c481b891afe1a7319a718e8189f17b916c61649155614b11417130a123e11a4114010dc106b0ffa0f890f230eca0e400dea0d6d0d090cb30c5d0bb80b140ab10a4e09f8097b08ad081607b3067205e80550048f03f7037a02e002890218018e012b00c7002f0000) else (0x2bf15501f00f007083101800b4054826412008a044021810a0800388124082034014002bc019009004001c40d005802a814009e049018004400fc20c905a02c415208504001e40e206802a814009804101a7082640e204d0248104068028b40520264118088042813409204501a5201c20b405782a413209104281e40d00500268124068008003d0025c0c005a02b810004101c00dc068030008801f841a00b4058026411008501a0042bf03c41c20990440214021c209904381c40820340147082e01680a004c822010e07902c8124069e20b4054824410e04101f80dc069f00c804001e40d0057028012408803801b80232016e0b0050026410e06802c014009204401a00a003000c00470826410e0710240104068028f006002d015c08003881a009e04101c00dc068011fd07c03d41c80d405c02dc1680a604b01e406dfe0b0057829814a08e017554078030012008a04001c40d005002080e00320110055c01f00f007083601a00cf06683001680a004001c40d0055028010407003701a7f83f41c20dc06c034019e0a0d405a01d00b805602200f0070015fc0f006b033816c0b404001c40d005002080d3001680b0055029812008e04001e40e2057027810407003701a008001980090040014009e04101c00dc06002f0100044019800b40570240100071027810407003701a0083381920c005b02d01600af055029813208e04382000f207102b813408203801a00b8040011,0x10ae0f920ee10e230dc00d430c770bd20b620b090ab30a2909b90922085707f4075006b9066305af04af044c03dd0346026101bd01260000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2267 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (9517+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9517 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9517 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9517 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9517 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9517 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9517 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9517 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9517 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9517 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9517 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9517 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9517 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9517 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9517 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9517 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9517 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9517 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9517 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9517 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9517 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9517 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9517 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9517 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9517 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9517 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9517 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9517 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9517 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9517 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9517 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9517 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9517 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9517 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9517 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9517 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 27, refAt (2240+i.val) < 9517 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2267) : refAt (i) < 9517 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_18 : i < 1152
  · by_cases hp0_9 : i < 576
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
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_13 : i < 832
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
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
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9517, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2267) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9517, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2267
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69d043880d2c0ef20d3d007282f7417b603c3040a8127c0a0e04ff07fa80fbc08120c41033181034058608910468833a408d900e587678468c1daa0001035781a6c0d5a06a1034e81a8c10e21131035a806c41a7a001d03bc80d2c01a21043024481a6415a20cc90497845ec0d7a116707cb81ca40d6207550376811a40a0e04ff027882f7c09f2023b012280924050a02c300d7834dc021e03ef05b780c2c19de01bf03598405c01ca01d9044881e6c0962046c80ecc1acc069606bd039481a6c0d5a06a1034e821c40086064700ca8439403e20a270360807640d4e05a904cd80214232e0b4d0339809b2037f06af024481a6c0d5a06a1034e821c407de0755089881ad403620d3d000e80d2c0e5206ab034c8259422ea040d020e80b94083206b70352822440316004300f8840c41a6a073d00df81b6c0d82111908c6841cc106a06f70661406be1d9e11a3076a800040d5e069b035681a840d3a06a30438844c40d6a0d3d01a58122422f606bd08b3806bc033e08d10674822440d82046d0210845d4097609530352828441a65046d876781b040d4611a3076a800040d5e01b1034d81ab40d42069d0438834f4003a079f08bd81af422ce06b3082b8087c03a6115b04b181a9a08d30ecf03518468c1daa00010357806c40dda0755034d81ab40d42069d0438844c40d6a0d3d01a5803442086048903cf81a6415a20cc90497845ec0d7a116707cb81ca407d203eb05928444406da076b01e5820241566037d01bf81a9c07461175017180d640d66101704b5810bc11220043032380654229a1031019d81b6408de0dc902cb81b02085f04b1025a811b40d82033b010f800fc139501b1834d81ab40d42069d043882b44216207cd02268469a01a30ecf035f81d4c0e6e00010357812240d4611a3076a81e7c22f606bd034d81ab40d42069d04388459c1f2e0729035581a7c01a2077f05ee82bcc17b6043f0283813fc17be06b507b080c1c19ba02410156846c4085e0299014e82a8406a203450193806c4185e00b901b883cf40d4e072b01a9828c40d4a092700528270a01a30ecf03518459c0d3606ad035081a7410e20f9708bd8468c1daa0001040981afc0ea607370357812240d320ad10664824bc0e5206b1006881ad406120fdd01e3841341562046905ef83bb4047a024101a8800fc187e096d019d80e8c06d206a70626846a41c5e00a30457c0e2c0712085d8004811ae0f2e02f5817a8413a08d30ecf08d183b540d3606ad035081a740d460871000081abc0d6a03c7018482ac41826048907ee81bb40ea6073703cf81a6415a20cc90497845ec0d7a116707cb81ca41e9608fb01f68444406de06b301d181a9c00a2080906fb838ac182e101701a8800fc0676002f0189811ac1fb20de50234828b40d820883075382d0c055a0e228068c3b3c0d6206ed03518459c0d3606ad035081a7410e20f9708bd8468c1daa0001040981afc0ea607370357812240f3e06cb034c82b441992092f035e81ca40d3e0c6b00d6823f4055a02a5014f80aa410ba00d105f0834741f820f4b001d800d418a206b3010b836d4158206a508ad822840d4e03a308bf832e4231609448409c1afc0ea607370357812240d7a0729034d81ab40d42069d043880d2c089a1131035a83d84085e06b10635806b40dda02ad015482174088f0be101f4410be17ba0507027f83454094601a10469400061d9e06a308d183b540f3e0699034d81a7415a20cc90497845ec0d7a06ad0350821c422ce0f970394845ac041611af035883f6c0efe06b500cb810bc0f9a034b07148111c15c60001045781afc207a073703a982b7c1a2a037101b68128c0342080104698122416c208130284422be0d62077f08b581ab40d3a069b035083fd4102a0bdb05b04000615c60ecf035181a6c0d5a06a1034e821c4235e06b10217838a40f9a034b05be800740d320ad106648468c125e000108bd81af40416116b076a8459c04860d97084d829d4008606bf045781acc22ea0c390869422be1d9e11a3076a846bc0d62042f022381dfc15c606a308b5845ec0d7a0243084d81afc17e203d3034e81a840d5a069b07fa82f6c093e087107148459c0f9a034b05be800740d320ad10664824bc0002020b06cb8010c1fb606b503cf845cc17c606c10352816a4115e115b035b81a9c010a119c8571c3b3c0d46069b035681a840d3a087108d781ac4085e0e2903e680d2c16fa001d02238468c1fb606b5076a81dfc22f606bd0105845ac0d320ad10664824bc22ce0811032d819c416c20243015382cfc0d4a0ae302d98127c1ac2040506a9c1e6c194f0411082b42b8e0e5206bf03a9822ac1d660239025181b0404460e1f0359410be1d9e11a3034d81ab40d42069d0351821c4235e0fdb035a83b540d62077f08bd81af40416116b03cf81a6415a20cc904978459c2162042f04088111415c60b61058582f6c078603a307fa810041b7606be85b0c00040d7a019703588082c1f1e0b6105c381acc01ba00cd035b821a417e2047d025181afc207a073703a98329c159a008503538352c22d10ae38767846bc0d62042f022281a640d36069d0568833242346092f0858800040d5a06a10351821c41fb606b508bd81af40416116b08b381ca4048600fb015382cfc0d4a0ae307b981c6400860351011c8088c044206b30360830e41c3e0c598251843da167f0101013f83b3c235e06b102228204422f606bd08d181a6c0d5a06a1034e81a8c10e20fdb035a8065c04160ed503cf8459c1f2e072908ad81a9c010a116305d4838342286113f013681adc207a025103608097c096205b3024f825cc167e0515062c81c6c1331042f876781a640d36069d0568833242346092f08588000422f606bd035681a840d46087108d783f6c0d6a019703588082c22d60ed503cf8459c1f2e072908da80f0c07a611b306a9803b40d6606a50121809fc1d0e042f08ad80d440d4e008508b18463a236b0ecf035181a6c0d5a06a1034e821c422ce0f9708bd8468c1daa06990568833242369) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0905f84102615a210b1039381a640d3a0cc9034d82cd40d76080f02d9814ec21660ddd028b828440d4a00b9015d802fc03b20f7300ac8356a03b306c1020f812ec1426095280dfc1a640d3a0ad1066481abc0d3610b1059a81264093e06b50358806be032e0c7e8072c3b3c0d4611a3076a800040d5e01b100688122422ce0729034d81ab40d42) (ReplayFast.packedGroup 0 0x20cc036c125e10bb03588033c1362))))
def a0 : List (Nat × Nat) := [(0,0x3841320710248104068028), (104,0xfc07082640e205002080d0050011), (114,0x1c20d005802641220710280104068028), (215,0x320120079034015409a0490180080022008), (216,0x7083241680a904c8214068010), (223,0x3f41c20dd06402d012007903400d0060020), (236,0xbf03f81de0e106f833c16808003c81b807c034), (378,0x3bc15e09e048023c10c00e), (516,0x1fa0e106e034019e0c005a02c013209004001e40e004902080f0068020), (524,0x55407e83841a00b805b82d01600a904c822811004f026012408e04501a00a0014006), (535,0x70837c1b00d706383001680a004c825011008003c81c409e04101c00dc068011), (547,0xb803601a00c906202a41100800388134090011), (565,0x3bc15e097048023c10c00e), (1070,0x7782bc12e0900478218022007), (1111,0x2f81600af055029812e09004300b8022007), (1580,0x5f01f80e106e83341680790360154082034), (1619,0x37c1960ae04f023c10c00e), (1705,0x1be0cb057023c10c00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b035681a840d3a08710568833240d32033306bb81efc13e20305059a81c9c0086001d067b40de61d9e06af035e806640d3606ad035081a740d46087107cb80d2c15a20cc9034c8135c092a049902538127c09a204a5035a8343c08f20feb072d83e4c1e220771026d827c406f104db876781a6c0d5a06a1034e81a8c10e206b7018b824340676067f023b411e6018a014d01a5821c4166a072703768010c0c8e0c630080803ec023a09d906b980e8c08430765078882f5a057b009500df80d2c1d9e06bb035181f3c147204fb035e8203c0b66053b08598140c09ea0a9307f081abc0d3606ad035081a7410e20ad1066481a640832041d035a80314066602bd02538127c094a0d0f021080de40d6e047d0713822440d6604b1066c804e413de08b306188152c103a07f3029182b9c1ffe0b3501d682e9408df0085035340de61d9e06b501a581af4216606af02d98203c0d4607cf034d81ab40d42069d043880de41cb6088907c98316c0f760a97035980e8c073601390353836bc15690379876781abc0d6a00c501a581af40d3a0ad1066481ab40d3606a1034c82cd4029e06ed0631809fc023a010d038581c4c06f2077903b2824c41e92002b08cd83cb206f30ecf035781ad40d32069d0568833240d360b350631803ec02e600ff03768053c0e4e00c501a581ab40d4206a3043880c1417da001d001f80de40eca0ad708cd81a9408db0907035340de60f3e0b6f03e280c2c06f20ecb06b641086093e04a7076781abc018a034b034d81ab40d42069d0351821c415a20cc9034c81ee40f7e07dd04f880c14106a0b3503938053c0dda001d016d81e6c05c60c63076a822440d4a00ff008e82dbc021a032b038580dc415160066815ec1aec101e05b3029d842cc0d5a06a1026f8136c1aee0479015e81ada0667034b076781af40d5e06a303e781a6c0d5a06a1034e821c415a20cc9034c80ccc1cb60889052a83e4c18b606f103dd82a5c0d66039b009c8395c0d4d0333859a8199c1ac502bd835781a7415a20cc9034d81a640f7e07e303ee827c4060a0b9f045282cd4029e001d035981b0418c600af806b8073c1af5009580df80d2c1d9e06bb035181f3c147204fb035e813d40b6606ad034e81a6c0d4202c9016780b5c0d820095026f832041aed0095876781aec101e06a303e7816cc0a760a39027d81af4059206c1028981acc11fe01bf058981a9413b60fe1035081a6c0d3a06ad016780b5c057a04f5035780d2c083a0d0f02fa818040c0a0a9304cd818c40bba06b50305810640c1e0989030c818cc0c6e009502f4817542166061f0281818740c5e0607031e817ec0c46087102e18176c0bc604a7025281844015e05c707f58396c11120f9304f883c4405b6076d03b781dc40f5e07bb02c48172c106a05cf02ec80dc40bf20c31040b8206c103a0eef01cd8189c0c5a060902f0820f40be205e703538028c0b2a05ed030b822440b7a033302e8402be0d5e0139035281c8405ae041d035a803140832069d0568833240d360699059a81bb4001e0409067b803fc023a00af072f4103e0e16006480dfc3b3c0d7606a303e7828e409f606bd02818203c0b66053b07f081abc0d3a0ad1066481ab40d3606a1034c842c4166a072700df80b24059e02d70360814540a2606a503598050c001e02bd035881bb403a20c4902468065c0d6e06b501c7c12641b7102bd82d98127c1ff2100a80e8c050c166a06ed062382ae2037f0ecf0568842c40e4e0699034e833240d4606bb07f081abc0d360b3503e7828e409f606bd02818203c0b66053b01c7807440086015900cc806fc057a06b502418139c081e0b230756803ec21760acf056d8254a081f0ecf035d81a8c1fc2080f03e7816cc0a760a390281813ec0d7a02bd035a806fc0d5e01990568842c402b20699034e833240d360b35035681a8410e206b107ed83f141e4e00fb00768033c17e2082103df8202c081e07e7088181a4420cd02bd83578066415a210b100ac81a640d3a0cc9034d82cd4110e0d450358842ec12620fc5080281dfc0d660bf1028b80f4c1a0e06a480e8c0e3c1d9e0ad1085881aec0d4607cf051c813ec0d7a05030407816cc0a760fe1035781ab4083201d106ee8145c0d8206a50508810740d6a02bd023e81adc04ae042103588127c1ac2040f0202811a61042077f0600410861d9e0ad1085881c9c0d32069d066481abc0d360b35035e8053c0dda0f950062831fc20060005001f80214125e119b035340af60d32069d0568833240d5e069b059a842cc11220c6100ec81ac4057a0c62820ec120c1f8d041982468065c1f8e06b480e8c3b3c0d7606a307f081f3c14720503027d81af415a210b101c781acc08120137015e81abc0286080f02d9814ec2166069b035681a840d3a0871066481a6408320483023e81ad40d6e0d49006b810740d620d6100e8804b4000e00130007824bc0d4a09b1050a81a9c083f0a470360410761d9e06a3035d83f840d5e0ad108588050c0e4e0699034e833240d360b3503e7828e409f606bd0407816cc0a7610b3028181ab40d420871037683e5422720ff7000981a94125e0a1504d881b04141206a6820cc3b3c15a210b1035181aec1fc206af034d81c9c0d32069d066481f3c14720503027d81af4071e0409007d82cdc007e011d015e8050c166a080f02d9814ec21660fc706308136c0d6a06b1025381bb41f2a00c507fb83e741176092f03528049421120a1503538258c0d81040983578050c0d32069d0568833240d360b35041881adc08fa0fc7063081ad418ea06b081c7c3b3c0d3606ad035081a740d46087107cb82b4421620727034c833240d760fe1035782cd40f9e0a39027d81af40a0604f50407816cc0a760a9301a880d140682034904b5806fc169e0409035982cdc028600bf007d820c401720c2f005b81adc0d4e03a305fb81064033204e506dc83364142207dd03d1820f4071e0856820cc3b3c0d5e0143034c81a7415a20cc9034d82cd40d5a06a10351821c401de0f8f05678106401d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f103dd82a5c0d4a06b308818031c07360721039b8285c0d4e04d1808d829f208f306af00a681aec0b66069d0568833240d5a069b035081a64166a07270376819d400860d7703df81f8c0fba0bed066c82e7c01f606b7041881aca06670ecf035d81a8c1fc2080f03e7816cc0a760a39027d813d40a0601bf004a80af406f206af035e806640696) (ReplayFast.packedGroup 1 0xaf61f2e02bd01bc80ccc0d6a04830273811e41fd60e5b0444829541f260ae7062d827c41262))))
def a1 : List (Nat × Nat) := [(74,0x1fa0e106802641020700268104068028), (87,0x14906701fc0dc057028013c09200e), (223,0xfd07083401320900380104068028), (232,0x554064024011406802c013c09a049018004401c00a), (350,0x2aa04001fa0f807883bc1d20e407083401900c205a02c01520a20500264124091045022010007903801a009a04902080d005000a), (455,0xff07e83c41c20d806b83541a0060), (516,0x5201fa0f107083401900b405002640f2068030013c068011), (519,0x9702b80dc06d01f00c005e00e), (524,0x7e83c41c20d005a02801320790300164092034), (526,0x7e83c41c20d50680280132060), (527,0x2fc0fe05a02000dc05e02b810406e034), (528,0x1b00d406102e01680a2050027013209204502100aa018), (564,0x7483701a80d006683281900c20468154098049), (566,0x25c0b605a02b80dc03401800bc05400e), (567,0x16c0b403c8104072034), (616,0x14d06001e40c204101e00dc06002f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b035681a840d3a08710568833240d320fe1040781abc012a0445021d8114c08aa06b10359842c4166a07270376811e40d7a00bd004083e34033202d705f58010c01f60acf0860844440d4e008508c28373c0d4a00a1009bc421c0d8100bd8767811140d620ad10229842c40dda0727034c81a74199206af034d82cd4087606b3022a812640d6a01970062802f41f3e092e805ec3b3c088a06b10357812640d6a00c502528129c09b204d505688114c21620727034c81a741992069b059a810ec0d660455035681a840d46087103b183f141e2200bd07ef803ec1af20de700158230c0d6d00bd876781a6c093206b5025281a740ec60f11035881abc018a04a7034c82b4419920b35035681a840d460871035581a7c00760035001f83cf406760317018781adc106a093506f381bdc1222011d049384084117500818767811e40d7a06bb004a811140d620ad10229842c40dda0727034c81a74199206a307f081abc0d360b35021d81acc08aa05b3040781f3c0d5a06a10438804dc0102034501a48134c199e00fb0291814fc037e04ed027a8140c0d6a096b041882b3c169e06b700ce802f40d4e039b080d8160e0612030d03b2824c406b600c701b881bf4127100bd839381a640d3a0ad1066481a6c166a0ccf005f80d44069e00850164802f40d8210b502cd4148e1d9e0ad10229842c40e4e0699034e833240d360b35022281ac4199e00bf003780d44069e043b035981a8c0f9e06ad0350821c40a5210b3088881a9c010a02c90360814540d4a000f028340b26010a034f0164802841b990507835282d44120d0479876781aec012a0445035882b4408a610b1037681a640d3a0cc9035183f840d5e069b059a810ec0d66045503e781ab40d42087101d0813ec114208b1089a8374c0d4a06a7015bc42cc001e009d007cc2a2c1f350081876782b440d7600950229842c40e4e043b0359811140d620455035183f840d5e05b3040781f3c0d3606ad035081a7410e206bd009b8138401f207bf03d781eec056e053f00df813b409ea0503035a811e40ec60081084681e140f0207910232844dc1f020c3104de815cc0d821019016480c5c1f2e033b026fc06741aa10479876781ad415a210b1035781a6c0d5a06a1034e81a8c10e20cc9034c83b54125e076703b48001c03a2019100ce81adc1d9a033a815bc3b3c0d760095022281ac415a20453085881bb40e4e0699034e833240d460fe1035781a6c166a043b035981154101e07cf035681a8410e2052908598444406de06a70402811e4125e0ab300038421c004a06c1015b812ce059201d304b1411e61d9e069b034e81ab40d4206a3043881aec0f9e1111035380254088a06b105688114c216206ed034c833241fc206af059a810ec0d660455028380d840d4a02978007840b201f30ecf035d816cc0d460fe1004a8111408760453022a82b4421620727009b813840d7a06b1037681a640d3a0cc9035781a6c166a06b303e781ab40d420871023c844441ba606a708598135c1f8a00c7028381a94001e0f9d004e8137c1f3600f900c882a2c0d6e029702598349a0a0f0ecf034d81a740d5a06a10351821c40d7607cf088881a9c010a0dd305688025408a610b10393810ec0d6605b304078421c11420511047281b04073a07b903d080b241fa6073704ae4137e0d5e02b7007d803d401ae06b7046c812d40d8204db81648258a09af0ecf0568842c40dda0699034e833240d5e069b059a81ab40d4206a3043883b54125e079f08d68001c01b20025007d8232a08f305b30222810ec08a60455076782b4421620727009b81af40d6206ed034c81a74199206af034d82cd40d6606ad035081a8c10e204ed027a8140c0a5201bf035a82ca401020ed5049781e7c000e00d90012803ec22d9008182d9813841d9e06bd035882b44216206ed039381a640d3a0cc9035781a6c166a00810352831240d6e08d9025a811e2010305b3027083b3c0d7a0ad1085881c9c0d62080f035181f3c0d5a069d034d81a8406aa04d7004080a5c001e085501c381e740f5a07a504b583dfa052f0ecf035783f14018e0ad1085881bb40d32069d066481a6c166a06ad035081a8c10e201d100128064401f600f3835b803cc04e70317075f402061d9e069b035681a840d3a06a3043881af4059e0f97035881d640e6e06af07e28031c15a210b1037681c9c0d320cc9059a8004c1f5a076d00e8809dc017e011306d680644115203a301cd81adc052e00bb013981a9c11b2008103604135e1d9e06a301aa816cc09c20ad1085881bb40e4e0699034e833240d5e069b059a8203c0f9e06ad0350821c41f7206c101648074c1f2e047901998004c1f5a079b03b680744017e096b06d682d3c0b0e03a304cf802ea08f30ecf036080b2415a210b1037681c9c0d32069d066481abc0d360b350351808ac001e0f9d00e880adc033a096301bcc42240d4d0333842a80e1c0f3a07ad015ec25ac0b0d01bf828181ac415a210b1037681a640d3a0cc9035781a6c166a080f03e781ab40d42019707ca8358c1fee00130007824bc0d4a035501c381eb40f4a058302c382064150d0137876781af40d620ad1085881bb40d32069d066481abc0d360b35035981ab40d4206a304388120c08fa06b5035b8031422720de70352803ec023a0025070e8004c000e092f01aa840e416ce08e5019283ce2012b0ecf035181aec1fc206af02d98203c0f9e069b035681a840d3a08710568833240d320a39029d813ec0d7a01bf01a5802540d62077d05be838a4093e040505f880074166a04130359804dc083a0c6106b0835740d6a0c01023e81e6c0ec6101905898415a026f014303e7828e4101e05b3029d8202c150e034b08598140c09ea0a9307f083e34033202d7033a8197c0cb20d770833803b40e36078903f381fb40202013707e88139c1632012f040b811f40c9a0d68804ac06fc06960ecf035d81a8c0f9e0a39027d81af40a0604f50407816cc0a760fe1035781a6c0d5a06a1034e821c415a20cc9034c802540579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c101d180e6c01760479805081a9a037f0ecf034d81ab40d42069d0351821c41f2e00bf0568833240d3200b7061780e8c0d4e058304f3402f61d9e06af00a781c9c0e6e06a303e781a6c0d5a06a1034e821c415a20cc9034c83e3417d60043016983f3c017e00fb061780e8c0d4e10a3027d8140c0d7a009580cc82b3a01030ecf035181aec0f9e) (ReplayFast.packedGroup 1 0x4d3849e80dbc06b211a880dfc3b3c0d3606ad035081a740d46087107cb802fc0f9e01bf01a8823642152))))
def a2 : List (Nat × Nat) := [(64,0x3f41c20990380104068028), (74,0x5540a4032011407903401840a004f0268124014008), (94,0xf1064026412007d030813c09a04101a00a0022008), (121,0xa403201680a604c823811008703401580a004f0248110068008), (124,0x155015c0a9053824011406e02800f805e0110070030014008), (155,0xf107603a01c20b405781f80e0034), (223,0x4441e20e106e035c1aa099040018009a04902080f00680300140060018008), (313,0xd7053026411c088043813c092047), (331,0x5702400dc050027810406e02f0130044018008), (347,0x55407883bc15c0a90538240114050027810406e02f0088030014008), (350,0x2000fd07603981c80dc06102f014409e04e024811407c), (356,0x38414209903f81e409a04902080dc022008), (409,0x4001fa0ee07603981c80df06e03081600af053028813809204702280f802e), (444,0xd805a02a414009904380d8068018), (572,0x16c0b403f810407e034), (601,0x17e07f037c0fe079037013c082037), (617,0xa004b82220e806002d01600a9052022010c080023010407003701a00c00500160088038010007), (619,0x64026412008c04301e40a004f02680d0060028), (621,0xbf03f80fe0790370178082037), (623,0x7c030012008003c81d00d00500248104032011), (643,0x14009703001680ae037010407003701a00c004000e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db07ae81dec0bcd05e9835d81ae4028a06a50111829d404920729073c826a403d20d2d036081adc1a12016f04e44179e008e0041017f8176607ce033682eac3b3c0d7606a301cd81a6c0d5a06a1034e821c406b608b107478468c0d720fc5056881dc40b0605bd03598051404460a7501218092407c606af01ec80f840d6e09a900218011c10a610b081f1c0f8c01b700db07b7416f60ee20ecf035d81a8c0736069b035681a840d3a087101ad822c41d1e11a3035c83f140e520f970568833240d320b4501ee81abc02ae0f6f01218040417f20233053a81ac40e2e0589002182cd41632005f06cb41626216207cd021982972071b0ecf035d81a8c0d4e039b034d81ab40d42069d043880d6c11620e8f08d181ae40f8e115b03d581e840b1206b30176830d414c20e0301c681abc0d6e03b105fb8055c0d820f550689416261d9e06a708ad81aec0d46039b034d81ab40d42069d043880d6c11620e8f08d181ae41f8a07290568805140b1210b103748010c0b7a0d23011d82fe400c105bd876781aec0d720145035181a9c22b607a103d580e6c0d3606ad035081a7410e2035b045883a3c0ee2058301c6839e40b2b03b10360416261d9e06bb08d181ae4028a06a303538456c0f4207ab01cd81a6c0d5a06a1034e821c406b608b1074780c54136a02dd01c680ec40d8201c30588809240b0601e90021842f42149058380cc8063c0d5e051f81ec81ada071b07ff03e380c5406b6039b058f829b4071a0d4b02b381fd40a32050901ec8349209a706a7035681a8417ee0a6d01c680e2c0fea05190507405be0d7606b900a281a941422022302ae829d41cde06b68030c1c9c04760ecf034d81ab40d42069d0351821c41f2e079f03b281eac0f6606b100b781aec234606b900218057c09b206a701cd8428c06b610c10707808cc17720a75035f81c5c17ee04d3041b80184108206c0826cc1aec017e023b035681a6c0d3a06a103cf81d940f5607b30042830bc111a0717004e80284046a06a503608147c16c9016f8393802fc1d9e069b035681a840d3a06a3043883e5c0f3e076503d9805bc222206a70042812a4111a00bb002181cdc0d7206bf08d180202095306ad034d81a740d42079f03b281eac0f66009d005081a940d82035507ea405be1d9e06b1007d809dc03e6069b035681a840d3a06a3043883e5c0d320ad1066481e7c1262076503dd81ef42182036b01b3813fc09f606af059a805bc0d72004300ac80664176a01e700f4803bc01da06b502548033c08020869022481acc1ee201c700e18036c0d6e06c1023d80c5c162a0f2f019b80ce41116017d83c782f2202df0ecf034c81a7415a20cc9034d81a8c09fe06af059a8136409da04fb01b380dac218206b1007d805bc017e0277035681a8410e20f9703cf824c40eca07a103dd81ef401020445035f81cdc221a0583035a83d8418020197006582d1c04ea040102038383401e2014300d981a9c0d66016d018a805f41ed606b682c1c3b3c0d620699034e82b441992069b035181e7c126206e90393802fc0d5a06a1043883e5c0eca06fd03dd81ef409060497020080f3c1272030d019c830fc062a0c2f03534156e0d32069d0568833240d3606af059a81ac402b2019905da803b40d6a0523806782eba09b30ecf034c81a7415a20cc9034d81a8c09fe06af059a843040d6200fb00f981e7c126206ad035081d940f7607bd08d1814d402ba06b905a38010c033206b500f38381c01d904d3876781a94017e01bf011d81ab40d36069d035081a8c0f3e076503d081eac0d7611a305f181ae40d660b19064882844015206a7070582c7c0ab602f382aa81fd2056f0ecf035184304047601cd027f82f840d7501cd876781a640d3a0ad1066481a6c0d46079f049881ba401f606ad035081d940dfa0871035782e04018e019100ce8065c127206b707b681ad2037f0ecf034d81ab40d42069d0351821c41f2e03a301cd838bc0d4d00bd876781a6c0d5a06a1034e81a8c10e20081035f80b3c1f2e00bd035981bb40d5e014f039381cdc0d7602b70012802fc053e110d063581ad4037e079f03b280bb4039901bf813b83b3c0d3606ad035081a740d46087107cb81bb40e4e07cf01b78456c06e20ffb028181a9c07460fcf05d4806fc0d6d02b78767802f40d6606bb028b81a6c0d5a06a1034e81a8c10e20081035f80b3c1f2e043b039381cdc0f9e0ad1066481a6405e601cd076a824bc0f3e06e1036f8001422b60371047681a9c07461041015ac3f640d8101cd8767802f40d6606bb028b810ec0d5e014f004081a8c0f9e069b035681a840d3a087107e28380c018e06b700e682214218208e50158c1ef40a7901cd876781a6c0d5a06a1034e81a8c10e206bf016783e5c0d66043b039381cdc020200fb015384434199e0beb06358387c0d6a0483084481a9c010a100d005d402f60dda0ecf03578053c0e4e0081035f81cdc0d76069b035681a840d3a06a3043882b4419920699015b81af4059e0f97005e8040401f602a708868333c1f3a0025063581a9400260007035a824bc09060355084481a9c010a00bb00518028410aa05150360402f61d9e069b035681a840d3a06a3043881afc059e0f97005e81bb40d5e014f03ac81c9c0e6e07cf0568833240d3204d307ce80094004206a500098001c001a003b0497842ec06aa00c7007984304222208e500e681a9a01e70ecf035781a6c0d5a06a1034e81a8c10e208310079409ce04e606b680e6c02140d4a069f034c81eac0dfa038701c5825dc216600a30360802ec04b202bb04a180ac4056a074b039880734196d02b7876781a8c0d7607cf034d81ab40d42069d043882b441992069901d0813ec0b6a113501b682284116206a703de81a94056e053e826ac42cc1f3504d3814f802fc00de06ed076781abc029e0727035f81cdc0d4607cf034d81ab40d42069d043882b44199206990167831ac1f2e06b50886806fc0d6e0191006b820c401ea10c10063844442176093107e281a9c000e002d03cf8021409a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2db035a833ec1eba056d01b883cec1ce2078503c181e84121e091b028482494123207f103fe8245c163e0395049182fdc218a09290396801920c030ecf01c681a940d7606b3011181a6c0d5a06a1034e81a8c10e206a702ea826c413f2039b01ad822c41d1e11a3039483e5c1a5a0bf700b782c7a0bcf076300218011c008210b105bc80cf40f9a) (ReplayFast.packedGroup 1 0x2b6c0e6c06b608b1074780c54234606b903b181ca415a206ab034f81acc13f201450111829d4047a024903008010c008e0041001c8179c21620b79019e80cdc0f9a))))
def a3 : List (Nat × Nat) := [(48,0x2220a504c82000f204c02080d0050011), (94,0x3841b80c8057829813209003c81c009a04101a00a0022008), (109,0x148064031c0d0058028013c092005), (121,0x2900c8053026411c08703c81a00a004f02200d0050008), (183,0x1ee0f007002dc1680ae04001e40d004f02080fc068020), (190,0x3801800a104a824011e020), (223,0x14005c826410004101e00d005e028), (230,0x8883201700a504c81e40d004d01a00a0022008), (313,0x2d014c099047022010e056027812408e034), (344,0x3c41dc0e806802c014a070), (346,0x1fc0c005b02d010007902080f007003701a00c004c016), (347,0x8883a41700a504c82000f204d01a00a0022008), (377,0x7f83dc1d40e6072030816e0a2), (454,0x1e00af04c821c10007902080d8068028), (497,0x148074831c0d0058028013c092005), (596,0x7882d01520a502080fc06e034), (617,0x1cc0e405c02d01600af055029812c08e02080fc06c034), (618,0x7883bc15c09002800f805e0260088038018008), (620,0x2220f006002d01520a504001e40a004101b80d0060020), (655,0x1920c705a021c0ac034), (657,0x1d80e106a834019a08c026012408a005), (685,0x2900ec07083401900b404601e40d006102600d0022005), (694,0x7803381840b705a02b81520a204c823c11008704001e40e204101b00d005e028), (705,0x31c16808703c81840b2034), (708,0x15f819e0cd0548238110010), (714,0x17e0b705a02bc0fc034), (734,0x78033c18e0b704c821c10005802080d005e028), (746,0x3c018e0b704c821c10007902080d005e028), (748,0xe906883241700a004c8258110018), (756,0x1e00e0064830016e0b4057026410e08003c81a00b004f02080d004000e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bb08d181ae415a210b100af83f140dd20075004b81ca40d3606ad035081a740d46087107cb81adc12ce0317023f810b41e9606b1068d803540eaa06b501e2819340d4a009d069d8223402220241005f83144004602270110800440d820cfd02628377c1189064d81aa832820c7b0ecf035d8468c0d720ad108588057c1f8a06e9003a8025c0e52069b035681a840d3a06a3043883e5c230607c701aa823940f5604d9001180bbc20d21187035b40eb61d9e06a301d081af4073603a3003a8025c0d7611a3035c81ca40d3606ad035081a7410e20f9701d680cbc135606b300a28077c0c32071703aa830bc0d6201f702218187e135209ff035b418660d760145035181f3417860bf3035281b040c0b0355016e81546232608e481d6c3b3c0d4607cd003a81aec234606b907e281a6c0d5a06a1034e821c41f2e10fb01d682bd4149a03d983588346c0d6903ad876781a6c0d5a06a1034e81a8c10e20f97004b801d40d7611a3035c843ec0242072903598077c075a06a5004e8003c04460d2905e140eb61d9e06b308d181ae40d3606ad035081a740d460871087d81f341f2e0355016e8239420d207bb03d581adc060a09a90221807dc0d62088d004e8460203bf0ecf035c81a6c0d5a06a1034e81a8c10e20f97012080924111a09a9004e81adc0d4a031701ec83cca024306a303e681aec0e5206ad034e81a6c0d420b9704d282fd40d4a06b30358802740446075506c38223200eb0ecf035d8468c0d72069b035681a840d3a06a3043882b4400860047085881f3400ea09a5009083a3c1e1a03a1076f404861d9e06bb03948468c0d72009700218011c00ea055101d68027415a206a3034d81ab40d42069d0438842c405be0589035883f140f9a09a503578031c0eaa08f503dd81bc41da200390020800f40d9a0f97066481a6417f2023d01208090c048a02850086804440e72019f00ef81ad41ede012102f380e8c037e117f0383816f4197a036f083b82a2c00d505bd876781a6c0d5a06a1034e81a8c10e2036902de818061c0606b682f3c1f340bab0f2105bc416f61d9e06a301b980e8c0adb09ad035e415461d9e06a1034d81ab40d3a06a3043882b44216207cd04d281abc05be0589035881aec06aa0ed305cb8380c06e603a3074781adc0d7a0db105fc40eb61d9e0ad1035d8468c0d7200430858801d405be069b035681a840d3a06a304388011c0f9a0ed1004b81ca41f2e06a501aa83b4c19060b97070180dcc074606c1074781adc0d7a018f0807401d61d9e06bb034d81ab40d42069d0351821c4234606b9002182b442162004703e683b440d66007501d681a9406aa02dd064182e5c15ce0e9b07478116420d2118881d6c3b3c0d6606bb034d81ab40d42069d0351821c4234606b9002182b442162004703e683b440072003d004b81ca41f2e06ab034f8088c075a0853078280c0c1d360f3d037881eec0d620459049981d54223a090f011a81af4124a024101228021422fe1097051884522075b0ecf035d8088c012e009d034d81ab40d42069d0351821c4234606b9002182b442162004703e683b440e5202e1016e80eb41d1e0edf01d083c3417ea06b103aa808d4047a0241003281c1c037d03ad876782b440d7611a3035c8010c216202dd017081db404460097004e81a6c0d5a06a1034e81a8c10e2004703e683b4400820fc5039483e5c14ea023d01208090c00ca07070648806fc0d7a0b2b019b81414090210ad035781adc071b00d707b7401d61d9e06bb034d81ab40d42069d0351821c4234606b9002182b442162004703e683b44012e072907cb80e6c06b610a3076980dc41d1e06a503dd8027404460303053a80b84047a024104838018c0e0e0075005d4025e1d9e06bb08d181ae41f8a0763034d81ab40d42069d0351821c415a206a701cd80d6c062a08b1074780e340d7a050503578055c012e004300238010421620b79019e83b4c193607cd035a81a940d6e0371077d81eec1e0a08f5017081acc072b02230159c035c03760f0e804bc3b3c0d7611a3035c81a8c0d4e039b034d81ab40d42069d043880d6c1162038d035e814140d5e0157027783a3c062a0fc5039483e5c15a2056d04d88025c0d4a02b303598351c04460a4902a8829d417ee023b01208090c1e4e0c0d01f181afc0326019b035a8326c193a034304f440ace1d9e0097035281a6c0d5a06a1034e81a8c10e206a702b6826c40736035b045880e340d7a0505035781aec234606b901ed821440b790097876781a6c0d5a06a1034e81a8c10e206a702b6826c40d7611a3035c80e6c06b608b101c681af40a0a06af00ab83a3c062a0fc503e38456c0f56009701ee80f6c0d6e018d02de83dbc070e097701218451c0d810097876781a8c0d4e039b034d81ab40d42069d0438822c40d7a04f703e3813bc22b607ab026981ee40f7a06b9035d814140d5e0157074781ca41f2e06b306a3829240aa203b101d680e540d820fbb00e182c441cf20d9b0120809240586019b035a802e4111a0c0d00f582c2405660093039981afc184a075d04e78025c20be10c482b6c3b3c0d7611a3035c81a8c0d4e039b034d81ab40d42069d043880d6c1162038d035e814140d5e0157074781ca41f2e0ad1066481a640ada07c708ad80b7405da07ab085883c9c0d660b35011d82ee41aaa0a7505fb83d3a0adb0ecf02b680bc413f1056d876781a940d7611a3035c81a8c0d4e039b034d81ab40d42069d043880d6c1162038d035e814140d5e0157074781ca41f2e0ad1069a81b040a9e0b1f05fb834b4044606b3016f842c417720f2681c6c3b3c0d7606a3035380e6c0d3606ad035081a7410e2035b045883a3c062a11a3035c83f140e520f97056880e340d4a05d504d8815b405e202df085881ba40086015f0011834d41a1a023b05dc81b0417f20233047082fdc0d620061038e81afc163e0a6d01b881ff40aba07b703d481adc1c16018f03fa8079c0ff20c5482b6c3b3c0d3606ad035081a740d460871035380e340d4a05d504d8815b40d75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x88d0120807dc04fa00bf00f4809c41eea002300e081b540da60011012982a2c00ba088b062880c941d1206b08129c1a940022009d04468046c018200c3035981aec0d72015f03748080c040e0729035581a7c1c660c33003e808bc044e005b03ad829ec0846094304a7820ac0d620d1b059c804440e66105903448094a078b0ecf031e81acc07ae) (ReplayFast.packedGroup 0 0x17607360075039481a6c0d5a06a1034e821c41f2e0cc9034c81a94013a))))
def a4 : List (Nat × Nat) := [(46,0xafc0f807803a01c00cf06483181720b405702a413209004382000f207603881a40c205802b814009c04802080e006e0340140044018005), (58,0x78026410e08002080d0050021), (75,0x78026410e08002080d8068028), (144,0x1e00e806483001680a0048822010e080028010407003701a00a0040010), (239,0xb88380192099048821c100079028013c08203801b80d0050020), (297,0xf0070037818c0c005b02d015c08003c81d80ea069027011008203801b80d004c024010004401e005), (345,0x78033810007103701a00c2057028013c09200e), (454,0x14806401a00b0057028013c092005), (458,0x78033810007103401840ae050027812405e00e), (470,0x7803a01920b904c824410e0800240104068028), (482,0x1e00e8064826412008704001e40ac04802080e0068028), (492,0xe006a03301800b403c81840a004101c00d0040005), (680,0x3fc1d00b005782a414c08e044021c05c028), (694,0x2f00f805a02000d006102b80e006e034), (734,0x178074833c172099047021c10006803080dc068028), (746,0x6a82e01600a9050026412208804380a0030010), (755,0x3541700a9050026412208804380a0030010), (768,0xcf05a029813208e044021c0ac034), (770,0x1fe0e805802bc152091044021c05c028), (780,0x2e00f007402d012208804382000d806102780d0060028), (783,0x16007403801a00c905a026411008704001e40c20500278120068020), (798,0xf0074032413209004382000f204f02080e0068028), (806,0x33c1920af0548258110087)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b035681a840d3a06a3043883e5c15a207a101778027405e2065f01b380d541e060361002e80084222a058900b081ac40a920ceb061982fe40d8202190113819d200430777076781a8c06c20763034d81a740d420f0301aa82b440d5a087107cb81aec1f8a11a3035c801d400b6009701778027405e207a103d581eec0f7207bd03948057c1c0a05490675830cc0d7e06c1010c8089c0042067505fc81ac40cce0a7b021981abc1a12027100f4819fe033206bc833ac1a840d7e06ad04cd81ee40f7a0241012282234185e0085038b81af40b4a04cb019283bac04a706b5078581ac200430ecf035d80bbc0d46036101aa8025c013a069b035681a840d3a087107cb801d4234606b900af830cc044e0ceb03608016c0a9206bf03948381417720fc5037481ddc06ce0ad1017881ee40f7a07630793800840d5e06d50333831040eaa0241012282234010a06bd07098169404a60673873f804320ccf06b9035883d4414f606b50331c34241075065f876782b440d3606ad035081a740d46087107cb81aec1f8a11a3035c801d400b6001b004b80bbc013a02f1032f822c205e30729016f80bc4216206e900af82ee40045065f876781aec00b6072908d181ae4012e007503dc80bbc013a054505fc81ac40f56069b035681a840d3a06a3043883e5c15a20e0302c481adc02be0e0f053a808cc0d7e0221038b81b04185e0e0b013e8190c0cb30c05035e4190e0f4207b903de813bc0b4a085b0615415161d9e11a3035c81ca40d3606ad035081a740d46087107cb82b4404760241012482234181a0085035f81af40a0a04ef03578055c1e4e02df070181adc031a01e900f3806f408450521819281b0205df07ab03d98016c00ea0097076781aec234606b9039481a6c0d5a06a1034e81a8c10e20f97035280d5405da0e0304bb80e1c0d6e06c10290836ac1c79001b802d801d4012e0ecf035d8468c0d720fc5039481a6c0d5a06a1034e81a8c10e20ad1035980514003606a503e380d5416ce08a103d5815140146038b01c480b7405de02250858829d40dd20cca82a2c1eac1d9e06a3035280d540f8e06bb08d181ae40d660145002d801d4012e0729034d81ab40d42069d043883e5c15a2054902a281af4010a04d904468090416220233036081c6412ee063d816e80bbc0aeb00230858415161d9e06a303d081a9406aa07c7034d81ab40d42069d043883e5c0d760729004b8016c00ea11a3035c81acc028a0e0505af813bc0a8a06ae82a4c1ca41b160a7882a2c1eac0f7207bd035281aec0d7206b300a281ca415a206ad035081afc08c606b502a38132c0d82021f00e182c4403d6023b0161830941e4e0a89058d80b740aea0b9a800dc3b3c0d3606ad035081a740d46087107cb81aec0e520097002d801d4234606b90359805141c0a0ad1004e8088c14ea023b012080b0c111a0c0d06178315c010a06bf038d81c5c0d7a005d0282813bc09ee06af07938006c16ce07bd023181ad40a8e04cb0360838f4213a0a89035b8309421520b1b01a180d1c10f504cb82d28303a098706bb058281b0208c706bf035d81ae4028a06ad03508064c1b3601e70211c1b04184a0324800dc3b3c0d4606bb0394801d4234606b903598051400b60223053a808ec15a20097034d81ab40d42069d043883e5c013a02410446802140d7a005d028281abc1e4e07cd061781ccc0e6a0707038d830340d7e023d0702833240d56069f034c8063c1a5a0ad9054580b840036037103dd80c0c0602034301a381164177a0f3d049a82444124e0a3105bf8064c0d6a022f82a382dd200bb08b1045080d84031d005b803a8025c1d9e06bb08d181ae40d3606ad035081a740d46087107cb83a3c00ba08b1045080d840d4a009d00c781acc1d9e069b035681a840d3a06a3043883e5c0d7611a3035c801d41d1e005d0450822c406c206a5004b80274031e077703b781d8c1e060fc5039482b4419920699002d81abc1e1a01570105833ac186606c1011780864044e042302c4829ec166a0d0902628132c0d6e018d00f4807dc1b260c0d058c81f3415ea06bf038d80db4068e05a5041f83baa084706b9035d8055c0e5206b10063839ec0dde06b50243830840a8e06bf06068046c16590271876781a8c0f9a06b9034d81ab40d42069d043883e5c060a042501a180d1c1a1204c5026181adc0f1a018d00f4807dc181a06bf04f18169410b6096b070582a52031f0145071a4016e012e0ecf035181a840d5a069b034e81aec1d1e0871002e822840d4a009d045881dcc0eee076f01b0823ec00ea11a3035c83e5c00b607cd05ea810e419d60c33018080c140d82022701a180d1c084a0d09026281adc04e206bd00428063c078b0c950446409c6087207630247826ac07e2020b03218308406720463080a4016e012e0ecf035181a840d5a069b034e81aec1d1e0871002e822840d4a009d045880d8400ea11a3035c83f140ec6072907cb82b44216206e900af833ac0d82005b035e8123c15520c21012981cdc181a0df3008d8384c1e960d8d03584094e1d9e0ad1085881a6c0d3a06a1035183c0c0d7206ad043881afc064a054502a381524184a06b5076b8064c1af9005b876781aec0d4606a1035681a6c0d3a0e8f043880174114206a5004b802741162036107cb801d4234606b90568842c402be0c330113808bc19d606c107e281ba40eee076f03b183c0c06b6072900428082c111a03c500fb809f4018200bf00c78097403d201e70561800840382005b036a81b4c14f60943012981ac41732071b0138806ac075b06bf0192c169416e1005d876781a8c0d760e8f003a8025c234606b9039481a6c0d5a06a1034e821c41f2e0ad101d080e8c0d7a0f0d010580eb42162015f031e81acc078a005d03e380d5405da08e5032681eac09b20325074481ac40846024101248223413c2009d07db4108e22260fb1062840176012e0ecf035180e840d7a06bb074780e8c1e1a020b01d680f1404ba11a3035c8063c0c7a06b301eb82b442162015f07e281ba400b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x161835f81ae40d5a06a10446830bc010a071b035e80c94184a01e700f5842b403060b8d035b401760d4a009d035d81ca40d460ad1035681a842162058903e681ac406da06ef03aa8054417f20549067580904048a06bf036082234185e0085038d81af40a0a032503578309416390021800d8016c00ea0097076781aec234606b907e281d8c0e52) (ReplayFast.packedGroup 1 0x5d802e8057c1c0a05490675830cc0d82022700b08090417f206b1053d83424098a01e9041d81adc215a06b500c682e3c0d5d))))
def a5 : List (Nat × Nat) := [(13,0xf006702e01320870400104068028), (16,0xf005c02941320870400104068028), (45,0x78026410e0800348104068028), (46,0xf0073038019e0c606002e01680ae052026412c08e04402000e2068030813808203e01b80d006002f0140098040005), (176,0xb005001fe0e6070033c18c0c005a026412c08003e014008203e01b80d0060020), (199,0x78030015c080038818409e04101f00bc04c020), (279,0x3f41f40f906a833417807c), (297,0x14c06e83501980b40360140068005), (376,0xafc0f0067830011e08704001c40d006102080f8040005), (402,0xff07e83e41cc0dc06102f014407c), (470,0x1fe0f907303701840bc05a02880f8034), (482,0x38018008003081780b005002080f8070020), (529,0x7e83e41cc0c205e02d014407e03e01840ba034), (561,0x5801f20f007303801780b404001f00d00550278124068020), (609,0x3f81e00b404001d80d806102780f8068030), (613,0x3fc1fa0f907603981c80d506102f014407c), (656,0x3f41f20e606e03081780b405101f80f8034), (674,0x5c41d20cf05e029813208704001c408203e01b80d0050020), (676,0x1e00c003e81c40d0061028010407c020), (698,0x2bf0440120050018008001c00c), (798,0x57e08802bc11e08702800c004000c), (801,0x1fe0fd07c83a81d20c2054829414407c), (812,0x2f00f805a02000d006102b810406e034), (817,0x16007f83801be08003081540a0020), (825,0x14c08003f41e80ec06602f00d8061028013408800c), (831,0x1f00b40308164092034)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad106648006c125e0729035681a840d46087107cb81aac0d3e019501968092403ee02010141830bc111a117f06fe81c5c0e6a009d004f808d40d4a021700e2832ec0d6e01630071800b404ba01808196c3b3c0d4606bb074783c340d7a020b01038080c0586008500a281a6c0d5a06a1034e821c41f2e09a904d381adc0d6201c501908460a058704890196407161d9e06a3035081ab40d36069d035d83a3c10e208a1035e8080c040e020b004283c34028a001b076a81ca41f2e06ab034f81a6408fe032d087f807140d6a0d0900ca820ec049201f70141830bc111a117f06fe81c5c0e2a073501618027c046a0321010b81ac41c360cba8196c3b3c0d7a0085035d805140d32069b034e82b441992001b049783b540e5206ad035081a8c10e20f97035581a7c01ca01b105ee81ac40eaa0b590376808ec04ee00bf0089808d4185e088d08bf8425c042e0735004f8452c197606b500ca837f2038b0ecf035d83c3408fe06a3035081ab40d36069d0747821c4114206bd01018081c0416008500a28006c1daa072907cb81aac0d3e10ff035a80654038a0c2f0446845fc0e2e0715039a8027c0586032103588386c134e0e67087780a0c042e114f036340c8608860afa8161c1c541d9e0699034d81a7415a20cc9000d824bc1daa06bb039481ab40d4206a3043883e5c216210fd075481ac422a6032d05ed407161d9e06bd023f8006c1daa06a3035d8051421fe06b500ca81a640d36069d056883324125e079f035681a8410e207c701b7801441142115b004281ca40d56069f0120807dc0186027d005f826a400ea09a7041d8079c16fe0dfd035880714184a01a303bf8205417b60afb043380c1c06420443079e82a641a3a0933036c81c64121e023504928085c15460913065d81b1c12420099046b801ec0d86055f048e81fac08e90021876781aec0d66014503518006c1daa079f034c81a6c0d3a0ad10664824bc0e5206ad0350821c41f2e0e0500108090404fa00bf008082fe4162208e1053a808cc0d620fdb036081afc0446071903bf81ad40d4a10fd0072820ec037601c7035b801dc0d7a016700ca80f0c0886115080b3c1af40d5e019300f383a4c170d007783e380e840b4a054d01b880db4169a0357027b8266a00430ecf035d81acc028a06a3000d83b540f3e0699034d81a7415a20cc9049781ca40d5a06a1043883e5c185e0717038a808cc047602470161843f40f9a07790072800840d82110b00508366c1612088d035a801dc22620af303578116401b20f370180800641dc50021876781aec028a0ad1039481a640d36069d06648006c125e06ad035081a8c10e20f97061781c540e2e0233011d843f401ca0ed503bc80a14048a0243039b81afc0e360e0503cf81b2c0d56069f001080e2c043206a501ab8118c0d5e00d90226845b40d7a0b3505f48066402ce0e408231c3b3c0d46079f034d81ab40d42069d04388277c16be06b5035e8269c05e208150358411361d9e06bf035d805140d460ed503cf81a6c0d5a06a1034e821c40b4a03250231830940d6a0fdb06518345a07170ecf035d8051415a20729034c81a6c0d3a0cc9000d824bc0e2a07170119808ec21fa00e5076a81de40d4607cd01228090c0e6e06bf038d81ab40d42087107cb838140f3e03a3004280db40d7a0801028281694064a06af06128118c01b206b508b683f6c19460f248010c3b3c0d760145056881ca40d32069b034e833240036092f035681a840d46087107cb830bc0e2a07170119808ec21fa00e503e683b540f3e0371001080e8c0146088c8072c3b3c0d4607cd00008039406e7044d0357400861d9e069b035681a840d3a06a3043883e5c0d760145000d83b540f3e0ad1039481a641992092f038a81c5c0466023b087e81f3406e203a3010c81a94164a0373035e81de4050a0737035f81c6c1c0a0021042a80e2c0ff607b1017881ad405fb113107a140bc6032a02ef868c8383200430ecf035d805140e5207170119808ec0e2a06a3000d83b540f3e0699034d81a7415a20cc9049781ab40d420871000c800840742037103e6815d200430ecf034c81a6c0d3a0ad106648006c125e0019035d805140e520717011980a140486023b039b81afc0e2a06ad035081a8c10e20f97070283b540f3e06bd0042808640d4a07c701b88008421620779003a81abc03320b8700b3c383403ce0a1d004bc059c0d690075876782b4421620779035181e7c0d3606ad035081a7410e209df035a8269c0d6210d9002dc0c9c17b50021876781a8c0f3e069b035681a840d3a08710568833240d320d1d001481de405fa0b3503578277c0d6a019504d38079c21e606b0800dc3b3c0d760729034d81ab40d42069d0351821c41f2e0ad108d181ae4012e0075002d8006c074203a3035e800840d6601450702826a40d6e01eb010c81a9405e20c2f038b81c540466023b012180bba05e30ecf035d8051415a20241005f80404046607190177c18f404e30317076783f140d3606ad035081a740d46087108348222c0d5e0583006d40866013a02230669407ae0d76035501b081a9400bb009d00c7400861d9e06a3000d80e840d7a03a3002d801d4012e06bb08d181ae40e52069b035681a840d3a087107cb82b440042035501b081dbc0eee06a5004e82234031e0241013e82fe4135a06b1035b8162402be0ceb061981b04044e0dfe8010c025c1d9e0021004e8028c014206a5061681b0200430ecf03518006c074206bd01d18016c00ea0097035d8468c0d720fc5034d81ab40d42069d043883e5c15a202f104468380c04fa09ad035b4006e00b60075004b83b3c0d7611a3035c83f140e52069b035681a840d3a06a3043883e5c15a2001b001082d9c0d4a009d01788017406e208b1070181ed40f9a0545035b842c402be0bb9011983c9c0e2e06af06178141404fa0658802ec3b3c15a2069b035681a840d3a06a3043883e5c0d760fc508d181ae400ea005b000d8025c00420b6703528027405e20763039483c0c06c2077703b98063c00b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a101d181af4013e06c1010f82862040306bb035182b440d5a069d034d81a841162036d0450801440f9a06a506ac842c2013f0ecf035181aec1d1e0145000d83b540e52069b035681a840d3a087107cb81af41e1a008501058081c040602c300e281ad41c22009f035f40716090a10fe804fc3b3c0d7606bd01018081c010a0145034c81a6c0d3a) (ReplayFast.packedGroup 1 0x4306bb0359805140d46001b076a81e7c0d32069b034e82b441992092f035681a8410e20f97001083a3c0402))))
def a6 : List (Nat × Nat) := [(13,0x3c01320870400104068028), (16,0x3c019c0b404c82000c204101b80d0050020), (45,0x3341920c205c82a41440a104c8248114085), (46,0x78030015c080038818409e04101b80bc04c020), (58,0x5801c00c905c82c013208504001e40c205001a00a0040010), (59,0x1fe0fd07c83781ae0c205782a41480a204c82200fc028), (75,0x1a80b403a817408a034), (114,0x7082641220710280104068028), (179,0xbc05802900f8070032016808003401840aa05001b80d0040007), (226,0x1e00e807003541920a904c82140a0048), (245,0xf006002d01520a704382000c204f02080dc068020), (268,0x780300100071034014009e04101c00dc05e020), (312,0x14806b829813208e04381e40d0061028013c068028), (353,0xf807803a01c20c904c82000cc064030813c09004101b80d0050020), (375,0x1780b003fc1fa0f8076038017808003c81a00c205802a814006e020), (376,0xbc05801fe0fd07c03b01c00bc04001e40d006102a814006e020), (382,0x7c03c01d20e606a82a4132091046022010a068), (400,0x3a01ae0cd06483081440990490244114048), (441,0x1c20d105a0244090034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f009a812c4114a059302c58158403af07dd03d1836fa026b0ecf000c81ae40d7600010357812240d46001b076a806c40d66014b0068816a4114e06ed03aa803940d32069b034e82b441992092f0003845ec0d7a008503cf81ca40d5a06a1043883e5c09c20c65025381ad422ca0ce30012800ec006a06dd0082804cc0b360225011a80904048a024708bf8212c021e012d080b811c40e7a0cc500eb404ce076a0b628082c266c0af2057b004fc0f2c12f50051876781aec003206b9035981a8c00360ed5000081abc0362014b0072803440d32069b034e82b441992092f00038122422f606bd03cf81ab40d42087108278414c0dea034503cb81e640f3607c708ad82244087e06b103aa81bb4013e036f002880dfc026206c10082829fa0263000700a581ca4043e0235011d808fc004a06d906e2404161d9e06bb000c81ae40d6606a3000d83b54000206af00d88052c01ca0699034d81a7415a20cc904978001c20a6079f035681a8410e207c7082781bd4068a079703cc81e6c013e036f01ba80dfc06ae00510068812241122043f035881bb422b6117b035e802140e520f970632816a40d6a04e102538459419c60025001f81b640676076703b580fb4202e055305ab81f140e36057d07ec8166a013f0ecf035181ae400360ed5035d800040d5e01b10068812241122043f035881bb40f3e115b0072845ec0d7a0085034c81a6c0d3a0ad10664824bc0e5206ad0350821c41f2e0e8f0278813e407c20be10697846440476023f001d80cec004a0309036d81b640d6a102506e28408c0d82047302d48266c118a0021828c8166a00330ecf035981a8c00360ed503cf81a640d36069d056883324125e06bb039481ab40d42087100a280084008600470020842c40f9a0779007280c0c0032009f010d81ad4020a03a1088e80db406e206af078f813bc181600d9077181b040262105708ad80dfc049e013301258165c0b32013504244092e0aca10e08099c20341d9e06c1035180e840d3606ad035081a7410e20d09012582dcc026603f902a68133a0497084903f48092a0267080d036081acc0b3e0b7302d280ff40d7e013300fec07f410e9024f876781b040d4604f701d081aec0d66014503cf81a6c0d5a06a1034e821c4151a0997010b83424049e059f02d281afc14f20249043a4093e113205770125c0c1c132204ce810bc165c0b320899009ac15ac14ee0f188098c1b040d6606bb035681a740d3606a103cb81e6c05c60a9d0352815940ad602230779404be1de2059c8082c3b3c0d46069b035681a840d3a0871000d83b540d7606b300a280084008600470568842c401ca021b035a8027c0f9a0779018183bf40072003d03cf81ca41f2e06bd004280654020a0c71035f804bc102a0443086e824141e7a013103c380b8c217206a503e28088c0e360e5d053a404c60d32069b034e82b441992092f035981abc01b206bb039481af4010a0c71035f8205400320ed50356829ac0d5606a1034f8415c126a091104938245412460917048c81b140d8e103f08a082e1c019203d3086682bdc0f1a092b02018026422fe03fb0629804d40262024b0551404be020a0ecf035e81a8c0d3606ad035081a7410e2001b076a81aec0d66014500108010c008e0ad1085880394043606b500ca80214013e07cd03bc80c0c1dfa0039001e81e7c0e520f97035581a7c0d62045903aa82fe4033e03e701f280f84160e02410124807bc10d60f19012f845fc1ce201c7035b83cf408e60a3103cb82b12020b0ecf035e81a8c0d3606ad035081a7410e2001b076a81aec0d66014500108010c008e0ad1085880394043606b500ca80214013e06990664824bc0f9a07790181800640072003d03cf81ca41f2e06ab034f82c9422220051060582a04042e0a7501208091c0492028508bf826b40d6e0eab0738837f42286026d070681afc146206c102af8096c049e0927053f832ec12220d090264824d4025e0f3d0082843740d61021b83bc81f340f3e113106424085e00360ecf035183b540f3e0ad100108010c2162069d035081ab40d360b25043881f342222004703bc80c0c0d320cc90497801441502009f035d81acc028a00e5001c800f41f2e0223035280b8c06ae0217035a844c415e60e58810bc1af4010a06bb0359805140e520195010b8093c0ea20900810bc1aec0d660145039481af4010a0195063881afc044606a501ba8087c0d820699034d81a7415a20cc90497800640d5a0a6b035581a840d3e0217038e8438c0f8a0f3d03ee824d40f1a091104938245412560923004c8245c1bf6091f026080cb2042f0195010b8086c010a01450394808cc160e024101248095422fe0e71065d4027e1d9e0699034d81a7415a20cc9000d824bc0d6606ad035081a8c10e200210021842c4008e07cd076a81de406060019035d8051401ca00390020800f40f3e06cb039483e5c0d56069f074782cac164a111101d080e8c00a206bd078682a0404160207010182fd421b20a2303aa81ad4032a019f004f8088c042e06a5017180d5c071601ef00fb80a0c22fe0dfd04a4832ec20ea10ed087881ada071706bb0359805140d7a019503948242c0d820699034d81a7415a20cc9049780064181601bb00e381adc065a05bb081e843dc157a0a328196c1acc044606a501ba81b040d7a0699034d81a7415a20cc9049780064181607290356829ac0d5606a1034f829fc0aa6025f05ab8438c0f8a0f3d038d81f74126a091104938245412560923004c8245c116e0919012581b1404030aa303634027e1d9e06bb00108011c0086069b035681a840d3a06a304388006c1daa0ad1085881f341d1e0b2b01d083c3421b207550359805140d7a03a3002083e5c144606b500ca803940e52019f048581b0404060207010581e7c164a111103bc80c0c0d320cc9049780144150200190605800e4007a06ab034f808d404820247012480a14055a117f0435807bc1ce20dfd087b81adc038e0cbb023f829fc0e8201050462804c407960c5c8010c3b3c0041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad10664824bc000e048908bd81af40f3e06ad0350821c4026a00e3027080414169900e382d481abc0d660699034d81a7415a20cc9049783b540d5a04b1025f812f40d6e1017041f8038c005a025d01f68313c078e0225035a808fe0316082c809ac3b3c00360ed5000c81ae40d4606bb000081abc036206b300a5803442086117b035e81a740d36) (ReplayFast.packedGroup 0 0xe3800081abc036206b300a5803440b521043034c81a6c0d3a))))
def a7 : List (Nat × Nat) := [(12,0xf0067026410006102080dc068028), (16,0x8003fc1f40eb06f02f815e07e), (40,0xf0067026411e08002080dc068028), (79,0x3d01d80e80728324148085), (113,0x3fc1e00e8073038419c0b605a02bc1520a004c821810a08003f01c40c004d02080dc068028), (130,0x3fc1fa0fb07403981ba0c90610290144085), (151,0x8003fc1ec0f007783981bc0ce05f02b80fc06e), (152,0x3c016c09004001fc0f2071036013c0820370130044018007), (153,0x7f83f41c20dd05f82bc12408a), (235,0x3f41f40f707982f81760af), (254,0x14f07002000fa06102f01540a0049), (256,0xdde07203881bc0c804f), (267,0x3fc1f20f607983b81d20de05f02e01480a004f026412408a04402140fc018), (269,0x3c01c00d5054828013209104402140a0010), (287,0xd606701e40ec06e02f015c0aa050027811802c00e), (293,0x7f83e41ee0e905c02d8140099047822006e018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a1034e81a8c10e20f970000845ec0d5e06bd00d881224086a013100aa8057c0d620fdb009a8226c078606b5035f83a3c12ca06b700c58080c2076003b001a800fc008a10248101c3b3c0006069b035681a840d3a06a3043881aec000206af021a8006c1daa01b10098805540d6203c304b281adc0912089b03bf82e24199a03ef05ed80c1c1d1e0135035f83f6c0d6a112f08bd81af40f3e072901d1802140d4e115b0352831bc0d8204b701018081e17fa019382aa8165c113206f500c94080e0ea60729028e8102c046e082101568311203270555044c8207c068a0311057482a1202630003076781aec000206af021a812240d46001b076a806c40d32069b034e82b441992092f039481ab40d420871006880394026a07550376804c400860eed068e82f7407d2011301e380f34136606b48098c3b3c0d46001b076a81aec000206af00d88034402620003021a8122422f606bd034c81a6c0d3a0ad10664824bc0e5206ad0350821c41f2e019303538080c007e00450448812bc12a604b7025c800b40d821051005080cec0612076b035a83d2c1d1e0dfa8101c3b3c0d76117b035e8064c0d4e008503518006c1daa00010357806c401a2013503768039400060435024481a640d36069d056883324125e0729035681a8410e20f9707768347407d200bf008980f1c111a06b50050840bc0d81019387678006c1daa06bb000081abc0d4601b10068804d4208600e500988000c086a048908bd81af40f3e0699034d81a7415a20cc9049781ca422b606a50002804f41122035101a28338c19ca023b036082bb40a3a0c50809ec1a940d76072904a9812dc097606c105088088404ae0d408098c000c1d9e06bb000081abc086a048903518006c1daa01b108bd81af40f3e0699034d81a7415a20cc9049781ab40d42087107cb8052c01a200e50821804d40eaa06ed009e804c40736115b035283044007e0045053b82244083603ee8098c10d4091206bb034e81a6c0d4e0131004281b0401c6051b02d4812dc1b4e0c3d009980d1418e5013d87678006c1daa06bb000081abc0d4601b100a580344026a00e508bd81af40f3e06cb034c81a6c0d3a0ad10664824bc0d5a06a1043881aac0d3e00430772830441dda0207010181a940586001988ad81a9a00070ecf000d83b540d7606b30001804f402960019000080344026a06ae800cc04f41d9e001b034d81ab40d42069d0351821c400060fdb035a81acc0d320ad10664824bc1daa079f000c81a9c22b606a5000a80e6c0d760729035c8010c046a06af059a8064c04aa07cd085183a3c04b70d9707c740956166a014b06f183564049f0e8f0123c2a2c11610235809e83b3c0d720043035d81acc0296001b034d81ab40d42069d0351821c400060fdb035a83b540d62077f03cf800640d4e115b035280e6c0d320ad10664824bc0e5203c308ae808ec0492023506ac81b6c1ee50235876781ae40d46039b035d81a6c0d5a06a1034e821c40f9a04430851844741d1e06bd00ca83a44044b115504f9404f61d9e001b034d81ab40d42069d0351821c400060fdb035a81ac40d660699056883324125e0ed503cf800640d4e115b0352800540d76022301cd81ca41f2e10b103e6838a421460371035c83a3c06be0145053a808f4048602470031804f41c6e10d9010fc0d0c20ad013d876781a8c1daa079f03538456c14220bf7035d81acc028a039b034d81ab40d42069d043880dc421460801074781dfc0d320ad10664824bc0d4a0015011181abc211600d900c9804b4170e01bb00e380f4c0d6e0f1902ae80c6c072e04730240824141d3a052503ea8342c20c50003876781acc0d32069b034e82b441992001b049781a8c1daa079f000c81a9c22b606a5000a81aec0446039b035681a8410e20755009e82f0c0486024701248000c216207cd03bc80394214606b907478087c0d5e00d908d6845b4025a0b8705f4806ec215a0193035b81ad40612101a810fc3b3c0d7206a303e680e6c0f3e069b035681a840d3a0871088e844c40d7a06b500cf8269c10d60047002080146130206b68001c3b3c0d46001b076a81e7c003206a708ad81a940d7606b3009e81d5417860249011d81a640d36069d056883324125e0729035681a8410e206ed000181ae400860ad3068e82cd40f9a077903578277c223a06b504d381af2000706ed076781a8c00360ed503cf800640d4e115b035281aec0d66013d03aa82f0c047a0699034d81a7415a20cc90497800540446039b039481ab40d4208710000845ec01ca06af035e83a141822048906ab8000c0db60043001d800d4008a0a27053b8018c1f7a1017005581ad407da0e8f0812400661d9e06b303518006c1daa079f034c81a6c0d3a0ad10664824bc0d7606ad0350821c41f2e0019035c8000422f606af035e806c4010a014b006880394026a075503768038c22b60131002881b020263000700a581ca4043e0131011a81b6c10d900e3807181aea026b10330358401461d9e06bb000c81ae422f606bd004281a8c00360ed5000081abc036206b3034d81ab40d42069d043883e5c0eaa00510071c1a9422fa0db48028c3b3c0d460019035c8006c1daa06bb000081abc036206ed03598052c01a205a900288410c01ca0699034d81a7415a20cc904978001c22f606bd0042812240f3e0729035681a8410e20f9703e3804d401c6036f0747813c409f20be10697846441336023b0123800ec006a0025036e8089409c20c6505a6804cc0d6a059b08128146411890225825f82294025a07a30111825da026b06ed02d48052c0e52035101a2834741822083f011d802fc18a2088d01128028c1686101e8071c3b3c0d460357000c81ae400360ed5035d800040d5e01b103598052c01a205a90821803940d32069b034e82b441992092f0003845ec0d7a0085024481ca40d5a06a1043883e5c01c60e8f027c834bc06d2119104cd800ec006a0fbd019b81ad4005e0e210812804cc09620313078d82d3201c70ecf000c81ae40d46001b076a8038c0d75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x131035c8000c0d46001b076a81e7c0e52069b035681a840d3a087107cb82b44032a0d7f00d0842c421ee07cd03bc80ab4055602a5047a8307c069a034301a381abc173a01ed00f3830bc181a0439088e80e8c02a206a705fb822740b76036d035882e240d4a0a1107478333419a205550684834e20263000307678006c1daa06bb039481a6c0d5a) (ReplayFast.packedGroup 1 0x8d61a2a0241012482e7404d201e68101c010c008e021b08584062e1d9e06bb035f81d4c0e6e))))
def a8 : List (Nat × Nat) := [(1,0x3c019c0990400104068028), (12,0x2d015e0a404c80d8068028), (40,0x1920b805b82d01400990440158068018), (113,0x7803001680ae04001b009e04101c00dc068011), (152,0x3c01c20990400104068028), (154,0x3f41c20c905a0214098034), (158,0xf0070837c19e0b405702000f204e0268104068011), (197,0xfc078026410007902a8104068028), (201,0x1fe0f307703841bc0be05c02dc13809904902280fc036), (257,0x2bf03c01c00d505482641100850308140082021), (259,0x1fe0f307703841bc0da05c02dc13809904902280fc036), (271,0x6702b8142099048823c10c00e), (274,0x5801c00d0066831016808c04001f00c205802a813c068020), (282,0x17107e03c01c00c004001f40f207103401840b805002080f0060020), (291,0xaa80e805c02a411408801780a004e00a), (295,0x15501700a904502200e206901780a004e00a), (301,0xf006402000e206802c013c0920200088038010007)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad0568821c400360ed50001804c40d72025503cf81aec0e520f97066481a64043a06bf039b81d4c030608fb01b6822c40f9a0a8b08588057c1b120d5903608089c0d6a009303588076c1ee60b35011ac23cc0d5d01db876781aec0d72015f0351807cc10c6115703574024e0342015f03a981cdc0e520ce300f9802fc053e0845041d82194173a0c2f005c80a6c012606fb039f8342403b601d48113c3b3c15a210b1035183b540f3e06bb034d81ab40d42069d043883f6c143a0af306718044c1671021d876781a8c003206bd01d081a840d36069d035682b4410e2001b076a8000c026206b9012a81aec0e520f97066481a64043a06b507ed8327402a206c106758093c1a69021d8767800640d7a069b035681a840d3a06a3043880e841b320ad1000d83b5400060131035c809540f3e06bb039483e5c19920699010e81d4c030601a101b6822c40f5207cd0545842c402be0ceb03608153c02c610e70358842b41d15021d8767800640d7a069b035681a840d3a06a3043880e841b320ad1000d83b5400060131035c809540f3e06bb039483e5c19920699010e83a3c06da08b1058781ea40f9a0a8b08588057c19d606c102a780c9402c610e7061281ac4215a07550745408761d9e0019035e81a6c0d5a06a1034e81a8c10e203a106cc82b4400360ed50001804c40d72025503cf81a641992092f035d81ca41f2e0d3503608153c043a036d087381ea4215a01630780408760d760729069a81b040b4a054f035c81ab40d3a069b03508141409ee06af04cd83b9c10b206b105fb80ecc075e10cf069682bdc10b60227059980fd4161901838767804c40d7206bb000c81af40d46050503578055c1d1e06a1034d81a740d5a0ad104388006c1daa0003012a81ca411c20249043181ad41fb6030900d38423c03ce08df00c18062e177e06b680b1c437c1c16085a800cc3b3c0d42069b034e81ab415a206a304388006c1daa0003009881ae404aa079f034c83324125e06bb039483e5c03160235035881dfc102a00190858816240f9a0433017380ba405ca106b0352839ac0fba07c503818095c0d4e016307478444202c70ecf034d81ab40d42069d0351821c41f2e06bb039481a6415a20cc9000d824bc1daa0003009881ae404aa00190858808d40d620589017380ba40d4a079f03bf81f34031608150219841ac05ca0e6b03ee81f140e060257035381e9c0fae0ecb02e28177415de05c707ed81ad40bc60d3503608058c0d5e0157010e4095e010a009d0027837d41119021d80ca81ca41d2205fb03bf820541cd6079f03ee81f140fb205e103eb81e2c10e20f9702e18176c0736111102f580dc406ba0a8b02eb8087416de03d10284815a413c5021d80ca81ca41d220633031b818740bde063103038183c0c16081503bf817fc0ba6061b0312817c40c76030b03b580c7c065205c902fa821a421ae040702e7817440c2201e701fb810540822040d0209838140bfa0603053f817e40c42059b02f2815541a96056702ae815fc218e062b0317818340c52016b8304816fa02c7081503cf821c417b6107b0193810440826036d01b8829fc09e20ccd02aa83a5200330ecf009881ae40036069b035681a840d3a06a30438808d41fb606b500ca83b540d62077f00c582b440006025503cf81b2c0d320cc9049781aec0e520f97035581a7c02be0257013381f340866001905ed80f0c1712030701858435c03ce024900f9807dc03fe0e050119829d40d4e0717038c81d340ea2115b0888802e4127e06a505088333417ee000500538026c014a021d011381d0c0aaa0029065d8252c14fe0b3508378131402d60163035b4006600060ecf011a81ac404ce0433012b81aec026206b900af8006c0d3606ad035081a740d46087107ed81ad4032a0ed503bf8062c15a20255034c83324125e0729035782cd400320b87007780f4c0dc610d700f38092403e6028586ca808ca00330ecf034c81a7415a20cc9034d82cd40d760131035c8057c0d4206ad0351821c400360ed50001809540f3e092f039483e5c0486010106cb808cc000a07170352830bc00310267812b83b3c0d760131035c8057c0036069b035681a840d3a06a30438808d41fb606b500ca8062c0d620815076a81dfc15a20003012a81a641992092f039483e5c04ce0233038b81c641a3a01f3005f8079c016e0c250047821a422b203c306c181aba04cf06b1040a81dfc0d72069d0568833240d36069901248079c184a086901e183a7c0d5d0257876781aec026206b900af8006c0d3606ad035081a740d460871011a83f6c0d6a0195076a81ac40efe018b05688000c04aa079f036581a641992092f039483e5c0d56069f07478082c0d5e042d05ed80f0c22ae089b04798259c061610d7019581adc03ce08b501b68228403fe07cd035283474000a0a8b038c81c542232088f01338446a046b0ecf035081a6c0d3a06ad056881a8c10e2001b076a8000c026206b9012a81a641992092f035d81ca402a20257037680a140ef20d1d0754808ec0d6a023505fc40a161d9e06b9035d805440d460ed503cf81a640d36069d056883324125e06ad0350821c4050a06b500ca8067c134e0ea90611807ec0f9a0e8f010580db40d5e0d3707a580cac16dd0285876781ae41daa06bb034d81ab40d42069d0351821c4046a0c1303578066421d502578767804c40d7206bb00a881a8c00360ed503cf81a640d36069d056883324125e0729035681a8410e210b103bc8095c0d6a023508988287417f206af0121809a603320b86812bc3b3c0d42069b035681a740d460ad1085881f3400060871000d83b540ef208f5009881ae404aa079f035d81ca41f2e019500cf8308c1d1e020b01b681abc0746032705ed82dbc079a10aa812ac010c008e10b103e6808de0ef208f4811ac3b3c0d76023703514062e1d9e0131035c8006c1daa06bb034d81ab40d42069d0351821c41f2e0ad1035f8062c0d6a0fdb00a88080c046a023787478082c038a06ae811ac069c02a207370394808d417f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x131035c809540d320cc9049781aec0e520f97004981a9c013a004f00ed81f341baa024988588057c009e009d03948060c158607150060830ba044f06bb0568842c402be069d066481a6c0d320e8f028282ee40d5e021d859a83dca03b706a3076a81e7c06da0371027782aca030710b100af843f201270ecf0351800640d7a03a1035081a6c0d3a) (ReplayFast.packedGroup 1 0x127c08ec182a115e8049c3b3c0d460019035e80e840d42069b034e81ab415a20871000d83b540006))))
def a9 : List (Nat × Nat) := [(12,0x3c013208003c8104068028), (73,0xf0057026410004101a00bc05000e), (177,0xff07e83e41d00e606783341840b805b82a8144078), (181,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ee07603ac1d40e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100d2), (193,0x57e08802400e20610180080018007), (197,0xf905b82d01320940440158068018), (237,0x1f20b805b02d01600ae0440218068028), (270,0xaa811004802280a0049017808002200a), (275,0x1f20f007483001680a904802000c204101f00d005e020), (282,0x7c83a019e0cd06102d01440990490228090034), (283,0x33c1840b00510280124091045022010a010), (292,0xafc11006002b81200800388184082037017808001c007), (295,0x8883c01d20cf06002d01600a904402000e2068030814009204101b80d006002f), (298,0x2bf033c1840a905102481140880428184082021), (299,0x6002b810007902080dc06002f015008001c007), (308,0x14806401e40d00610280124088007), (322,0xb804401e008003881a00a0030010004401c008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e903b28006c0e42002900378066c04ce0061035e813ec222208b1035380d8420390269876781a640d3a0ad1066481ac402a206af034d81ab40d4206a304388000c0f9e01df072182cd4002e09310374800640eca001b03908088c001e0ad300cd8099c00c206bd027d84444116206a701b0840aa04cf0ecf034d81ab40d42069d0351821c422c2037101ad81a9a03bf0ecf00a881abc0d3606ad035081a740d4608710001800640f9e001703b28006c2346072107cb81db40ede02df04fc81acc0446019b0458813ec0a0606bd00cc839b40d8201df004281a9c047606b702ae82c7c01520d290695808e2047701bb006b821fc135101df83908088c1cda06c1035e80624233e00a9035380e4c1a96055d0136827140d6d018983908062203370721076781a6c0d5a06a1034e81a8c10e20f9701d080e8c07360f0d03538027403130d29061d405461d9e069b035681a840d3a06a304388000c003207cf000b81d94003611a3039083e5c09fe111103538027402a2065b072181dbc05be09f9045881acc074203a3011181af41a52020b00ef808e202a30ecf034d81a740d5a06a10351821c4000607cf027f844440d4e001903be81d94003611a307cb8293c064206b5035b8062400b6015107b18066c113e08b103d081ddc1dae06bd0042806341c22088d00fb820ec03ce0b85033583de415f206b280cdc000c1d9e06a3027f81a6c0d5a06a1034e821c41f2e03a101d180cbc0d7a088d04d5807dc02af0b850359405461d9e069b035681a840d3a06a3043883e5c0ede02df045881acc074601bb05978223200b704ff03e7821c414aa0e4304fe81dbc065e08b0800dc055c028a015f00a881abc0d66112903584005e1d9e06a3000181f3c0d3606ad035081a7410e2079f03bc8005c0d62001b00ab8441c0d5e005b05854006e1d9e069b035681a840d3a06a304388000c002e06b1000c81de40f9e06990568833240d9610bb022482a0c0ec60fdb035a820440f3e072107cb803940036036d088882c94074203a3054582acc0d7a0e11069f820140d7e0131887a81b02003700e5076781a6c0d5a06a1034e81a8c10e20003000b81ac40032077903e781a6415a20cc90365842ec08920a8303b183f6c0d6a072107cb813d409fe04fb02768140c0a66052b035e83be40262018d00cd80c140036079903cd80b940d66022307368357c0d81001b87678005c0d62077903b181a6c0d5a06a1034e81a8c10e20fdb035a80394000604fb035e813d409fe04ed0281814cc0a56013100c68066c21ba044903e780c140cee0ef90357800640d320ad1066481b2c21760a83040881e7c20ae096b08678006c1cd6025102a58193c142200a703ee82da203370017007283b3c0d460003027a813fc09f604ed0281814cc0a56013103b181a6c0d5a06a1034e821c41fb606b5035e806340cee0ef9035781ac40032077903e781a6415a20cc90365842ec08920a83040881e7c0e420f9701a180d1c12d610cf01288152c0fe6081700cd81b0414220221000d808ce1cda06b280cdc1c840cf205a106468342401520ea3041d81f1403ee0c0680c6c35fc0d7d0131876781d8c0d3606ad035081a740d46087107ed81ad41df206bd03578000c0d62001903bc81f3c0d320ad1066481b2c217604490541820440f3e0a550721841ac06861057000d82844014e00a9084f81e34026203d3072a81afc219e096b03ee8094416d2054a8098c3bd4080e096b0049c10440b35001b800183b3c0d620811039081a8c0f9e069b035681a840d3a087107cb82b4419920699071f81afc1cd6096b03ee81f140b0e070306128095c03ce06a7068280e6c22e1001980218011c14a9001783bc83b3c0d46000303e781a6c0d5a06a1034e821c402a200e5000c814d4002e0043002383bf200330ecf034c81a7415a20cc90365842ec003206b3000a8088c02a2075503bc81a8c0f3e0721000181f3c0d3606ad0350821c41f2e036d088882c94074203a3035382a2c013a006304fa808f400860047011c823741e19001980a8803941d9e0699034e82b44199206cb085d81de40d46079f03908000c0f9e069b035681a8410e20f97012a810f41506001701b684444164a03a101d181a9c151606bd004e83414111a09f504d380404046206b5050e8304c04d206ae800bc05440eaa0ecf034c81a7415a20cc90365842ec0d46079f03908000c0d3606ad0350821c41f2e04f50297813fc09f604ed0281814cc0a5606af035e80664235a0b870121807e402020239055b8079c03d20221035f830940d82099b068482d3c14b6059a8001c3b3c0d3606ad035081a740d4608710568833240d3206bb03948006c1daa092f03cf8000c026206b9000c81af40742018d03528024c0dae0005000b81b8c2162058903e681de40d62111d01b681d5402a206af0747845bc0465018d876781a8c003206bd01d081a840d36069d035682b4410e2001b076a8000c026206b9012a81e7c0d320cc9049781aec0e520f9708ad82d7c114206a7035783a3c09de04f700ab8381404ce0c2f038d81c5c0e2a0737011981afc0476024301228060c0ef202c30849846b40d6a0b8701848121c0a8e0af300cd8063406720335008681adc0f2a03470612825ac08ce0f5302c240b0e1d9e06a303e381a6c0d5a06a1034e821c40d6202ad840a8093a04cf0ecf035181f1c0f3e06bb034d81ab40d42069d043882b44048200bf0119829e417f2071d038c81afc0d62018303bf8093e2002043308668089e0686034707354024e1d9e06a3000c81af4074206a1034d81a740d5a0ad104388006c1daa0003009881ae404aa079f035d81ca41f2e0cc9034c8024c0f8e115b05af8228406e206a7035783a3c09de035901c080ddc013a015702a48089c0ef2024f0133830bc0482023305fc81c640d620589059a800a204cf0ecf035f81aec02ae06a303cf81a6c0d5a06a1034e821c40e360717038381c540f8a0233040a808f4048a06b10036846b40442042300864093e0d760157074781ca4049d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad1066481ac402a206af034d81ab40d4206a304388000c0f9e01df072182cd4002e09310374800640892081103b28006c0e4200290174842cc044206c1018981af404cf006108b08099c063f039b035340c4e0f9e04fb087440ba61d9e069b035681a840d3a06a304388000c0d620019034c82b4419920151035781f3c03be0e43059a8005c1262) (ReplayFast.packedGroup 1 0x329800181f3c003611a307cb80e8c0736088d0353807dc04fa010102de807a401de0541033580f7415f102e9876781a640d3a))))
def a10 : List (Nat × Nat) := [(1,0x1e00990400104068028), (11,0x2b813209104282000e206102080d005e028), (12,0x3c419a0910440184082021), (13,0xb4058024411008703881840a2034), (45,0x1e20cd06483081520a204c824812208a0438120050010), (73,0x10007f83e81dc0cf06582f811e07e), (152,0x1fa0f107703b01d00d005a02c00fc034), (168,0x66832415c09904882000e206102080d005e028), (171,0x5801c00ce05a02000f206102b80d0040011), (196,0xc005702000e206e034014008203e01c00bc04000e), (198,0x1f80e005a01e40e206102a8104068011), (205,0x1900b90570264100071037014008203401780a004000e), (239,0x6682b813209104782000e206102080d005e028), (275,0xfd076034019e0cd05d0284132092048823011404c), (281,0xe006703001680ae04001fc0dc06102c014008203401800bc04000e), (285,0x70033810007903701840ae050027812404000e), (295,0x1fa0ec06783341600af0520264124091046022811004c), (307,0x8882d01600ae054826410e08003c81c40c204c02080d0050011), (308,0x570264122080038818409e04c02080d005e028), (342,0xfd06783341600af0520264124091046022811004c), (353,0x1fa0cf05782901320910460130068028), (372,0x570264122080038818409804101a00bc05000e), (393,0x3fc1f20f107703b01a00a9), (399,0x1720b4054826406c034), (404,0x3b81d80d006783201720b4054826412208e044021c10007103401840b004e024810407c0340140080022008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8710568833240d320f73067182cd40d6206af027f82f6c0786044100b0c2c2c0213032b01f44017e00860721000183b3c0d460ad101aa8017c1e4e0011027f81aba00bf0ecf03518000c0f9e069b035681a840d3a08710568833240d3200bf001181a9c0736110908ad844440d5e04fb059a81af4056e00608011c000c1d9e069b035681a840d3a06a3043883e5c013a088d01d180214116204fb035e4005e0e420ecf03518000c0f9e069b035681a840d3a087107cb82b44002e10b100218057c00be11110353802740212076308d18004403e6006f005f830bc111a0c0d038380e8c15b208b1035983c0c06c2077703b9801a402c210d08008c3b3c15a210b107e281ba40d36069d035681a840d460871000181f3c222206a7004e8010c0e420f97001183c9c0022000f035781acc086e0a2b051780f5c215a048f035b81af4010a088d00fb807a4021701bd00e08371c0d810109876781a6c0d3a06ad035081a8c10e2000303e78017c222206a705688005c2162004307cb833240d320ed5049781e7c000a116101244017e1d9e0ad1000b842c402be0043039081a8c000607cf034e833240d5a069b034c814bc09fe04fb0281814cc0a560535035781af400020b3500cc83dcc03e600fb00f48079c01da00ef002f824bc000a0f8f056d803840dce06b3035b8131c084a042b082a81e240f32019b03aa82aec02160109071881afc20ca06c10133c15cc0b35019b876783b540d3606ad035081a740d460871035883f6c0efe03d3035a8435c0319005f876781abc03320699034e82b44199210b1034d82cd4008606a3000181f3c1f8a0cd701334005e0e420ecf03518000c0f9e069b035681a840d3a08710568833240d32001703b2824c42346001b002f81bbc0eaa026900cd819940086023d027f8140c0a56053503578031c166a019905c0807e401f6011d00f482fbc15a60111033580b840d66038b83308109a047b0ecf034d81ab40d42069d0351821c4000607cf000d8468c0eaa0e69035a81c841f2e1111035380274010a088d0120807dc044206af05268113c0c3e06b280efc26a40d6d019b81348017c1d9e069b035681a840d3a06a304388000c0f9e001703b28006c234606990568833241262072107cb808f403361111035380274010a088d0120807dc134e06b501bf8088403be0e4281bfc3b3c0d4607cf034d81ab40d42069d043881abc089e048505e2408860eaa020b0731808e40d7e0221011181b0406ef06b30122c169c087a0abe80cdc08f404d2005f03aa83b3c0d3606ad035081a740d460871000181f3c002e0765000d8468c0d320ad10664824c409ea052f027f813b40a060533029a81abc20d6024501a18066c02a2030107348398c0f7e035e80cdc09a41d9e06af00cc8017c0d32069d0568833240d36001704988031c0dde06ad035081a8c10e2000303e781d94003611a3039080b7c13f201df03598398c1ce60223035f806ac0336096b07da82a5a048b0003029a83b3c0d4604ff03e781a6c0d5a06a1034e821c41cca02ff042981acc0f7609f901118066c152d023d81348017c0eaa0ecf034c81a7415a20cc9034d8005c126206ef035681a840d460871000181f3c0eca001b08d181c84008e0019073281acc0446023d027a814bc09fe04ed0281814cc0a6a06af011c841ac10a609f1006380664048a02db07398285c033e035f835f80cb61eb606b4811ec000c008e02e9076781a6c0d5a06a1034e81a8c10e20e6503598088c00320269002f81d540f9e001703b28006c234606990568833241262072107cb84444165606a701d180274065a076f04fc82c940f7608dd0786808e4047a0241003280d760e0e09988196c02740d3a069b035081ab41cca06b3037781a8c0f9e001b039080c0c10a607bb0227814dc06de06af078680d84018e019907398392c1d6a01ab070681afc18620adc8174c3b3c0d3606ad035081a740d46087101d0813ec1dbd0269800183b3c0d3606ad035081a740d460871035e80e8409f6026900218011c1dbd0269876781a6c0d5a06a1034e81a8c10e2000303e78017c002e0765035e80e8409f608b103b780544222206a7004e81dcc06c20f0308bb81bf40eaa0699056883324126206ef000d8468c0e420f9701218192404d206b3017481abc018e0e7b059a81ad4090e0bcf019c81afc0c7e0937060640ba6091e065b0515409a61d9e06a3035681a6c0d3a06a103b280e8410e204fb045880d840d320ad10664824c40dde0223000782edc00c60b35011e81abc18d2044f02478338204870ecf035181af40742069b035681a840d3a08710001813ec116208fb037781f3c1f2e0ad1018084484087a06af03598031c1cf606b5024382f3c0d7e0c0d008d8285a02a3066507214017e1d9e069b035681a840d3a06a304388000c0f9e001703b28006c234606990568833241262072107cb81ac40efa0449000c805440d5e01df072180c1406860347013481acc05d2005f01948090c0d7a03a1027d845dc222208b103dc81e841e06032d071f81ad41eca048701fa81fd40a860881061080cbe07720f668196c1ac41022069d034d81afc0b620e6b02a08143417a50243876781a640d3a0ad1066481abc0d360b35035681a840d460871000181ac4003207cf000d8468c0416019901968090a06530811076781a8c0f9e069b035681a840d3a087108cf82844015206a701cd80d6c062a111101b8829b40f560a0105434090e1d9e06af010581a6c0d5a06a1034e81a8c10e20f970446802e4010a07170353808e419e20231812183dba00bf0ecf035981ac40efa069b035681a840d3a06a304388000c089207cf018280d1c068606990568833240d5e0e43059a800641022001b08d181c841f2e023108598088400be06c1018981af403320329019682234181a00b9004281afc0e3606a704aa8255c06b60315088881fdc2329032d83be8204403ee010100f3803b40cd20e008194c3b3c0d660699034e82b44199206af034d82cd40d5a06a10351821c40651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24100fb8030400da070b011c8140c114203a1035e801d41e19019b876781a6c0d5a06a1034e81a8c10e201c0802fc000c002e0687039083b3c0d3606ad035081a740d46087107cb82b441992069900218057c0c96005f076a824bc0f3e000508ad81a9c013a019b005f82234038303a30042845dc0d79019b876781a8c0f3e069b035681a840d3a) (ReplayFast.packedGroup 1 0xdb0687039083b3c0d4607cf034d81ab40d42069d043883e5c15a20cc9034c83b54125e079f089d8456c0d6606a700a28088c002a009d00278066c111a))))
def a11 : List (Nat × Nat) := [(8,0x110074038013209004382000c205002080d005e028), (11,0xae04c82000e206102080d005e028), (17,0x2800a604c820008203701a00bc050020), (47,0x9904001c40c204101a00bc050011), (54,0xf1057826410c080038818408203401780a0040010), (132,0xe806803241880b904c8254110048), (133,0x3c41a00cf06302d011c06102f815c09c034), (168,0x78833416009104702200e204d), (176,0x7883a01a00c906203081520a4051026412a0920450220090028), (205,0x78829013204101c80dc068028), (239,0x5801c00d605a02000f2061028013c068020), (272,0xb803c41d00e006602d016009104001e40e2061028013409203401800bc040005), (280,0xb883200d0058028012408c005), (286,0x74033013209104382000f2071030813408203401780a0040005), (289,0x1cc0e006602b813209104702000f006c030814009a04101f00d00600280130080020005), (290,0x3fc1fa0f1074033c160091), (307,0x8003fc1fa0ee075837817c07e), (372,0x3e41e20a004c80d0050010), (404,0x1e20cf06682b813c09c04c824410e04101f80d005e028), (406,0x8003f41d80e607203081780b4051027813809204501f00a8034), (407,0x3f81ee0e6072033c19a0cb06002d815c0a504f027010e03e), (430,0xa003000c204101f00e006002b), (431,0x4001d80e607203081780b4051027813809204501f00a8034), (443,0xff07e83c41d00b4058024409c034), (447,0x1e20e806a826412208702400d0050010), (453,0x3c41dc0de068033c12208e0388138096011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17004081afc0eb2069b034e81ab40d4206a304388000c0f9e111103538027406960453005581ba40e6e072107cb80214017602bb00608046c054a0c6b035a8120c03a606b307f380b7c210207c303dd814f42106036f085980d8403b2006302718007c1c2d01d3835881ae41416049d04688138c0d8201d301158258a01ab0ecf034d81ab40d42069d0351821c4018e00d5011ec2b2c0d5d0239876781a6c0d3a06ad035081a8c10e2000303e7844440d4e009d01a58114c00be0017004081afc0e6e072107cb8204411d20da106c0801b413a206bd03b681dc40d6610b303608021404b200bb07e980aec12c601cf035b811f408e6013984018270201a30ecf035c80d2c00060453002f83f14015606e9000b802040d7e0721035181f3c0d3606ad035081a7410e20f970568833240d3204ff027d8140c0d5e06bd059a803440efa0d8103598050c04520139035a83d840196019705d28466c08dd0139876781a6c0d5a06a1034e81a8c10e20f97000181f3c0e420017035c802040d7e00ab002f83f140dd2045301a5813ec0d7a069905688332409fe06af059a803440efa0d8103598050c04520da103b68120c1d76049702d68138c0d8201d30115804e20453003f05b5806fe017e0bec809cc3b3c0d820483002f8005c010206bf039b81a6c0d5a06a1034e81a8c10e2108905bc81a9c1f7e01be8068c3b3c0d32069d0568833240156069b000181a8c09fe06af059a813ec0d7a0503035c80d2c08a6005f07e28005c010206bf035881d64029e0cdb035a8120c01a205ad046882a6c093a04b10572806440d6d00d1876781ae4002e0081034c81a7415a20cc9005581a6c000606a3027f81abc166a0503027d81af40d7e06b1066d81ad40906075901a58114c00be0737039081ab40d42087107cb81b04014e00d1005d82334010a03788068c3b3c0d8206b9024181abc1f8a06b100638053c0d32069d0568833240d360b35035681a840d460871015d8040402360b810442822a4234206b7024e80e6c09c606a7025a8254c0193025904ca402ae1d9e06b9002f83f14002e0081035f81cdc0d46000303e781a6c0d5a06a1034e821c415a210b105208114c1c52034b037881eec0d620c5b01748214c0eb206b3035e81dbc152e036f01d180e6c037e04ff028181a9c0576027d008d80a940d5e009d05d4831ac018e0139035b836f40d6a010d024e836e409c606c1025a8096414c5005f800183b3c0d3606ad035081a740d460871056883b54234a0ecf035183b540f3e0699034d81a7415a20cc904978005c010206bf039b81c84000607cf035681a8410e20f9700028034400be06b107ed83f8c1022077f0222823a40d6a0f61011c813d409fe0503035782cd4032e023d035380e6c06e20a8b01208023c0192022902d6841040a7606b308598050c1f1e00ff007d8018c00ce00ab0882408a61d9e06a303cf8000c0f9e069b035681a840d3a087101cd80dc40d62044503bf820440d7e073707cb81b0414220b3d035b811f40636101b054e81dac06a2034b0200802e4094600bf015282d5421ed00c9834c81a7415a20cc9034d81abc166a0005035f81cdc0e4206ab034f809ec04fa027f015783e3c0d6610410360828441e3a00b900358018c007600350385808a410f20cb500648251a04830699034e82b441992069b035782cd40d6a06b1022282044000a06bf039b81c841ffa08f90385809ec00ce006b0859840241421023d800183b3c0d3606ad035081a740d46087107cb8066c1c8e0e2e811cc1f3c2222036f003682a2c0257080508304017e01a20ecf035183b540f3e0699034d81a7415a20cc904978005c010206bf039b81c84000607cf035681a8410e20f97002f8444406de036d035382a2c20c203a101d1806fc100a06bd005f80a9418d606b5024180c241fba0b3505d6837e41be20453001f80cec10be002f02d680ad200bf06ed076781a640d36069d056883324125e0005035183b540f3e0017004081afc0e42000303e781ab40d42087107cb813fc09f60503035781af4166a014f066d81ad409060309002f81a9c07360371061f82a2c1ae60fd700478406c06720bab035b4017e1d9e069b035681a840d3a06a3043883b54002e0081034c82b4419920003027f81abc166a0503035f813ec0d7a0cdb035a80c2416b6048300a781d640dda00d10497800140f3e0737039083e5c013a019b0027838bc1bf20df1002f8374401820101008d80a9400760035001f825b4067602f904d1801ac00c60cab0017845b420ae0701037f842cc02560749066383f64045900d1876781a8c1daa079f034c81a6c0d3a0ad10664824bc002e0081035f81cdc0e420003035681a8410e20f9708ad81a9c03360e2f013e802fc020200d1027f813ec0a0606af035e82cd411f206b507ed8053c23560bac8068c3b3c002e0081035f81cdc0d3606ad035081a740d46087107cb8000c1daa079f08ad81a9c03360e2f015281f3c1142036f01d080e0c070206bd003681ac418d6005f035a8053c09060fdc8036c2044088a053c802fc3b3c002e0081035f81cdc0d3606ad035081a740d46087107cb8000c1daa079f00cd838bc054a00bf034c82b441992092f039081bb418d606b5024183f74166a0bad08038008e0ef21080800bc3b3c0d46000303e781a6c0d5a06a1034e821c415a20cc9034c8005c0d7211a3000083b540d5e079f027f806c409120fa5088880dbc17ba0a8b060b80e0c0d62015500688203c0b661084800bc3b3c0d46000303e781a6c0d5a06a1034e821c415a20017002f842c400460681085282b9c0a6a08e5059283b5407020c968011c3b3c15a2005f08588005c0006069b035681a840d3a06a30438801b40472039b001181a9a047302dd01aa81f3c16ce08b103dd814d406010023876781a8c002e006d01aa8008c04fa024105688017c2162069b035681a840d3a0871000181f3c05ba0e43035881d5400360fc5039080e840d7a023d0281816f4047201c1811181aca00db005f0001801b4002d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdec8124c3e940d5d00d1800183b3c0d3606ad035081a740d46087101d0823a4116200d103584090600060ecf034d81ab40d42069d0351821c40d7a0fe301d08122c116200d188bc81ddc178e06ae800fc3b3c0d72001703518000c0f9e06ad03508114c01a2001f035e80e840b6a00d582458445a003f0ecf035c8017c1f8a00d1011c81ac401aa) (ReplayFast.packedGroup 1 0x15ac01f40d660bcd06a78076404d20497027180d141a6203b901c8820f204d30737035a83d84032e))))
def a12 : List (Nat × Nat) := [(11,0x26410007102080d005e028), (15,0x4c824410006002080d005e028), (17,0x3c41c20a00488238110085), (47,0x70826410c08002080d005e028), (54,0x3c41dc0e80708334160070), (85,0x4c82000c004101a00bc050010), (100,0x17e07f02000fe07902f013c06e02f), (104,0x3e41d00e106c026410e0800380104068028), (106,0x10007c83c41d00e106803081700b005102640f0070), (149,0x1de0b6057029c10c026), (156,0x7f03e01ee0ef06f03601ae0c605b02580ec056), (223,0xa083401600a004602200a00300100044018008), (224,0x19c0b403881bc06802f), (233,0x5f82980d806a83401980b405002000f206c030013c08804101b80d005e00c), (276,0x3401800b0050023011007d03c814008203000c8044018008), (284,0x1d00e1066826412208002080d005e028), (286,0xe807083101680990488220090034), (288,0x1d00e104c821c1000780380104068028), (292,0xf1070836018c0b40548220090034), (308,0xf806a030016808003f81f40f204902080dc068030), (346,0x17e09b03f81f40f807883bc1d80e407083601a00cd06002f016c0b405702a8132092046022810e08003f81f40f2076037018009c04c024810407c03801b80d0060026)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f701a481b040386028681a4c203c0f9e095702d38132412b60987044b8266c0b1e04f5029f40a1e15a210b10042802740e4206a303e781b040456025904ca8211c0576050304cc82e5c06de070701b0825a203530ecf0568842c4003e019907e280214013a06a3000181f3c0d3606ad035081a7410e20f970835806a40d660141014380ad4170602e9017f8214c13e206b1037881eec0ede02db006380dbc0a0602b7035f8255c0d8202f98115827b2056f0721039b81344142d02b581a680d2c0789028787678007c013a008500d481acc0d460ad10858841ac0d6e047b018b806641f8a001703908000c0f9e069b035681a840d3a087107cb8070c038e06c1014381dc41c860853018081ac4069a034b01a181efc1cc60957035f40a1e0d6e008503e781ab40d42047304738156404be055301438292c150e05030285809b40a76027d02d383f0c133101a9876781a8c15a210b1083581adc08f6031700cc83f14000607cf034d81ab40d42069d043883e5c0d56069f085080b7c07b6034d01a580d0c1c86030104dd822340d6207bf03c6807dc029a09cd073181bdc16fe01e7035f8255c146201a903608249c1e7a01c904e1401f6003e0199076783f14010a009d000b81c840d46000303e781a6c0d5a06a1034e821c41f2e0ad1066481a64008606e900ac82cd4111a01f7005f82c5c15a606b3021e80a2c00fa066d01d0813ec090e08db04588227c0d82077703b981ef4037a0539035b80a3e0ac60472803ec007c03320159076781a640d3a0ad1066481a6c166a0085035681a840d46087107cb802740086088d00fb802fc1f8a06e9039082c5c05160003056981acc087a0bef0170809f4002e07cf003e811ec0d6e09ad00de8042c0a06028e803ec007c03320159076781a640d3a0ad1066481a6c166a0085035681a840d46087107cb802740086088d00fb802fc1f8a06e9039082c5c05160003056981acc087a0bef01708040404fa001703e7801f40a06028900de8042c051f06c103bb8322413a1028b800f81c841d9e0fc5037482b4c0086001703518000c0f9e069b035681a840d3a087100f8807a401020d75035f8069c1e55010b808581aca05130ecf034d81a740d5a06a10351821c40f9e111103b181adc062e0e0301ed83c0c050e06c1012c82704095e0e968143c274412ea00ab822e8292a00fb01990042826b417fe00ef013681adc0d8203df012f80c5c00d304c502394007e002e0721076781a8c000607cf034d81ab40d42069d043883e5c15a20cc9034c81ae4010206bf039b8017c1f8a00ab000f801a409ea04ff027d813b40a0606af035e82cd4050e0289004e802140176027d005f82ea411f20073035b81ad40d660953018b810ec07b60473023b8097c08ba0a4b054382f342082042b01fa801f20513028707678000c0d460069027d81af409fe06af0281813d4003e00ab035c8017c002e0081035f81c840f9e069b035681a840d3a087107cb81a9c0736035b06c780dc4051206b7014681ac405160445035a83da41a02101a8146c3b3c0d32069d0568833240d360b35015b82c8a05170ecf035380a240d6e06a3035c8017c06b6000303e781a6c0d5a06a1034e821c407360371018a81a6415a20cc90055801a409fe06af059a813ec0d7a04ed027a8007c1f8a06b100308111400e60f6507b581aca05130ecf035181ae400be035b000181f3c0d3606ad035081a7410e2039b01b881ef4050e00ab06c781a6415a20cc90034813fc0d5e0b35027d81af40a06001f07e281ba4002e0081035f81cdc0e420f9700c88335c0d6200610222801cc004e06b30678841040d8200a7063c802e41ec2010107a28033c01e10287876781a640d3a0ad10664802ac0d3600030351801a409fe06af059a813ec0d7a0503027a81ae400be0fc5037481d8c002e0081035f81cdc0f9e06ad0350821c41f2e04830246811f4068206b507b0821cc0d6e00cb07cc83e4410220445012681a9c0736035b018a80dc41db607bb051f8350a049b0721071c401a61d9e06b9002f8005c010206bf039b81c840d46000303e781a6c0d5a06a1034e821c41f2e111103538027404820085005d809f400d204830245811f40d6a0f610068c28f40d6d0069876781a6c0d5a06a1034e81a8c10e20f97000b81ae4010206bf039b81c84000607cf088881a9c013a005f012080214017602bb003481abc0492044b04ff82ecc0eee06b7035980dbc04ba07bd07e5833d40d810069800b83b3c0d72005f006881a6c0d5a06a1034e81a8c10e20f97004081afc0e6e0721000181f3c222206a7004e80904010a00bb005f8007c01560fc50568833240d320b35003981acc08760fe703608096404d2007d024b801b400d2077702058105c06de04e306f883d9200fb06c1035981a640d3a0ad1066481a6c166a07370390802ec023600bf015d81ba40d7206b103ac8053c018e0ccf00868127409c60953025d8064419160cf28039c050c2279006987678005c00060811035181f3c0d72044504e881b04010206bf035581ab40d3606a1034e821c41f2e07370390844440d4e009d002f80904010a00bb015d801b421660a9106cf8249c122200d101348125c050e0289014680a2c051e0259034c82b44199200ab059a80ad4017e00c100618007c1f8a06e903b181b340d3e0eb70286807640a1e04e301a880d1406920df1019180cc4166e0027067680ee41e7e042900058222c121e03f3049a80d9406c20925069883cf400d20fd9003e8244c0e16070303828248411ae06c3048e81b1c0d92007303df80ffc107a039105e6822e412f6092d0126808141b6d00738152809f4080207c501e781f54126e1059037c801cc05320cb3057580814175102b5800b83b3c0d72005f006881a6c0d5a06a1034e81a8c10e20f97004081afc0e6e0721000181f3c222206a7004e80904010a00bb00608030c057600ab04588227c114208fb01b081ddc0f7a07b903d581e840492117903588111400da09d1085981b041522025907bb80a3c0569) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d035981adc08f60317004280274003e0017039081a8c0f9e069b035681a840d3a087107cb80ba405ee0b2905ca80c0c0ee202e1016d80d2406c206c1012c82654057202bb01ae8240a06c3095704d7825d2069306bf035b81a740d3601c300e381b0408ee09af04ab40bde0d7e0ad10858810f40d6606a3035681a740d3606a103df81eec0ef6) (ReplayFast.packedGroup 0 0x1aec1b040eee027104ab8140c05ef07b901b740ae61d9e06bf0568842c40006))))
def a13 : List (Nat × Nat) := [(15,0x26410006002080d005e028), (52,0x7f83d81b00d7067831812c056), (57,0x57e088024009e0490178044010005), (62,0xd5064026410e08003c812408203701a00bc050011), (85,0x7883b41cc0d706a834c1840a2), (104,0x5e01f00d605a02000f207402a80e006e034), (133,0x1e20d006302d011c06102f815c09c034), (212,0x1aa0d004c821c10007902b012408203701a00bc050010), (294,0x3e018008003c81d00b005702080f006e02f), (323,0xfe07c03c41800b4052028011008704001e40c205e02c013c08203701a00bc050010), (324,0x2c00f807883a01b00d5068033c13208e04382000f207003081600ac05001b80d0050020), (325,0x580220099048821c10005e02c014008203401780a0022008), (326,0x1d20b8052826412008003c813409203401800a0040011), (327,0x10107c83781b00d706302580f2056), (346,0x60028413209104001840bc058028010407c038), (347,0x6603000fa079030813c09a04402080dc05e00c), (348,0x6a834414009904382000f807902c015808203701a00bc050010), (379,0x3a017a0b00548298110028), (380,0xfe07c02000fe07903401780b004f01f00e006e02f), (420,0x1e20d806a831816809e04e02580f806102f815809e034), (430,0x14807e83c41ae0d506382d01600a904f0270132092047022811008703f01f00f2061028013c068028), (432,0x1fe0fd07883601ae0d5063027813809604902280f8056)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a3043883e5c0006001f003e8013c024607cf0408805d4001604ff04e881b0404b208d5085984444010a009d039082b4407ae015b02878010c111a09cb005f806f403960f27035b81974223d01758568805640282012980ad81aca00170003040883b3c00fa06b5002783f140196069b035681a840d3a06a3043883e5c002e001f009181d8c0d9a01950042802740e4207cf0568833240d32012903598056c008606e9059a8223403ee00bf008083c9c19da002905da803d40efa0d810145836840016020501ee80d0c068e109305bd8079c16fe010b035f8068c20e20e6b037b8330202b710b1016f8390a02530003040883b3c0d6a009d000f8005c0e4206a303e781a6c0d5a06a1034e821c41f2e0ad1066481a64024a001903be8223403ee00bf0093829541c5202b505bd8079c038606bf03608435c180209d08093c1c840dd20b350569404960e42012508584048e1f8a06b5004281c8415a2037b03578056c024604490218842c40d660125802181ba423090123835a83f14010a037b03578032c02b6076300ca802740e4206a303e781a7415a20cc9035681a6c0d42069903588416c0dde019f01cb810f408a606b3070a829cc06fe02b70023842440d7e01c3040781b040b4e0987008b8049c01820101008d804341176070b00928047c024603cb007b4049e101e019f03778065413320e61038d805d412be0251070c840dc09ea097a808bc067c0e4203b904cc839840e0e0117008e803d418120129009380f2e0a060b97003240ee60202011b01dac289401e9039788588010c166a0dce81bdc2b44089e0441022581144216206b100218346a009f0085004e8007c00060ecf034d81ab40d42069d0351821c41f2e0ad1066481a641daa037b03588013c216200430446802fc0726038383578110407050393859a80e4602b20f7281c1c3b3c0d46079f034d81ab40d42069d043880e0a009f0ecf01bd81ac40d460ed503cf8000c0d3606ad035081a7410e20449002780e0e0d5e04ff00b0c2f6c078601608027c02141d9e069b035681a840d3a06a3043883e5c013a0003000f80dec0d620019044680a94020201f7076a81dfc0f9e0699056883324125e044905418017c00fa06b500ca8005c0e42038103598013c0d7e0b7b00d0822ac02b2070b089d8095a009f0085076781a6c0d5a06a1034e81a8c10e20f97004e8000c003e037b035880064111a027d076a81dfc0f9e0699056883324125e0449054182044009e079f003e81ad4002e07210161827ac13ea06c10859814f409f6050306d240e060d62077f040881f3c01b2014104f9807a4034a01c3020081b04078603d304e88140c01ed037b876781a8c1daa079f002f81a640d36069d056883324125e001f003e81ad4032a0085004e81c84000606ad0350821c41f2e01a900cf81de4070204ff028181abc029a11ad077382e1c0032025500808047406f606b281c0c3b3c1daa0ad1034d81ab40d42069d0351821c41f2e0721000f80274010a06990664824bc03520779003e81ad4033e004f03cf8017c002e000303e78444406da036f01ae8274c00860047000c80954060608dd0359839f40702105703578422c20c2107d03cd846b40fde0807082e82dbc0656037f043583f9206ff01f700fd80dee1d02099881bcc010413aa109881aec3b3c0d4607cf034d81ab40d42069d04388115c029a0153083583bf406630331053340a26008606ed00c3c40a41119007d804280274003e0721076781a8c000607cf034d81ab40d42069d043883e5c15a20cc9034c801f41daa092f07ed81e7c0612004f00d481de422620a1d035780664029a028701448011c00820255077e80c0c0d660e7d006c80ae4030e002d001781adc08f6033a815cc1c840f9e05030296803dc01fe010104cc81c6c0e0e07c501bd801aa030f0ecf034c81a6c0d3a0ad10664824bc1daa06ad035081a8c10e21131035781acc01b20e7d00cc8013c0f3e111101b780e0420ae09a3023d81adc04ba01bb003d805fe030e017e8144c007c1d9e069b035681a840d3a06a30438801f41fb60ed5056883e5c0e42009d004281a641992092f00d4844c40d5e014d00cc81e7c0ef20a1d00278017c002e000303e78223403ee0101055b82e1c0d7e050304078444406de0289007a81b641b9206c102d38309c130e10608144c03640dca06b306e480ae2050f07210021800140dda0b350446802fc17dd01a988588010c02a606ed05c8843f200fb0085000f81c8400060ecf034d81ab40d42069d0351821c41f2e0ad107e2801f40d5e04ff024282ec4145606b1035981bbc027601a908588010c230901a9800f83b3c000606a3003e81abc09fe069b035681a840d3a08710242828ac0d660bb10358804ec1f8a06ef004280274002e0f97022780dfc11e2095904ff8010c07920583035b82234056e01bb00fb81afc010201e8803ec3b3c1f8a0085004e8007c002e0721000181a6c0d5a06a1034e81a8c10e20f970568833240d32019900d48010c0dd20159059a801f4111a04ff0242807dc017e0b170569800a40516044f032e81acc05c203d7008580a2203530ecf07e280214013a001f000b81a8c000607cf034d81ab40d42069d043883e5c15a210b100d480a1c0d66043d085080b7c069a034b0721822340d6201f7073182784057f06bf015cc27ac0d81028780d4809741d9e0ad108588007c03320fc5004280274002e06a3000181f3c0d3606ad035081a7410e20f9700a08035c037602b507328295405d206b103778031c056e06bf015c81b04050e0985011581eec057e03030096c0b84025902b9879880ae405b605a704ab81c6c0fba024d017dc30c4134102b9840781f3c0b4e0987043883c14060607bf04ab8256c061e099b027a814fc0b1a058f044b406a61d9e0ad108588007c03320fc50042802740d46000303e781a6c0d5a06a1034e821c41f2e06b7018b811ec0352043d02248115c0d6606b103778031c056e06bf015c80d3406860347015a80bec111a01c301a48040406b9) (ReplayFast.packedGroup 2 0x81070a829cc1cea086b00f7841ac008e06b700e183c4405d2085304f881b0412e202db04aa82744022e0c31028181b441c75000b876781a6c0d5a06a1034e81a8c10e20f9700018005c003e007d00278048c1f8a008503e782b44102201750005813fc11aa09d1085981b04034606b300928070c003209ca80d1c3b3c002e069b035681a840d3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x69d066481ab40d4206a3043883e5c003e009d00428002c0d62039700a6801f40d6a019f002783f140dde00cb00018005c0246076300ca81c840f9e037f015b81afc101e) (ReplayFast.packedGroup 0 0x1cb870e81afa03470043002384282022f0ecf034c81a6c15a2))))
def a14 : List (Nat × Nat) := [(5,0x19a09904001e409204101b80d005e028), (39,0x9904302000f204101b80d005e028), (62,0xd504c82000f204101b80d005e028), (139,0x13208003c813c09204101b80d005e028), (145,0x7883501a20c005a022010e08003c81c00c204101b80d005e028), (146,0x2bf0300120080030814009e04101c00dc05e005), (147,0x2aa0440114061028013c0920410178044014005), (148,0xafc0f106682d01600880438138068010), (150,0x29c0ce048823c10e06e02f014009e046), (173,0x2bf03c419e0cd058022010e010), (176,0x7883a01a00cd06483081520a4051026412408a0440214090028), (186,0x1e20cd05a02c01100870308144092034), (191,0x9b83580ec05e02c015c08c016), (195,0x6002000a004101f00e00600200088038018008), (209,0x34019e0c205802881240910440184082021), (212,0x15f8180090040018409a04101f00e0060007), (229,0x2980fc06602d00aa050026812406800c), (323,0xaa80c004502000c204d024810407c0380178044014007), (324,0x6002000c2050026810407c038018004401c008), (348,0xf107483441900c0054829011e08c03081600a0049023011008203e01c00bc04c00e), (351,0x78833c16809103f01f00e0034), (381,0x8003fc1fa0d505d027813809204501f00f2075), (408,0x5c828413809904001c0090010), (430,0x7882e413209104282000e00610288134068028), (444,0x70030010007903081540a004d02080f8060019), (447,0xb0833018006102e013c09a04402080f8070030), (448,0x5802900f107003401680a904282000e006102c015409e04c02480d0040007), (449,0x7883341680990428120068028), (456,0x1550220090045018409202f0100044014008), (457,0xaa811004802280c2049017808002200a), (459,0x57e2aa030012008a040018409a04902080f807000a), (474,0x14c0a4033019005f02e01600a004f0268124088008), (476,0xa0833019005f02e01600a004f0268124088008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19903518140c09da07cf035681a840ec60fc5016e82a5c180200cb0200803b4034a0a6904af809941ec2025100e5407be0d6a06a1034d81ab40d3a06a303e7844240d5e014100cc8140c09da0ad1066481a641dce0acf00cf83fcc125e10bb04af80d6c07c6026507b08094406e209b500e5c40dc0d820a1105324047e1d9e06b5035081a6c0d5a069d03518000c0f9e039b088481abc028201990438844440a0604fb0568833240d56069f034c8011c00320e65053881ac41e2601cb0567803140a620b870720803dc125e06cb036780f8c1e4609b1054b83c440f26011f00fd80aac1c3a0f1707f94047e1d9e06a1034d81ab40d3a06a3000181f3c073611090357821c4003206b100628067c0282109100f78047c118100b7800a8023c1d9e06a1034d81ab40d3a000b035381a8c000607cf01cd844240d5e087108888140c09da04f5000f8005c03f202a7005b8016c040a06b5011c8006403de06b1075e81ada047306a1034d81ab40d3a06a303e7844240d5e014100cc82b441992069904d4807a403ce1093043181adc038601a5035881afc0d8204490721827ac133605a702ae826dc1cfa10d507da82a5c20ad0205876781a840d3606ad034e81a9c0d4607cf01cd844240d5e014100cc821c403e2034d01a180d1c135201e9035b8070c038e031b023d8279c0d82030902ae81d9408ea0b1f022d8290a03e30ecf035180e6c0f9e069b035681a840d3a087107328179c16f20ed503cf81de422b6107d0181407be1d9e069b035681a840d3a06a304388000c003206b1002381f3c0736110903578444409da04f50854826440d6a109100e18071c0d82055d00e5814a41fe60531050d4072e1d9e06b5034d81ab40d42069d0351821c420d60efd0788402de01f6010100fc83b3c0d42069b035681a74001606a703518000c0f9e039b088481abc003e014100cc821c422220503039083e5c15a20cc9034c8010c166a000f009382b4c2176093107e281c540dd606ed03cf8017c1fb60b1901b882e1416fe06b5004d80294151606b7065f8370406360cb0800ac3b3c0d42069b035681a74001606a703518000c0f9e039b088481abc003e01410390821c41f2e0ad1066481a64002a0043059a80654020200fb005b81c5415a50195876781a640d3a0ad1066481a840d3606ad000581a9c0d46000303e780e6c221206af059a8007c028201990438844440a060ab907c7824bc2176035b00938049600c203708091c2cd402820277013f8049c009f0f8f085d400561d9e06a1034d81ab40d3a000b035381a8c000607cf01cd844240d5e001f00a08066410e211110281813ec09ea072107cb82b4419920699002d8013c014e00a903608048c1daa092f03cf81de4002a00d9009280d34068601950135827ec0506027f038d81cdc03ce0b87035f82874101e05a700ddc30941ef50195876781a8c0f3e001f035081a6c0d5a069d000581a9c000607cf01cd844240d5e01990438844440a0604ed027a81c841f2e019505c382874235a06b507b081ac4207a025102d38433a032b06ad034e81a6c0d4201f900808079c173a06bf0407830c40b4e0c2507e8404961d9e06a3076a81e7c22b60779036081a840d3606ad034e81f3c073611090357821c422220503027d8399414aa06b1077e80c0c235a05310294803dc20ae027f03cd83e0c04d90123876781abc0d4606a701cd83f14163e0d4b02ae809b40d6e027f01c64016e1d9e06a301cd8000c0f9e069b035681a840d3a0871002f80d2c1e5208888027c3b3c0d42069b035681a74001606a703518000c0f9e039b088481abc003e014100cc821c422220f970568833240d32004f009181ac4024a004700208179c1daa092f03cf81de41dfa0a1d002d404961d9e06a1034d81ab40d3a06a3000181f3c073611090357805040332087108888140c09da04fb027a83e5c15a20cc9034c8223403ee027d00808273413520ab7013682b3c038601c7035b81afc1a960be90360811ec0636099b02d38279c12f204748091c3b3c0d42069b035681a740d46000303e780e6c221206af00a08066410e211110281813ec1f2e0019072182954111a0343015a809f4164e01bb00e3809b40eca06b706a580c5400fb0771058a4013e1d9e06a1034d81ab40d3a000b035381a8c000607cf01cd844240d5e001f00a08066410e211110281813b409f604f5039083e5c0d6a004f04088006414aa088d071f80d0c056a01f7013e81afc038601e7013581b04034a025102d383f42009f0ecf035a81a840d3606ad034e8002c0d4e06a3000181f3c0736110903578007c028201990438844440a0604fb039083e5c15a20cc9034c81ac414e6019f006280de41d7a0047035b829c40636004f076a824bc0f3e0779077e8016e002a00d901b880c0c151602b88027c3b3c0d6a06a1034d81ab40d3a06a303e780e6c221206af0438844440a0604fb03b183f1406b60f23078883b6c06e2106b03c9839340a620f17035f4002e003e0017039083b3c0d46000303e781a6c0d5a06a1034e821c41f2e0ad1004e8021400fa06b5002783f140246000b0357813fc0396012500ca8016c20d60bc503588299c0912013b01bc406561d9e0ad1034d81ab40d42069d0351821c41f2e001f00428013c1f8a01cb00928002c0d5e0003000b801f4024604ff04ff81adc037606b500ca80274008601470446807dc170a01f10040808e41ebe06be8092c42c4028e012480e5c3b3c001606af034d81ab40d42069d0351821c41f2e0003000b8007c00fa004f0091813fc13fe06b7012e81ad4032a0085004e81f3c15a206b3051581224091e011708588010c111a02bb013e82cec0d7e080f04dc823540d8210b3071e4045e0d6603d7039081f3c0d5a069d035080b7c0346010b068f81afc101e09eb046a8280c0d81000b876781a6c0d5a06a1034e81a8c10e20f9700018005c003e007d00278048c1f8a06b50042802740f9e0ad1066481a64001606b1037780534072e011703598068c111a0d1b008d802040395) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ee80e5c3b3c0d3606ad035081a740d46087100018005c003e000b035380e6c0f9e1111027a813b40d6a00b700ca8016c002a008f008f808e4058201ff088481abc02820199028182b44199206990358820440892077d07218295420d60e7d01a18072c1daa092f03cf82e1c22b603d3082b81054080d01cb835881df408920811035a81abc0282) (ReplayFast.packedGroup 0 0x47e0d6a011f011c807fc055602c100e583b9c16a6))))
def a15 : List (Nat × Nat) := [(5,0x4c82000f204101b80d005e028), (10,0x13209104001e409e04101c00d005e028), (39,0x15502900c8034016009e0490088028010004), (45,0x1c20b704c824410004101a00bc050010), (62,0x7b03781ae0d504b023c10e056), (91,0x29209904882000f204f02080d005e028), (139,0x3c41c00d006483001680a9048822010e08003b01c00c205802b815409c04101f00e006802f), (143,0x15502900f107483981c80e006a03201700b705a026412208a04402000f2070034018409e04902080e406802f014006002000a), (145,0x5540bc8320114068030816009e04902080bc02200a), (146,0x2220b805802a414c09904402000f204c02080d0050011), (202,0x29009904001e409e04101a00bc050011), (221,0x8003f41f00ec07203501780b403e01d00c205d), (248,0x78835416e0a004c824409e03401780a0030010), (258,0xb003c41c00d504c8244100079030813c06c03401780a0030010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf03034c82b4419920a8b0450841840ee600170120824c4182e07a103de8007c0e420f97000a8016c1b3a06ae802dc2f2c0b6206bf039b82c6403ee004302d581b0402b20df3071f83644087a06b5035b814f4090e0b8b05e640056116210b1021e844520017001f076781a8c000607cf034d81ab40d42069d043882b44001606a701cd844240d5e001503598017c00b6015b008f805340d61005b805b83b3c002a06b303508000c087a069d035181f3c0d3606ad04388017c2142034308358002c0d4e005b02e38007c0346060701cd844240d5e019902fd844440a0604ed027d813d40bd60017039083e5c0be205c30568833240d56069f034c8176c1daa092f03cf81de422760371054182a2c01fe014d035883f6c102206b5005c81afc207a0ef5039b806841ae2076b0066817440b9600c100538026c014a00a90508817bc0a260067087b82b3405560d4b00f6834240b2e0125844c8213a00cf01a102eb817140bba070b03a78049400ce01f5013d805c4054601ed013a805b410fa0d0903af805dc0e760179864f8294a024b075703a7818840c6e05f3031382184034206350305817fc0c3605d303018183c0c3a062f02f28188c0c7605e30092818ac04ea0283014080abc03da016d043e834240e760761030b8294c05260291014a8254420da105f00ea81d240bfa05df00bd825f402f205f70306805a60b9a05c08092c1d5c0e9e07470116825340eba075f0074c22fc10f900c180d081c8419f20c0c805cc3b3c0d3606ad035081a740d460871000f8002c0d4e000303e780e6c221206af007f805341fb606b5030581ac4102205ff034c82b4419920ed503cf80dc4151605d7000a81acc016e043d049781de4150605c5002f844ec0bba0301085080d0c00b6061b08358171c034605d303038180c0332060f08888140c0c3a04fb0317817ec09da04f502f581794002e0623039083e5c0be2063b02e18176c0bc609eb04b5839ac0c7206c10508818c40dee07dd02f6834140f8a070303d38430c00d60a8702f0809ec01820829084c802e40c6605d1039a83cf401d205f300758185403da01a5086b8184c080a058503b580fdc0826040d06188206c102e05cb02fe818840bf20627066a818240c5a0e448075c1aac0d5a06a1034f806e403920a310562403a6029a06b1034c81a6c0d3a0ad10664824bc1daa06a70350803a401d603d3049d8435c063a01ed0760806f40aae06b6807fc3b3c0d460699034e82b441992069b000581a9c0736000303e781ab40d420871076a81e7c06e20a8b000a81acc016e043d049781de41506005f089d841ac00b6001f00d1844240d5e019908888140c002e072107cb803fc170e11ad050e81ac40d6a081101e9805a201ff0ecf035181a640d3a0ad1066481a6c001606a701cd8000c0f9e06ad0350821c41daa079f01b882a2c002a06b3005b810f4125e077905418017c2276005b000f8068c221206af000b81c841f2e01f9007f80404024a0fdb035a8218c0d7e09eb05088340a024b010100fc83b3c15a20015035981a6c0d5a06a1034e81a8c10e2005f000183b54227606990664824bc001606a7005b8016c0f9e001f021e8068c0736110903578066422220503000b81c841f2e0ee7055b81ad40d7e030904f581b04142209e1084c8279c0d6d005f876781a840d3a06ad034d81a8c10e2000303e78007c002a06b3005b810f40346000b035380e6c221206af00cc844440a0607210568833240d320b3500ac8047c1daa092f03cf81de4000a005f0376846b41a21005f876781a8c0d32069d0568833240d36000b035380e6c000607cf035681a8410e2110903578007c02b2011f076a81e7c06e20a8b08ad824bc000a00b703bc8017c166a00150359810f40346019908888140c002e072107cb81ac41fb60811035a8049401da03d3078c805a608020ef500d2827ac03ce0a1106824049602b20699034e82b441992069b059a81c8403f200ff007d8218c17de06bf0384827ac1422006a808fc3b3c0d42069d035681a6c0d460871000181f3c003e00150359802dc087a01a3000581a9c07361109035780664222205030276813d4002e072107cb83f1406b60315016f80dc413ca08a303dd81eac0d6e03dd018283dbc0696034301a3807e4020201e900f3806f40d8209eb035f8069c181a06b1026980ca2016f001f076781a840d3606ad034e8002c0d4e06a3000181f3c0736110903578066410e21111028182b441992069908588010c166a015901c9803ec01da00b707e280d6c018e0124805bc3b3c0d32069d0568833240d42069b03568002c0d4e06a3000181f3c073611090357842c4166a087108888140c003e015900cc8010c072600fb0076807cc002a06b3039083b54125e005f0761802dc0d6a0ea900668218c0d6206bf02188035e0efe10d6805bc3b3c0d42069b035681a74001606a703518000c0f9e039b088481abc0d320ad10664842c4166a087108888140c003e015900cc8010c072600fb0077824bc01ba06b7002f83b0c1daa00ed027d81c841f2e03d507ed80c2402d2047b055d806ac13ce0465035f830c41aa10015876781a840d3606ad034e8002c0d4e06a3000181f3c0736110903578007c0e420ad1066481a64002a10b100218359403290015876781a840d3606ad034e8002c0d4e06a3000181f3c0736110903578007c028201990438844440a060ad1066481a64016e011f000a83b54125e008f83cf81de41c59001580018007c00160015004783b3c0d4e00b700ca8016c023e020500fb807d403e2034701a180d340d42069b035681a740d4607cf01cd844240d5e014100cc821c422220503039083e5c15a20cc9034c83f1406b6031507b780f8c114600d704da839f40d6e047b00e583034017207070032808ac0d7e036103604072e1d9e06a3035380e6c01520d4d05084047e1d9e000b0353802dc032a005b000a8023c0d42069b035681a740d46000303e780e6c221206af0438844440a0604ed027a8007c002e0ad1066481a64023d) (ReplayFast.packedGroup 2 0x8c1ab40d4206a304388000c0f9e000b035e813ec222206a7004e8005c0742117703cf822c41e060699056883324151608a1083080904182e001f039083e5c0d5e048f089080fac1782004300a38113c0d6200110757802fc13ed005b876781a6c0d3a06ad035081a8c10e2000303e78002c0d7a04fb088881a9c013a03a10458845dc0f3e))
def a16 : List (Nat × Nat) := [(5,0x26410007902080d005e028), (8,0x2d0132092045020009e04802080d005e028), (10,0x15f81e20e8073033c1840b805702a412408a04400a004c010), (45,0x33c13208002080d005e028), (71,0x14806a8320152099048822010a06802c0140092007), (107,0x7e834019a0c404281840ba055), (116,0x3f01a808003e81e80e805c02c01540a4044), (117,0x2d382d013c07f030817c074034), (146,0x1fe0fb07303901840a204f027012408a), (180,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301940c80638310016), (188,0x7f837813c09c04902280fc07b03901a80be05a02b013807401e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40105ff8033c033a0bbb049b401861d9e001f035c8059c090606ad034d81a740d4206a3000181f3c10e200a901b881e7c0eca0ad1000581a94014a07270450813ec0d7a04ff0357813b409ea0cc9034c81a9c062a0d8f00b881ac400c2044500b683d94032211a1035b80d2c1ed60b370359405c61d9e0699034e82b441992069b035181e7c126206e9035681a840eca07bb04388228409fe06af059a813ec0d7a050300a780a34039a0d75022982b5a02db0ecf000f81ae402ce0483035081a6c0d3a06ad056881a8c0006000b0352802940f9e0871005480dc40f3e076506c781a641992093103748228409fe06af059a81c9c09f606bd0281805b4029e028d0063807340c8a0d7508cd405b61d9e0003035181a840d5a069b034e8002c0d4a08710450813fc0d5e001f035c800040f9e0ddb03608059c092e0445024182b44014a00a901b881e7c0eca0d8f018a81a6419920931037481bf40f5607bb03de82cd40e4e0081035f813ec0d7a050307cb80184080200cf00b680c340672033f05b580d2c02020027059b803c419e206b280b6c1a640d3a0ad1066481a6c126206e9035782cd40e4e0f07049b8050c105206b3028b831f202cf0ecf034c81a7415a20cc9034d81a8c000607cf035681a8410e200a901b881e7c12620765037e81eec0f7a000b03528228409fe06af000f81ae4014a0b35039380004010206bf027d81af40a060f97035a830041ec2019707c88336c1bb6044503608100404d204a3035383b74062a0edb01a082d2201530ecf034c81a7415a20cc9000181a8c0d4206ad034d8002c0d4a08710450813fc0d5e001f035c80294166a07270000802040d7e04fb035e8140c0f9e0f9701a981a9c015206b501348065c1f220ddb0360402a61d9e06a3000581a9406a606a701aa83b540d32069d056883324000606a1035681a6c10e208a1027f81abc003e06b9005282cd400020081035f81cdc1f2e048307ed80c24187e0df88052c21c421620feb043b8016a003f0ecf000181a8c0d4206ad034d81a74001606a504388228409f606bd027f81abc0a0607cf07cb82b441992069900cc802940e1a07270394842c400b6035501a980d9c1daa092f03538066c1fd6113b03bc81acc028200a9000f82ffc014606c1028a8047c170e11ad050e81ac40d6a081102248392407a6106b04db83bda023f0ecf036081af40d3606ad035081a740d46087100fc809fc03d201e70706809b4038e025f053f81afc034e0fdb07b0402a61d9e00030351813fc0d5e0ad1034d81ab40d42069d04388002c0d4a0355076a844ec0d660141085881de406a606a701b38066c0d320cc90497813ec0d7a01990281813b409ea07cf00238006405fe03030358814c40a52037d08d682e1c04fe011d01368285c04b2025f035f832340d8100a587678000c0d4606a1035681a6c0d3a000b0352821c4114204ff0357813ec0d7a01990281813b409ea07cf0568833240d3200a50054842c400b6035501a980d9c1daa092f03538066c1fd6113b03bc80284014606b30360805040a2a0017002380104003202ff0358814c4235a0b87013f82ea41c1a026d035b8097c21520c8d0070c3d840d7d001787678002c0d4a0003036081454033606a3027f81abc09f606bd00cc8140c09da04f5034d81ab40d42069d043883e5c002e00c08054c02941d9e0003035181a840d5a069b034e8002c0d4a08710450813fc0d5e04fb035e806640a0604ed027a83e5c15a20cc9034c8010c166a0159005480d5406a6035901b3824bc0d4e019b00508028c0d820515003c8030404fa0101070482ea41f1e00ef037681adc0d6600e10358803fe05ce0dfe8060c1b040d7a06ad035082d2c185e06bf038d8203c0b4e099b070c8323412b600b98618802de102e054a803cc028c01420699034d81a7415a20cc9049781abc166a06bd06e583fc404da06b7012f801e4016e10fd074c81c541b8500b7836081a640d36069d056883324125e0b35005f83fbc169606b3089381afa01530ecf000181a8c0d4206ad034d81a74001606a504388228409fe06af00ac8010c09f606bd00cc8140c0f9e0ad1066481a64016d00a587678000c0d4606a1035681a6c0d3a000b0352821c4114204ff0357813ec0d7a0199028181f3c15a20cc9034c80294008601590054802de06e207bb03d581e7c0eca0931005b83c9c1d5a0060805bc3b3c000606a3027f81abc09f606bd00cc8140c001606a503e781a6c0d5a06a1034e821c41f2e09c7016e81acc070e0977029481b0415ae01c305ff80d2c0d4e01e90451807e407c500a987678000c0d4604ff0357805640d32069d0568833240d360b350021813ec0d7a019902818002c0d4a06ad0350821c41f2e035501a980d9c1daa092f03538066c111a01f7013e802fc02020e0907c782e1c1d3206f103598287422ea0167035a402961d9e0003035181a840d5a069b034e8002c0d4a08710450813fc0d5e0ad108588016c06aa0ed50052844ec014f01410359402961d9e0ad1085881a8c001606a501aa83b540ef2000301a981a9c06ce019b034c81a6c0d3a0cc90497813fc0d5e04fb035e806640a0607cf035681a8410e20f97000f8011c003202ff018181ac40a5a037508d681f14170e071b004dc04041331005b845081f3c06e207bb03d581e7c0eca02dd04ce80c02003f0ecf0568842c4000606a3027f81abc09f606bd00cc8140c001606a5034d81ab40d42069d043883e5c1992069901aa80d4c06ce0ed5049781a9c0336077907f582234002f01f7013e804040023016707c282e1a00170ecf03518000c0f9e069b035681a840d3a087107cb82b441992069903908005c003e000b035e80e8409f61177045882284222207bd03dc81e7c0f420f030545841840d4e093103b780904013a005b0359800440282005f085882cac1c86034d01a180d1c0d620243038b81d64185e06bf00fb825ac0b6210930033c256c0d69005f80a081c84008601270007801bc017e0d028008c3b3c00b606b3034d81a740021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a90042802ec04fa0ba9035b80c5c1ade0ecf035681a6c0d3a06a103518000c0f9e0871005480dc40f3e0765000581a9411420503027d81af400c20085027f81abc1f2e001f035c80004010206bf039b82b44014a07270254802ec04fa0ba9035b80c5c017e0167024181a6419920931037481bf40f7607bd059a805c4206a06b1050a8125c0d82) (ReplayFast.packedGroup 0 0x18606e2079f03b28059c00c2))))
def a17 : List (Nat × Nat) := [(5,0x13208002080d005e028), (8,0x2f01600a403e01c00c805a029013208c044021410006803081600a004901b80d0040007), (11,0x1d20e005f029013208c04282000fc061028010406e03401800a0040007), (15,0x2e01320800308104068028), (45,0x1e20c205c02bc1520a6051024812208a04400b8050010), (47,0x15501800ae04502000c204f024810407c02f0130044014005), (48,0x7c03c41840c005c02d01600a905302881320920450220100079034012408203c01a00c0050011), (51,0x10007e83e81d80bc05a01f00a8034), (60,0x7c03b81900c005a024010c08003401600a004101f80e006e0340180098040011), (77,0xa483000c204101f00f0070030), (82,0xafc0f107083081700af054828813209204500b8050010), (83,0x19c0b40308144092034), (84,0x2e014e0990400104068028), (91,0x3e01ee0f50720350168074), (92,0x7e83e01ee0f50720350168079), (96,0x14007c03c41dc0e6072030017c0b404001f808203801b80d0060020), (112,0x1f80d405a01e40ea034), (127,0xff077035c19e0cd06302bc12204e), (143,0x5241f00ee07002f813208604001f80d006102c014009e03801b80d0050020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b90022805640086072703518007c074603a1035e806640d3606ad035081a7410e20f9707ed81ad416f606bf076a81ac40efe000304088033c0f3e0699056883324125e0b3501cd81a9c001606a503e781124058606b3006c8001c01de03d3007a8040401f60c2f038a82fba01df077f08668263408020327057b8039605c603048067c3b3c0d460ed503cf81a640d36069d056883324125e0001035c8011402b2001f01d081af403320b35002181c9c073603a3000581a94000607cf035681a8410e20f97027f80dbc06b200cf035883f6c17b603c3022081dfc0d6a0327019580fc416f610f9035f80b0c224500cf834c81a6c0d3a0ad10664824bc1daa06b900ac81af403320b35002181c9c191e06bf005e8196c0416068f03aa800bc1dd20e8b060181ad403560c31024282942008b0ecf000081ae40086072703518007c074206bd01d18000c0d3606ad035081a7410e20f970568833240d3206af006783b54125e0045004281afc0d6206ed00a9837dc1c221131035a4033e00060ecf035181abc09fe0001035c8010c003e039b035380e840d7a03a3000581a940f9e069b035681a840d3a087107cb80d5411ca07ab02548223403ee00cf03588110413fe06b705c281acc01a30517077f4033e1d9e0001035c8010c0d3606ad035081a740d46087107cb8007c0746039b03538000c001606a50357813fc11ca04a90446802fc03ee0fc5037480d540e4e03a1035e8054c13a606b50242828ac0d660b85035b8277420d2044f06904011600060ecf035181abc09fe0001035c8010c0e4e001f01d081af4073603a3000581a940f9e069b035681a840d3a087107cb82b4419920699076a824bc0f3e036f01ac802140d620153005e80114005e0485019581ad416de07790754402f602a6080f002181c9c0d4e0a29061381acc0d8200070050837240db202888042c3b3c070500458767800040d72015f034c81a6c0d3a0ad10664824bc1daa0003035181abc09fe004303938007c073606a701d081af4074606ad0350821c41f2e06ed03aa800bc07d2044f00c183aa4035200bf008981ad401320c2f039a8452a005f06b901e180f1c079a0cff035a400060e4e0ecf03518007c073606a701d18002c0d4a000303e781a6c0d5a06a1034e821c41f2e0ad1066481a64000206af027f8112c09120fc101f5800bc0d7e080f07f0816cc23461085063d83b54125e0515028881acc202e079f03b4804d4208606c1009f84334014200e5066c806a409ca0c370448400be1d9e07270000800bc0d6a069b035681a840d3a06a304388000c0d5e04ff02258122407d60fc1000f80e6c0d4e03a1035e80e8c001606a503e783e5c0e6e0f6100428239406de0ed501ab82f740ed606b1005e82d2c017600430022802840d820c4306368317c0d66042f080b402f6035a011b0152834dc01020c6a8042c1abc0d7a06ad034e81a6c0d42079f025481d9401760fc9013e80342005f0ecf034d81ab40d42069d0351821c4000606af027f8112c091203eb000f80e6c0d4e03a1035e80e8c001606a503e783e5c16020fdd035b8466406aa08e5051581dc401020c6d025481acc146e06bf03608073c2166073704b7400060e4e0ecf03518007c073606a701d180e84001606a5000181f3c0d3606ad035081a7410e20f970568833240d320b350000802040d7e07370042800bc185e00bf005e81ac41fb6081106ed811140ec60fc501aa81b04015206e9005083684162e0f27059b81acc0a2e0ce704c180d14019d00bd839383b3c0d46001f01cd81a9c00020081035f81cdc0d3606ad035081a7410e20f9700018002c0d4a03a10042800bc185e011b005f81a6415a20cc9059a80e8c0f9e014f06fc82c8c0dda075906f881d94126200a908928420406aa00c703dd80dbc021a01a70067402160d7e0727035e81ad404d206c106f58337c0d61002f804280114007e0043076780004010206bf039b81a640d3a0ad1066481a6c166a072703518007c073606a701d081af40746000b03528000c0f9e06ad0350821c41f2e0483007981b2c0ec60309085d83f6c0676014f037681d64005e0171005d8030c017e01010152805dc06de04ff0281846ac017a0025075381b840dc6007b0131803ba02ef0ecf034d81ab40d42069d0351821c40ec60fdb0241802040d7e0737000f80e6c0d4e03a1035e80e8c001606a5000181f3c1f2e035901b483f640d820c430843831b40d6607c3051a8114c09ad0171876781a8c003e039b035381a640d3a0ad10664803cc0d9610bb034d81ab40d4208710022800fc09060309019d800bc0ec60fdb03768053c00860001059a81c9c001606a5000181f3c014200a303608310c0a2a05ad035983884000e049b02488059c06b2036907f7831b402db045300124059e10aa07970412403ce010a0045002183b3c00020081035f81cdc0d32069d0568833240d360b35039381a8c003e039b035380e840d7a03a3000581a94000607cf035681a8410e20f9703b280d5411ca04ff0067802ec014200a308cf81b040a2a0deb01c4821540d6207a301758220c017900cf876781a8c0a0604ff035281ab40d36069d035081d9406aa069905688332412620b35035e81f3c10e2027d005f80404175206b700548380c0d66014300798031c0d6208110764801840a4e098a8054c1a640d3a0ad1066481a6c126206e9035681a840eca0b35017683eb4014b0143035940216008a003f001a800ec1d9e0001004081afc0e6e0699034e82b441992069b059a81c9c0d46001f01cd81a9c074206bd01d18002c0d4a000303e781ab40d42087107cb81aac0d3e07bd03dd81eac0dfa079f01b580d940952076504988421c017606e9036080aec04fa0269024180184126e030d019d80c5c0632076d035b83f64070e0ba903a2842cc04120db28030c031c019e0f8903584007e1d9e000b035281a8c000607cf034d81ab40d42069d043883e5c15a208a1027f813ec0a0606af035e8007c0d720001004081afc0e6e00a50393802a400c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa99028183c3403e60c2700f48044e038606c08079c1ae402b206bd00cc81a640d3a0ad1066481a6c166a043100798435c1b09010d834c81a7415a20cc9034d82cd40d72015900218224c0e4e06bd00cc82dec0d7e0811076281acc01e60ba506d282e1c1b0a0251036080404034a0973007dc1c6c185d00f383e78140c1e1a0eb68077c3b3c0002) (ReplayFast.packedGroup 0 0x3be0d6a0b7b035f803bc021a00cd007981acc200a))))
def a18 : List (Nat × Nat) := [(0,0x38413208002080d0050011), (15,0x1700990400104068028), (23,0x70032418a0b404282000f207102680d0040011), (34,0x26410004802080d0050011), (48,0x1e20ec070835416808c0248114068005), (66,0x3c419a0990428120068028), (82,0x19c0b40288124068011), (84,0x11005a02bc11e08402480d0060011), (94,0x3f41e20e8064830016c0b405782000f2070030813408203801a0098022007), (103,0x64826410c08002080d0050011), (104,0x78833c1600af055029810e02e), (114,0x6802c015e0a004f8244118088), (119,0x2aa03e01e20e006a03341900c005a02bc152099046022810c08003081600a004c024810407003701a00c00500200088028010007), (125,0xa0030017a08002080dc060020), (137,0x1fc0b4030817c09e034), (179,0x1dc0da05f02c015e0a604e025c12402e), (182,0x2200f107083440a00300088038018008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d9016980b2c0d7a06bf036080e8409f6117703dc81e841ef90001876781a6c0d5a06a1034e81a8c10e20ad100018002c0d4a00010858800440d72003982298007e06960ae68008c3b3c15a20001085881a8c003e039b035380e840d7a03a3000581a94000607cf034d81ab40d42069d043883e5c1992069900088011c007a0041001c800641cca0ae7085281ac40d660149022781abc03320045076a824bc0d96077900a28036406060e7d0171801e406de035900818028c0e6600990083802ec018601010152803dc01ea0f0d036c83f6400f6007f0360809840e5e0c27035f804460eb2029c8083c3b3c0022003d001c8002c0d4a0ad10000842c40d3606ad035081a740d46087100238000c0f9e0ae70852801141daa0779018180b8c00320e65035881acc0292001f022781abc028a06990664824bc01b20e7d00818028c0dee0f9701d080e8c073606a7002081b2c00f2036f01ba80d6415020357035e8066408a6070d038781ca4023209d7050b8044403ba01ab00cf81afc020e06b504078309c06120f410798814fc0f8a078d04b581604161a0e7703fa81334023b045f052c404660e52070f0353802640e6606af008c80474055200f7007a81b641b8a007b003f81b0404c2072f06138047e053a06be8081c06dc02060e2508994028e0d42069f079d8243c124a06ab03568028a00f306a1034f83cec121e0925035e82b442162044f03578066408a60149035881a8c0d5606ad034c813d409da05030298814b41c8201f9013f80404023a10950706801e422fe00a385188249c12220935057883cf200f306b1035681a740d3606a103868275c142e01ab035f830c41fa1004583e780d5405ba08e505ca8005e0a52098a8008c3b3c15a20001085881a8c003e039b035380e840d7a03a3000581a94000607cf034d81ab40d42069d043883e5c002207bb03d581e7c06ca10a5025483944148207650191822340d6602dd00fb80c0401de088b00a48160c03d10011876782b44000210b1000f8000c0d3606ad035081a740d460871002283b540ef2001103948005c0d5e08dd01a380cc2002f0011039481c3c0e1a0ecf0568800040d3606ad035081a740d460871000581a9400060045076a844ec0d6610b103bc83fac0d320cc904978007c073606a701d081af407460f9700cc80504014206c1028a8005c0a06007904468028c023e0145027f82e1a028b0ecf0568842c40ef2069b035681a840d3a06a30438846b40d620a5501e980c9c131900a1805080436038603c4800bc1de41d9e06a303e781454184e06bf000b803ce10220449029e4005e1d9e069b035681a840d3a06a3043881ac4235a0f568008c3b3c15a20001034d81ab40d42069d0351821c4001606a50001801141daa113b0359842c40ef20feb034c83324125e001f01cd81a9c074206bd01d181f3c1f2e001105a5830bc111a06bf038d802840146080f0360814540b4e00850357806640282001701b78309c1c92020b03588047c235a0b868042c1f3c09fe007582278150200230ecf0568800040d3606ad035081a740d460871000581a9400060045076a844ec0d6610b107f58007c074206bd03e7807dc002206af0042801d40d62014501ae4004600060ecf03518007c0742039b0353801141daa0699034d81a7415a20cc9049780004216206ad0350821c41fd60779000581a94227606b3003c807dc0d7a03a303e783e5c0332014100f3807a400ea01c30360800441e1a0c27035f82dec034e00c787ed81ad200230ecf035e806640202027d00fb81a6c0d5a06a1034e81a8c10e20010803cc040404fa01f7076781af40d3606ad035081a740d460871027f8140c0d5e019900a080042008b0ecf056880004216206a3000f80e6c0d4e03a1035e80e8c001606a5000181f3c0d3606ad035081a7410e20f9701aa80b74233e08e507218223409fe05030358809f4020206af04d6816f4029a06b7013881aca00030ecf03518007c073606a701d180e84001606a5000181a6c0d5a06a1034e821c41f2e0727000081ae400860079002282234014200a3025481b0411ca0515005fc13d409da00c08022c3b3c018e06b1003c83f140dd206a3000581a9406aa0763000081ae4008a0159000f80e840d7a0199034c81a7415a20cc9034d82cd40086072701cd81a9c000607cf035681a8410e201f7013e802fc020201e9005482c5c224a03230445803bc0f5608e50281816f407c606b28077c1a9412ee09c7086d4031e1d9e06a3000581a9400f20355000081ae4008a0159000f80e840d7a0199002181c9c073606a701d18000c0f9e069b035681a840d3a087107cb82b4419920699064781afc101e00c7027f80dbc09520397044680b740cb6108300fb841a4019f06b305c281ada018f0727035c8010c0d7a019900ac8323c0d7e080f035180d540f9e069d0568833240d36069900638140c1e1a036f0613812a40d82039704468420c03ee083903594031e1f8a00c7034c81a7415a20cc9034d82cd40e4e0cd700768467c1ca500798767800040d72004500ac81a8c003e03a1035e806640d32069d0568833240d360b35002181c9c073606a701d18002c0d4a000303e781ab40d42087107cb83b54125e079f0067803bc0dda0c8f035f8203c01e60e15035a8043417fe0e090360830bc111a051502d381c6c12b6014f02b8815cc235a0a8703bc80dbc06b2007880a7c0664174a0b8706188046e03f20ec68086c010c0e4e06a7035e81a8c0f9e0503078680dbc184e03590360802841b9206df0144403ce1d9e069b035681a840d3a06a3043883e5c003e03a30393800040d72004301d081af4008a019900ac803bc191e06bf006783b540f3e0699056883324125e039b03538002c0d4a000303bf82bcc235a06b507278274c0a060f0d00508309c0d8100ef806783b3c0d32069b034e82b441992092f076a800040d72004500ac81a8c003e03a1035e80664166a0043039380e6c0d4e03a3000581a94000606ad0350821c41f2e06b107ed81dfc01dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa05055981d8c1f8a11a1054b81dcc210210b1059a8000c090606b5076d83e441ace000b82228357200070f35078a400061d9e069b035681a840d3a06a304388000422ce06bb000181ae40b720081035f80b3c058e06bd036080e8409f61177024583f341fd207a10864815ba00070ecf03518000422ce06bb03e781a6c0d5a06a1034e821c405ae) (ReplayFast.packedGroup 1 0x8c3e341f2e05b701a780efc15c20c1903e081ee40f7e07db03ef81afc1616036d01b8845dc0d5e04ed028181af4058a06c1062580ea40756))))
def a19 : List (Nat × Nat) := [(0,0x4c8104068028), (1,0x10007f83841b00ba05c02d014009e04e026412c0920450220108060), (5,0x2000f107603841b60cd04c82300c004c), (8,0x15f8aa80f107083081820b805a02c01520a204c824811408802000d005000a), (11,0xf107483441600af053023811a02e), (15,0x3841a00c205782881320920488228110010), (28,0x3c41c20c205782881320920488228110010), (34,0xf106882bc1520a4050026412208804380b8050010), (58,0x8003c41dc0ec0740324160091), (66,0x4001e20ee0760324152091), (80,0x70030010007f03081600a004f02080e006e020), (81,0x2d013c05a01d00d003c01c), (95,0x14007c03c41dc0e906002f81680a904001f808203801b80d0060020), (99,0x5a02a41320880430150098034), (103,0x5801c00d606702d010007903080d0040011), (119,0x3c41680b0055029812208e030817c06802e), (121,0x3c41dc0e806682c0122070), (129,0x19c0cc030816c0a004f026811808800e), (134,0x70030010007f03081600a004f02080f8070020), (136,0xbe03f010007d03d01d009a03c), (141,0x14908003f41e80ec07002f010006102c014009a020), (142,0x3e81e60de06e036c1aa0ca), (143,0x17c07e02d010007a03a01b0078034), (167,0x4001fa0f807603801900bc04001e40d0061028013409204401c0080010007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad1066481ab40d3606a1034c842c40fa6045301a5827c414820e5b07f58291411a20ae707c9829540ef6077103b6824c40d4a0fa3035883c54067e071f07a380c3408c206a905f282f44002303ef035740026000206b9086581a7415a20cc9035681a6c0d42069902418122409160341035a81abc0d7a0ac70108801ec001210b107c98295408a60a41072d83fac1f8a0ea1057381bc40eda06a5076d81c7c17450009800481ae4091606bd003d80044000204890357808440d36069d0568833240d320ac7023e81adc090606b501a08123400620ed5049780374005a06a7002381ac41f2200c5063181afc0082017304078410c107e030b06b6400b601ba0725010882b1c04ba110f001680202008f06b9001883b540efe04450408812240d5e047d035b81a640d36069d056883324125e00dd000081c940012048b035e801ec0022021105638120c0d6a034102468432c008e030b01838021c1ace0d5d07fa81e34075e107f003f81aa2010f069d034d8319c0d7d004783bf81ae4088a0001039281af400f606af010881a6c0d3a0ad1066481a64158e06b5086580104018a00cd05588263417e2097f037e81afc0d5202cf08954010600020725034d81a7415a20cc9034c81abc158e06b5035c8432c01e200fd05568208c00a606a50370801340dfa051503e480ec4071207b103d782634008206b1082e83e540ff2045302a0401060f92051501c481e8c088a08c90020820920063000103928122c0d7a007b024481abc0422069b034e82b44199206990563811f40d6e0483035a80d04091a10cb03b183f14019606e9065282e8c01fa0edb0078822141702076d03ba8039c0d620def0359400260d72048b035e801ec00220001024481abc0422069b034e82b441992069905638120c0d6a034102468432c007a07250023800240ec60fc501878032c0dd20edb05d1400260d7204bd024581af400f60341024681224090600090018401ee000200870046801ec0d4d0031834c81a6c0d3a0ad10664824bc00020725025e8122c0d7a048903578084408fa06b701a0800c4112e03b701d981a9c1f5e025d0887800b4143d0031824481abc08fa06b7006e800040e4a048b035e808440d36069d0568833240d320ac7024181ad4091a0311001881a9c04ba110f0040c03f4030a027900788060402ca026e8004c1a640d36069d056883324125e0ed5000081c940d7a06af010882b1c0d6a06b9086581e640012107f07ca81aa40d62008d0408811140efe0d61035f801fe0e6e02cf07fe81c4c22550047801e812f40d7a00010357808440d36069d0568833240d320ac708658011c1daa092f03bc8420405c602e503cc81a940d66107f07c781aa401fa0055804682ab2008f0001039281af40422069b034e82b4419920699056381d8c1f8a02db01878263c019606e9076d8225407560a5705d1400f615a210b107c980b6c1cb50011835c82b440022003d0858800440f0206b9024581af4000204890357808440d36069d0568833240d320ac7024181ad4068210cb03928011c0ec60fc5018783c44019606e9076d80cf401220ba28023c00040e4a06b90008800f4097a078103c38122c0d7a04890357808440d36069d0568833240d320ac7024181ad40682048d086583b54125e0047007e809fc00aa06a90831802341ac20823035881b841f290055835e808440fc203ab0570801fc0d7d003d83df8122c0d7a0001024481abc0422069b034e82b4419920699056380d0421961081016d80b8c0f320ed5049781a94008e004b007e8208c011a0ae10354400460d720341034e82b441992069b034c800440d960763085d83e4c008e00fd013f80a9c007a0453002a81afc0fc607dd041a831da00ab06b9024581af4000204890357808440d36069d0568833240d320ac7024181ad4091a0f91002a81aa400ff008d003cc0b3c11f1005583ed81f7c0f1a0041845283ac2007b06b9024581af4000204890357808440d36069d0568833240d320ac7024181ad4091a003d03f081afc1f220445035c8120c0d6a048b035e800f40fc2103d035f81c6c08fa06b7024481abc0002007900ae801541c3e075300d980b340531003d835c8122c0d7a0001024481abc0422069b034e82b441992069905638432c0d52003d00468010200ab000103928122c0d7a04890357808440d36069d0568833240d320ac7024181ad4219606b307fb837940e220041002a802341f5e007b862581aa200f307b503e081abc0422069b034e82b44199206990563828540a7610410352842cc0d66004b06ec4011e091206af023e81adc0d32069d0568833240d9610bb006e80d040ec60f9303df81ee40f6a07c1024581af400020211034d82b1c091a116d07c78115402ba10410359401060f6a07ad034e82b441992069b034c8208c155a004d07a6400f60d72048b035e800040d52008d039281efc0e3607c1024481abc0422069b034e82b441992069905638120c0d6a048d000483e5420aa104f035882aac08760e1f024f80b5402ba0ffd081e84042002307b503e081ae4091606bd0000812240d5e0211034d81a7415a20cc9034c82b1c08fa06b7024181ad4091a10cb035681a840eca09310065800440d52072300468329401fa00ed00788115401ce00df03598144c208204b702128057405be10b08008c1ab40d36069d035081d940f7e06b9024581af40002048903578084408fa06b7024181ad40682048d0568833240d3207e103ed81f7c207a08a5000880c540eda06a708408021c04ba10b1013781c9404f2110e8008c1a6c0d720483035a81a740fbe0f11024581af40fc2103d035f800040d5a06a103b283e8c0d320ad10664824c4091206af010882b1c0682048d076d80cf40022045304f88356c1f2204a3076e400460fbe0699034e82b441992069b049881ab40d42076503e081ae4091606bd0000812240d5e02110246842c41fda104907d0400061d9e0699035081a6c0d3a06ad056881a8c19920871000081aa4073a07cb07ac800441f0d) (ReplayFast.packedGroup 2 0x3107e281ba400020fa3035c8112c2196069d0568833240d36069f034c8310c18be08d107e381acc097a049b0441812740d7e06f70040802440d5207d103ed8321a01230759009f81c940e6e0be5001f8011c022a08bd04a08003c001a1027008740206066a007f819b8118418390047839282f94007e0041802c800a200630001035c8432c0d3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x51301eb812dc1c3e042501f781db408c20338805dc3f140dd20fa303b181c940d3a0ad1066481a6c0d32008b05f282e8c00b203c905d380fbc013303d70359402460d62) (ReplayFast.packedGroup 0 0x61c112c0d66))))
def a20 : List (Nat × Nat) := [(0,0x264068028), (4,0x2000ff07883641700b404c82200c0034), (8,0x6c034018c0c405a0220090034), (22,0xaa80f8070835819009904501e40b005702a81240700370148044014007), (24,0x7f83c41b00b805a026411006803000d0020008), (30,0x7883841680a004f8220068010), (32,0x9481400600200088038018008), (35,0xaa80a804501a00a004101480900320110070030014008), (42,0x15502500a804501e40d004101780a4014008), (60,0x17807c01f40f206802a8124082038), (61,0x3fc1c20b404c81e4072034), (63,0xdd06c03541a00c905c0280132095044021c090018), (64,0x6e83601aa0d006482e0140099044021c090018), (67,0x2000ff07083341780b404f02700f8034), (72,0x1fe0f106c03541980c905c02d0140099044021c0d006002400d0028008), (76,0x1920c705a021c09c034), (93,0x3601aa0d006482d0150090044021c0d004802080d005202000c8050022008), (97,0x7f83c41c20d806a83241700b404c822010e0600270120068018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29022981a740002069b07d481af400f610cb01a782b441992069902d781f44096e0c4301738139c0ce206a507f38288413d6021303e081afc155a0a07013c8124400771145035a400a6189606a7022981a740002069b07d481af400f610cb01a782b441992069902d781f440fbe03c10477842d40d4a00490014812dc188604e703388126c094a0fe7035a81afc042600378556800ce04f211448014c1a940de60781000e8114c0d3a06ad034d81a84109a000107d481c94219606b3082b83f141f46076d03748015c00b20071008a8018c00d610b3011181c2c0dfe0da30407820440d7e06b1009f82b04005200a3001b800cc11a20793019d400d608a6069d035681a6c0d42084d01a7816bc0fa200b103208194c096208d1008c825fc0d4e003503bd81e4c210210af05bb400d6069e07d102d781a6c0d3a00b1008c825fc0d4e04ad035681a84109a06bd003d80004219600f50502800d4210207c303d78004c02890035834d81a740b5e034f0058822940dee07d1008c825fc0d4e04530329823440ca204b1025e812b40c8206ad03508213400020fa90392801ec2196001d085780cec028a071d0407820440d7e06b1025581bb40612002903b2800ec006a0fa307d68028c0d4a0ac100248051e022a005680a2c195c08a6069d034d83ea40e4a0ad1066481a640b5e07d106d18285413a210b303528084c0092009d00a0c25841559011983ed81f7c114900b583e8810ec1886068d0510402c608a60653026e4022e09fa053f02a08083c0107044b03574013609160001035681a740d3606a1003d83eac0106008b052f8153c09e604e904408168c16ba0311057e400fe069e07d1045681f04073e05ad057081a740002069b07d482b4419920699086581454007e06830342814fc0b3210bf02a783eac1559003f828a80d3c0fa208ad03d681f04073e05ad057081acc0916069d000081a6c1f520ad1066481ab40d420699086580e241836076f06f2824bc0f2e004d054e819ec0116067d062f8208c0a7e021503574004e001e001304df81a92001b06b10359804fc0dda069d034d83ea40e4a07d1080983e74004a051501d48004c1835000783e880d3c0b5a06b3034e800040d360fa9039282b44199206a1034c81af400f600b1007a82a6400a600b503588404c0dda051501d483e74004a0caf00038004c001a092f042a82d0c1682076303b980f04150a0043001f83cd4020f0f5d019d4014e000210cb034e81a6c1f5207250568833240d3204830244811f40d6a06af035b80844106200fd0029832940e220ff7085d402d6088a069d000081a6c1f5207250568833240d3200f5054c81f44069e05ad007b82814020e00b5037683e74004a06a500038004c0a2a0b430497821540f1a08a5054f4041e0d3a0001034d83ea40e4a0ad1066481a64153206bd003d8432c0d5e021100838014c194a07110087c3a3421750107835e800040d5e02110222801ec0fa2034f02d681a740d360fa9007e809e4106206b70822812c403ca004300cc8139c04d60c93024b80382016b069d034d816b4069e0445007b828140d7a007b03e88000421960fa9039282b4419920699005a80794008601e1062581a9c140e0c9303ed81afc114a04e7024b83d8402020bd9013c83832020305010417403de095a0ea4805ac1114102206bd003d81f44069e05ad000081c940d3a0ad1066481a6c0d320ec90468841141ad6083306f081ad4094606b7035f82814208e103d01e0825fc016a06a7051e809e4055e110f0455814041d7100f5835e801ec0fa2034f02d6800042196069d034d83ea415a20cc9034c81154028e0143009f8052c0d5e06b106f58209c09120ca9040883784208e0087035284404208a0833035a8281c12fe02cf055681adc0d4e00f1813c836a20163034f0359802c408aa014700a1804fc0d5e06b102448128411a100b183ef80d3c0b5a06b3034e800040d360fa9039282b4419920699054c802c4088a08c9025080c1c1262113d035282c0c07520de90195841fa0163069d000081a6c1f5207250568833240d660699054c81f7c0f020783035e801ec0fa205ad086581a840d621013037681454160603a907ce80094016200070009824bc1662085501c283e8c17f60c2903818015c117a075503ac814fc15fe06bf04c9820d412e500ed80a1804fc029606af046381ac201cf039f024581f44069e05ad034e800040d360fa9039282b4419920699001282a640dda06b104088111420960de900218124c208e00df8502822b201bb07d101a7816b40d4e06b3034e81a6c0002007b07d5802240d7a0c870245832640fb609090452803642026044508254036608aa0147026e4012e0096004d047581a92019b0699034d81a7415a20cc904978208c155a004d07d781a94018b05150475402460e4a0155016a82e82011b06b902258000400120031039280244011a0ed50184828d4078e0b21061f80fa407de0ac9027581af400f600c5024b812640d6206bf016780334187a104101a780d2c1f6500cd837681ae400f6000103928432c0d3a0ad1066481ab40d36069903598405c027e04b105f38317c0197034f05a5403160d7206ad06dc8387c202d008d80048024400020031039281ae42196069d0568833240d36069907e283e8c0dd2008d047182abc1d9206bd01eb80d2c06a2007b0359802ee00a6005905d3402460d72069d034d81aa4069e07d107d340236011a030d0358800c41f8a06e9000083e8c0d72044b03928432c0d3a0ad1066481a6c0d320c3f004882f9400b200bb03598030e0a2603d7025b844b201770001039283e8c2196069b034e82b441992069905f280164187e0fc50374804fc16da0d75002380cfc001e0cad0352402460062008d0186830fc0d62000107d181c940d7210cb019a8030c0672034b05b680c5400b20fab0029402360d62003107e281ba400020fa303b181ae408960725086580244069e034b01a881aa4017600c305b6801641272005301e480234159206bc8061c030c0d71) (ReplayFast.packedGroup 3 0xde21960ad1066481a640906048902468122c08fa06b5035781af40d6e0211003d82f64005a00fd0497842ec18c60ed900a183caa0053034f001b81f7c11ee0028801bc114c069e069d034d816bc0fa20115026e8139c0ce200370510803d40f8208f6808ac12b414750037800e8114c0d3a06ad034d81a84109a000107d480d3c0b5e07d1008a81f040fb607e1008c81afc09ba064703388233c142a066f001b8268c1105003783528312c0d4e069d035681a6c0d42084d00008432c069e0ad1066481a640d6a010701d581e5c15c20ad50044800dc0d790107882b81d8c0eda0106808ac0074069e03c104778281c075610570419812440ec6076d03238041a01eb))
def a21 : List (Nat × Nat) := [(3,0x8803fc1f00f107083381820b404c8240068011), (6,0x22010007f83c419c0cc06082e01680a004800d0052011), (9,0x1fe0f105f02d01600aa02780d002200f), (20,0x7f83c41c20d806082d01320910478100068011), (25,0x9483e00fa07903401840aa038), (26,0x2200ff07c03c41c20d806082d01320910278104068011), (27,0xff07083641680b00500264124091045022006e03401800a4022008), (29,0x2f00f806a02d00fa0790340184070034), (31,0x4a01fe0f907883841bc0ce06082f81680af04c8240068011), (37,0xff07702dc16808e01a00a404e007), (38,0x8003fc1f20f107703841bc0be05c02d014009c04c8104072034), (41,0x3841b20b404c82400f205002780e0068011), (65,0x1e20e106882d0090034), (69,0x4001f20f107703b01c20b405801a4068029), (70,0x2000ff07883541920b805a02641100680300120068008), (72,0xc005402400f207103401340820380148080022008), (88,0x2000f107083781b00c10500244082011), (90,0xff07883b01c20d80678304140041), (93,0x155015009004501a009e03801800a40480200088030014008), (97,0x2200ff07883841a00cf064821c09c0300100044018008), (98,0x3fc1e20b7057829811c02e), (101,0x2800e105082640fa07902080e0060020), (102,0x9403fc1e20b4054023810c06801c00d0052008), (108,0x10007883841bc0d8050014409e011), (110,0x11007f83c41c20ce06082d816809904800e4068011), (111,0x3fc1f20da06082f01600a004e026412408a), (115,0x8803fc1f20f1070830416809e04e026412005002780d002200e), (118,0x10007c83c41680b0028813c068011), (120,0x12907c02000f206802b8154070037), (123,0x8003fc1c20db06c034019a0a0), (128,0x100078838419a0c905801e40d2029), (131,0x1b00d406702d015c0a20500278138099047822003000e), (135,0x1550220090028013c0600110060028010004), (138,0x4001fe0e106f830416009c04c8248114040), (140,0x3fc1c20df06082f412408a), (160,0x155015c0a804501b80d003e01c00c005e0290130038014008), (162,0x7f83c41d80e106082d015009103c810407003701a00a402200e), (163,0xa682a00700300148098048008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x10b50352801240166043b025b8310c09ce0883041a81ad40d7e00d301068084c1fcd00d38392800cc221d00b3835281a740002069b07d481c940d7a007b086581acc000e000f0056c016400df006f0035c01ac00e30705002b400ae069e0001034e82b44199206ad034d81a840d3205af03e8842c41f16084d02298396c21420feb03df81bc40ef6077d07c9800f415ce02e10359824c407820115050381ac41f4603a5026e8139c092a013b044181afc0d6a010703ac8034c151e002b0031c3a0c1e150027800081c8c069e0ad1035681a740d3606a102d781f4400b200710013842c41f16084d02298396c214207c307c982b9c05c206b3035280124013a00630032c42cc04460da28013c1af400f60001086580d3c003a00350003400160d4e06a1034d81a740d5a0ad103df83e2c0f82000102d781f44016a006501d4842d407760029005681af4091600050045813f4004b059102b740016000206a70352801240d3a069b07d481c942196034f0568833240d320bd905c9841e40e0a0711085d8001400d6006f006e80094004e01e30621402b6000206a1034d81a740d5a0ad103df83e2c0e4a0cc9034c801ec0159006582d781a9c016a0001035081a6c0d3a06ad056881efc1f16072501a7833240d320ae1003283eac091600b2805ac00040d42069b034e81ab415a207bf07c581c941992069901cf80224016706bd0056c03d4221d0065835381a740002069b035081ab415a207bf07c583ea40e4a011903d681f04069e0cc9034c816bc0fa20ae1005a800741f5606b3088780364002600f500a181af400de008b001f842cc0d4a0a0d0024802740e120f9a8026c00740d3a0001034d83ea40e4610cb01a7816bc0fa2039904bf80e9c1dc207c1038d81eb40fbe0119035f802d40d660013009f8050c00b2006f014f803f400f600ad005981af414be054f0026800fc110210b3029481a9400ca10b7026e8139c0e1601b5014c4050e0b5e06b3006c81a740d360fa903e8829bc001a0aa50437404fe01ea06bd027e8297a01fb069d0568833240d36069905568208c0d4a03630421403d6041a021301088020c119d0035834e81a6c1f5207230568833240d320c43005a81a3410220fe7035881a2c17d6005905ec4007600020723086580d3c0d3a0ad1066481ab40d3606a1034c816bc0fa2084d0229819040ca600b104198310c11a204b1008c81acc0ca2097f035383eac01ea1081000e842bc15aa033b035e800d40f260145002c8203c1022110f02558195404220461011e403d60002034f03e8816bc12fe0fab03538432c0d3a069b03e181ebc0ef60a0504568004c028a06bc8014c114c0d3a06ad034d81a84109a000107d481c942196034f02d781f44189606a7001b800a4210207c303df81de40ef608f7064380f0411de0a0703b2804540d7a008901d280eac0d4a083307d18139c00920671002b820d4110609d1013c81afc0d6a066f08a2400de0d3a06ad034d81a84109a000107d481c94006d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x71106eb82832008705af01a7800042196002b002683eac003a06a7001a81acc01b2069d034d83ea40e460ad1066481a6400b20027054c80e7c0086086f0006400160002034f0865800ac009a0fab000e81a9c006a06b3034e81a6c0fa207ad008c80014077603bd002c8004c0285002b81a781a740d3605af03e88312c00560029004481f040e3607e103ef80464000a005901508034c0d660007007680e7c19320aa7007380376001e06a48069c1afc0d3a069b02d781f440a26043b06218288409ce01b5034981a5c0ea602d1014d81a540b3603ab01d4828140d4a07e508534022600560029062581a9c069e0001034e82b441992069b034c816bc0fa208f7064380f0411de06bd004480e940756) (ReplayFast.packedGroup 2 0x8705af03e882f64008606a5000780124013a00ed00594010e069e000103e880ea4115a0056801fc0004069e10cb0015801341f56001d0353800d40d66069d034d83ea40e460ad1066481a640b5e07d1006c8010c17b2000f01d4800fc00af06bd01068084c0422008306364003e0d3a069b07d481c8c0d4a004900078015c0e0a))))
def a22 : List (Nat × Nat) := [(2,0x1fe0f107083601820bd05a0264068011), (7,0x12805a02b8150090028013c08203801b80d0052011), (14,0x3fc1e20e106c03041680990488104068011), (18,0x10007f83e41de0e806c02fc170078), (19,0x9483fc1f00f107083601820b404c810406e034), (20,0x1fe0f107083041680990488100068011), (21,0xff07883841b00c105a0264080034), (26,0x7f83c41c20d806783041680a8050024008203801b80d0052011), (27,0x3fc1c20d905a02c014009904880dc068011), (31,0x1fe0f107083781b00c105a0264068011), (33,0x15502500ff078838419c0c105e02d0150099048022809e04101c00dc0680300148044014008), (38,0x3fc1e20e106c030416e0b404c8104068011), (49,0x2aa037419808a04201b00aa05002681100480140060028010005), (50,0x8003c41d80e104881bc09e02f), (53,0x9704a015c0a801f00e006002f014809801c008), (55,0x94044415c0a801f00e006002f014809801c008), (56,0x9402a007003001580a404c008), (86,0x44415c0a801f00e006002f014809801c008), (90,0x4a02000f1070830417a0b905a026406e034), (110,0x1680ae02780d002200f), (122,0x100078838417a0b403c81a4068029), (126,0x2500ff07882f816e0b405802a815006801c00d0052008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2267 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2267 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2267 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2267 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 56, outRef (256+i.val) < 2267 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 312) : outRef (i) < 2267 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 312 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 312 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 312 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 312 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 312 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 312 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 312 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 312 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 312 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 312 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 312 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 312 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 312 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 312 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 312 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 312 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 312 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 312 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 312 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 312 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 312 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 312 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 312 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 312 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 312 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 312 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 312 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 312 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 312 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 312 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 312 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 312 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 312 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 312 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 312 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 27, newAt (2240+i.val) < 312 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2267) : newAt (i) < 312 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_18 : i < 1152
  · by_cases hp0_9 : i < 576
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
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_13 : i < 832
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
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
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9517
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9517 < 312 := by omega
    have rr := routeEq (i-9517) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9517+(i-9517) by omega]
    change Replay.Sat f (wantedMask (i-9517))
    rw [ne]
    exact good _
