import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xbcda7a04e227348909d92b69580af05752b415a4aa855d2a652c2921d3ce904e82739398a1250839a1430a167363a48928c2c24b12d093cf147453219904d501500a79a68d2a14a0a4991c11208831f14b8a4c1b30df149c6e83f51ff04c07f23f809584a8250127 else 0x73639982ee17673b85cdcde17073585bdccee4a05ab8f41660b271b5f76f9d7c3bda5e7d05482d42820e119ccef5691fb1938ac25641fc15987eb64bab05a26ac73af9d793b275c3bea762f9b7c23359aa4d4c969645df02f6579c5670e852683a41e20ec88117b1) else (if page < 3 then 0x7869e8e0f97f386419f4d66e7e8414248cbae4f82ac1520665ec81c9798b865c277f1754ba8faf776bbb0bbc5dd7fc3bd9deafa97d45fc6fcb7d17fd3fdc7c83db1e939e1e917f0bf25f16f6c3531b38d7afc77cfbe25e81e04efb1508a8854a2b1156bc0dc7ce70 else 0x56f2bc202aadd9012bbe028a0b5162829454a09512a819442a07511e0270037fcbfa5f9efa57c8bdd5e9515b02445723051788b7458a38a1a300186644ba0127f3000433cfeb0ce80040121967db3eb3ee8fb108c7d943f1f710883d59e75e207a48423c18f4f0c9)) else (if page < 6 then (if page < 5 then 0xc0c605701b7eb893354daead6b6b935d3033817c0a6032fef7ea69db4d9a6911c981346e2051eb940605b0277f6bf4df52f950dd672b38d9c0cdc876b2ee1b2caa65d32de1af09684cc26302580ac03600affb7f5bf45f4ef937bbbd32d05660b3c59ac0fa3a51fd else 0xaa7d41ab0150da86554aaa3507a371c48e2671438f9c64f83557a971ef2a59528aa0512cd75541a24511ea7a6619fccfe28c64a32521850c1a611307d3c4c194d9a7b10a69e54efa7750f687943b7004679bed1a36fcb7f1c111988d037fa4d0e0a8cd468634b265) else (if page < 7 then 0x6bf58c6b06d80b325616c59682b3133a2abad01ab0d80eab8d00ab0556ecc155f63c31c98eb546aa4551ebe8cc05b1d93a9d6a8b5462a5d5e6af4a7ed3eebe34774d02689486a3f520d1552e1454a29d14abd08c747b23c51e150f479a3caab08efa8455bea1750a else (if page < 8 then 0x7c63e16d62f597abdb99eab6e5b725b72daaee3764bb29da8ece79cdb4de6b6afb56db01e6d6bdb5e5aa6d88e86744d179d1145c743d16ed776ba72d397e81ee59a07397681ae5ca065aaed54dc06eab719b8559c70a386eb4559eb23d61ac5b582b31d8adb07588 else 0x89f562ee1370589255ee241576b7ddcb6def72cb7b43caacd6dbab4d58edb156bab25b6aacf0c285ac2eee55070a9b5ad2e3b719824c11aa3504ba8cc11ea3b517b67547e095518b68546ed9afda7edbf99fc4fdc80f540e02f500a8154069fd6c2b60dc069b0f7f)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xb36dd02ee52a7b35dcfaf19733b98de2ac8b253925c94249b717907d8e6c6d63b90758de42363db8758fae1f70bbb7dc36efb7778e6471e3c9609b04583edc3606b065b7adbb763b03d83adc16dfbb646463071818d6c6aab575acad55d4eb1958e89e5c22e73704 else 0x9db4ed277569e9dfda86eb76a2b525d7af0d3c1b51cf0ad4b75fbc3dd82f117949d4ce927453a09cf4eba763693b4b5a626c935e9b05a325fb308ba859be5cf2e2970cb6e5bf2dd97a59e25f167b97b5d1aef3677b3d5d26ef52a295259a25432a3b33d9a6e792a8) else (if page < 12 then 0x28293fc9fa4f92774edef2f3abbcb5e565d179294cde3ef0b783bb9c73aeb5192bab444ae85734b92dc41fdcfa6b71bd05dcce65b545a71bb36906afd9c19d765e63ed95ac9962555557f2bcc94facd232aa9a732a9e1a3ea4e630a82134e9da3f0a3f8b03041822 else 0x9784b423c11b02e830402f83ac1ce0dd856c2560bb0317f8bec5f0af45788bb0622ae6d71eb68530a60988290e36c30dd86c325705b78943a9fe4f82770f2c7913b89dbcece7653b11d74eb26503279814c065d82e6172cb925be2d51694abc54f2a2150ca7c506)) else (if page < 15 then (if page < 14 then 0xa6ed36e7e5458a21d10687d434a1950267fd3fc9f9cfba7d93c39e83f15f891f07a73d30fa6d3d3e93445a20d15527b43caf8b454e494d538eab64dcc7d1a883836a10e0525837b495295c6fca52492a96149492e051b47cfde7d11c20de00d43751b9819c2c814d else 0xb7fdbf2dfd782bb35bf6c456efb775dc2bf16c9bb5dadaec95c6bbfddc6edd769b755c82e3f68bb40d9fea2d649a8ad44aa29627a68d3a6d1d4e6af2538abc164aa72d922bbd624a71d882bbb61eb0d502abb9407a7bd512b0357fa7ad5c2953685ac7d61eadd3f6) else (if page < 16 then 0x1bd20c51608786e2b3685549d7970441da56efa8b9c5b9fdef837c3a26114b26a7ff289c08688b093520911b09e1b7cf224b6b3eae6acd218139a9c156d95224af1cf99ea9014840b31cfa95d61059d4ad114f4b1442d310cdf17e42a2a84508fa2b295952f1b653 else (if page < 17 then 0x17008cfbe90a0060321a1ac48623b895c490f9c1c60db069833c1760b56464be5c70f094b2b0b09c36c9dc8ea524c3b75074eac6dec58631f0bc59c1e4094b2582b893d706af3e3814950eead383a09d0a6c69a6aab459a8329972545215d374ad9e637526db4ea else 0x43ad85088b421a1229f6838c87750227511edc424eb52abac3bb392cc82b9149b58057248fa47badfb3519035e59e8d72a84a72256819c0e01555840d75551b5c49afb3893804c35a91c599ab4a01debb0dd78bc81a28ccc6680f007603a81ce0ef07403981da0ee))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x833bad9d60c7a7578a419095539f32a61d8b23a74bb6f8dfed3392aa6fd077241469d2a1cac35766b2e107754bf6d052dd02f2b175091b1d7e8331c7228e6344c163f48a2ba542241913110f524e43f4f587a68c043da05a49882f43b22590dd0ac1cf21de148cde else 0xa92126493848639381edb961174f2d058e0271062306bc58d3db3ab231597019644830c52613df0d44e70b8c9b1296c89a34924a1410b106281313303fc273e8d67ef2ca9b9e6fa7cfc0a151d1b796d21f4de052945ad27477cc7427490c9ec44345ce90c08df413) else (if page < 21 then 0x13e4b8e5a68297b785b4a3e3a975522b107e71e38a91601252b39e90889048259a550abec2d5d0427d73d09d47554c89e0cdaa9a09296c8318808856b95cb78eba9f031b6690edc12e5a12172d4758636d1dc0db0921c081b5c6e436eb6b1dbf4c26d8b6b684f3d7 else 0x9a19cf646685696e20d562b31b24da71129b3d84290ae508534dae0bc30918b2174f917c97eb2654286f00401cb11e099c4d22f78b3ba727e01aa11692a840cf9304bc0d00a28861271d01d4924838e2110b3048d040cb49d4f2ce96780c5095594245bae09252ae)) else (if page < 24 then (if page < 23 then 0x1120da90830c1873cdbc27e0f23ff88b1086fcf40aab650275afa90bdb430a2ec0540c59cf92ad6d3a11657b3241beb6edc8f66e6dac90107d3901f8b70683b32a314a08e39747a6f2a0ace7134b96293d16101ee8b6aaccaea5228b422a98df42f3ff2095004c68 else 0x11d4b41fd409f44f0c6c72af7842b927c7c364b45e85509524b642891d9d804b51d9d2906c1344a32cb590e54ba42015e2718cad49f0af4768e21834bcbec6b5b544d87b1118811a143a4a43138194e8e3cbae3969c1d270726b1759b4240ff8b102943586262390) else (if page < 25 then 0x4083b35a6f12b11ccf652107cc3f119b009ed94a82aee268a3af23991c9ecd3e35e1304278d09f06055f2b24f5f0aa8f747bd2d1acac8247b23d721f5551b5e08f616407d79ed9c75eab4569251a1aac5623e523991a36cd55f46c1d711e095c8b342d0f183054b0 else (if page < 26 then 0xa00193463484884d211d63533899100d436a3a85d255f98646f729c8119ef29c54e30b5806946d06e4aaac549561dab33178132d008adf0ccd65d164255d3cca5e4e6ac6d2481da9f088fca3623208a050db3ebf23e22bc457818d1378aca8c43c7948c8068fa7b9 else 0x1e64dde594afa5d4113211b08e9f11355fe6f2c72c13148ad4d37b40a5e0a0b4f47728ba3a88de000d32e527212267c3a88c24621432b8d55c70d42c2c9c972859405377ceec369444225e442ae17ba81de4ad4397323989cc694b1f69a32d35401228bd78959644)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x36f91c5d1eedb5daa2115f13425b50e6417cbf0431ae7181e29b954a1a97c5029669c49c4feeb90fc1d347a847f7d23dc644e053a1317387b8f8421e068242b4595499b9c2ca0a03a640d43d5219516badd14d34630f987970cbef83c15a95f703607c881cb0f2de else 0x61a2e21744bc54c02b98468ab85baad9446a1a7444912d39697a169208225a81e5eb9de0922f8f61aaf81a4cb920fe8a6053229a5ba334a990158146b0853027c6436d44d4b810e60752856f02ee5d912400c21ef603c2a5792ac05ec0e492fa6d0368aefe98f404) else (if page < 30 then 0x236a2857e32af5c1c8527d0bbe433095978682c3412c816f66d7339ac3d3b6c1b1184629ef6516a63064d844d912220fb81c20180c313c439ebf33d30650516581619a5fc01443a28aa00d0c444f40e274033a80b4022039d7689342f90e458a2f2164a60d7fcbad else 0xd02e30f0898b0d04628b0a5973c40e5a742d964d0766773f59a9c83666b3a58dfc2ae23315988ac3ee3db1f5934c31664f0df96ec9ee2a33b59b4cf4629b16387fc8063ef2b5880cf5661332d9b2ce568531418e4caf65ab143933cbf64e325c81f1942e5d03aba6)) else (if page < 33 then (if page < 32 then 0xda36cf3735b4ad8a6cbf6d1aaad606e2b5adb85d3e6ac75c5aeed9b6ceb665aa8d2def97517bc2de1ec7f7b9b43d456bc7727abfd85eafb643afdd33eaf7575baed476c975e5acbcd563ff46d968c8c66e73bf8e5c7ce7bf20f96fcec61cb471972c7f63474458b2 else 0xe6af2fb861ccfe64f203863c2ce17eae7707abbd626e0b701b5dd6dee7f621b28d676b9756bb1adbc6de75dbba0d736c774c7ae7dad6bd76d7b23d726d234bdb2cd976d374bfbd1d896e7372bb45dbfea97737bbfdec6abf7b3b99dc4ec5b677adcdd569ab521b94) else (if page < 34 then 0xe0f71ff9b1ce5e41723f963cd1e32724f8e7cbce5472ab9fdd0ce88f39f85dc21e6cf1638f7c88e3e7407845bf8e8773b7857bede7071a795bc4be19f1a38c3d09e2771ab8bfcdce04f1e386bcb8e0973ffa09ca5e206ffb9f7c5de4bf25793dc19e3372eb865cce else (if page < 35 then 0xe65f21797fc2ae6372f79adcc8e63f11ba0dc42e747263981c51e0a731786dcdbe26708f84fce6e6ef2cf9c3cb0e5bf047821d19e2df0a79a9cb2e82f34fa37bffe2e72ef903d0de3f72337efcdfe8e707f9bdc5ae30705b94dca7e48f0b7921c87e4df33790dc96 else 0x1d20e61f0fb985c92e60f31395fccc))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x19800702c0a314209d2870780cf30c0950930430a90b918d0af08c8c54820f30270ae05d06e0b00ad08f06802009b4e00d605707c30d09c09407b06d1db04807d0bf0920890160013080330650260b728831b03b60f47027413602e070061010 else 0x6051a4924b905522504e0060440770ab02b05209a4ab0b104d0240830b602903a16b4970450ed01330b29a0540a706303706605b0f004a09e03d08736309700b0ee0d803f02d0b20840b407908d04700309002a0d30d21701200aa01705305a) else (if page < 3 then 0x1b00213501c08544409f00c00419a23403e3d30320500580760b507e2712bb08617400e05119c0811b10410ca06f38b0a200f0c208b08231802506a05605c0c308a0640c50c70ac1990a10bd05e6075220a60350960b808e2410110c845c01e else (if page < 4 then 0x4120a42bf0120bc3963d739a06c0670a00d105f04f0190421b52954c24b562660111711601a41c07122203902807204601807f2700980a50750740221840880380d50f20db7db0c020919b3052441bf0300050ff29b05900000904c00a00d01d else 0x734cc04b0368c71a102f1c60d90080990bb0b30fe0c9080635)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x292d0b311041a9c6d52fc351111072ca22ca8500ca23d3a120d6e215031326e88b62222288a0180bc5fb9de2df21046231132bf106004f2a182b82ab0989071f1e192b7252f820c5 else 0x6f2b42a1d0cc449a383b2bdb4d988385ca025089c30f788a6222237b1781a9330444027f79a3050962e9018cb00f25cf662209cd4eb1791e4dec38716e221625b80ce7719bc14711) else (if page < 3 then 0xa4451afb82c446286059b15c4e82140e026178a44a903a90c651130a25b6fe1e27d1cf55c968741b109ca0cdc2b21c6a1a1a04e224912214982e4e25024d62c2a9764f36a6d4b01 else 0x6440e231188c46231188c46231115b4e225c88950cd1188c46231188c46231188c46231188c4623116944610538887da91123919e9111bc46231188a8a048248c4525114aa7622d0)) else (if page < 6 then (if page < 5 then 0x88c46231188c462311888117b1188c46231188c46231188c46231188c46231188c46224488c46231188c46231174ba2231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c4622a988c46224588c46231134c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311888ee2311) else (if page < 7 then 0x65c46231188c46231188c45df1188c45491188c46231188c46231188c46231188c46171188c4622a6672d91e3f88c46231188c46231188c44611188c46231188c4622d788c462311 else (if page < 8 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c4623110bc46231188c46231188c46231188c46231188c46231188c26231188c462311 else 0x88c46231188c46231188c4622b588c46231188c46231188c46231188c44f51188b92231188c46231188c46231188c46231188c46231188c46231188c459f1188c46231188c462311)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x88c46231188c46231188c46220588c4558dd88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c4622cc88c450911 else 0x7ec46231155c46231188c46231188c46231188c46231188c46231188c46231188c46231188c4623116398e231188c45dd1188c46231188c46231188c46220a1cc46231188c462311) else (if page < 12 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231104c46229a88c46231188c46231188c44383632446220f88c459b1188c462311)) else (if page < 15 then (if page < 14 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c4623112bc46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188be2231188bea231188c46231188c46231150446231188c46231188c462311) else (if page < 16 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c4623117cc46231159c46231188c46231188c46231188c46231188c462311 else (if page < 17 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c4622e688c46231188c46231188bfe231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46220688c46231188c46231188c46231188c46231188c46228188c46231188c46231188c46231188c46231188c46231188c4622ba88c462311))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x88c46231188c44f91188c45d91188c46231188c46231138c46231188c46231188c46231188c46231188c462311344462311889f6231188c46231188c46231188c462311888b22311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46222088c46231188c46231188c46231188c46231188c46230f88c46231188c46231188bb62311) else (if page < 21 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188a2a231188c462311889fa231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311)) else (if page < 24 then (if page < 23 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311) else (if page < 25 then 0x88c46231188c46231188c46011188c46231188c46231188c46231188bae231188c46231188c46231188c46231188c46231188c46231103c46231188c46231145c46231188c45d511 else (if page < 26 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311) else (if page < 30 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311)) else (if page < 33 then (if page < 32 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231168c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311) else (if page < 34 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else (if page < 35 then 0x88c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c46231188c462311 else 0x22311864445b1188c462311))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x948447c81a40720299401a007003001480980480089402a007003001480980480089402a00d003801800a404c0249402a00d00300148098048008d2039014809f901b80a404fb80bc04e007a7014809c00f4e037014809f7014809c00f4e02f014809ef014809c00fb80bc052027a10308084023420410108046840c202100cd08104042019a1010806402384042019008c101080640238404201d008c101080740238404201d00ce1010807c0230404201f008e1010807c033840b202100cc60130058010006402c01400446013005801c008003201600a46013005801c006402c01400446013005801c008003201600446013005801c00800320140044c81640720199901c80840333203900c80566404201900acb815c06e0179701b805c00f5c06e017003cb815c032017ae03700c805eb806402e007dc032017003cc82540320159500c805400b54032015002d500e806402b4209101080470814404201188014006002000880380180088802400a003000880380180089102880840232202100880368808402200f91047804401f3c05e00f003c780bc02200f9e02f008803e3c02200f003cf008803c00f7804401e007f804401e007,0xdc80db20d840d200cbc0c580bf40bc60b990b6c0b3d0b0e0ae10ab20a850a580a2909fa09cb099c096d093f091108e308b508870859082b07fd07cf076b070706a3063f05db05ac057d054e051f04f004c1049304640436040803db03ac037d034f032102f202c4026001fc01cd019e01700141011300e400b600870059002c0000) else (0x1a40a2049023d1027812408f8e057023801f1c09e047003e3815c09e047ae04f023801f1c0ae049023d7024811c00f8e04f024811e7812408e007ae04f024811f140aa04d022e2812408a005c502a812408b54092045002cd024811400b5409a049022d0426f41097d042534108cd0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203c01c00c00418204101c80870408203f01cdf81fc07e02ffe03f017807efc0fe03f01bff01f80dc05ffc07e03b017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc05ffc08203f01dc101f80ec05fe407202900cc101c80a4033e4072037014f20370148066080e406e0198203901b80a66e12f9b84a66c0b603b00f8070037013005adc0ee03700bf701f80dc02f6e03f01b809edc07e03901bcbc2532f08ccbc223fc0de03f017cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260075e02b013803e52119,0xca10c730c450c160be70bb80b8a0b5b0b2d0afe0ad00aa20a730a440a1509e709b9098b0975095f09490933091d08b9085507f1078d075e072f070006d206a306750647061905eb05bd058f05610533050504d704a9047b044e042003f203dc03c603620333030502d602a70291027b0265023701d3016f010b00a7004300160000)) else (if page < 3 then (0x6102c815c093640ae05500ce102c815c0ab570a4e102f81640af5606b01d80bc05802b811802dae05f02b805fb81640ae047c205d02c8157540ea05d02af502e815402bd40ba055022e9815c0aa053b605702a814e040e2061028e881c40a2011d103881840a3c40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026f10288134093840a204d024f1028813c023840a204f008f1030814409fc40a204f024e1028813c093c40a204f026e1028813c09b4f0a4d3c2834f097f1037814409f840be051027d3819c06e02f014009e04a00753819c06e02f014009e04600753819c06e02f013c0940460076f02f813c08fbc0be04f025d342934d0a0d342534d08cd3019806c028013409404400653019806c02e014009a04a00653019806c02e014009a04400652428349097d2425349088f10348144093840b2051024d200d0058028012408c044004520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c01400920440046481a40a2049d2059024811748164092047,0xcef0cc10c930c650c4f0c210bbd0b8e0b600b320b030ad50aa70a780a4a0a1b09ec09bd098f09610933090508d708a9087b084d081f07f107c3079507670739070b06dd06c706b1069b066d063f05db0577051304e504b704a1048b0475045f03fb03970333031d030702f102db02ad027f021b01b7015300ef008b005c002e0000) else (0x1fc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe90348124053d207903480a7c81a4092029e903881a4053c40d2049014f903881a4053a40ca049014f10348194053a40ce049014f1034819c053610abd8429f610a6d84293610a0d8425f61094d8423361088d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840a2021df03f817c0affc0be057027ff02f816c0afbe07f030817f7c0c205f027e102f813c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813f0817c0b604fc205f02d815fe81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81840ba05bc205d02d8137081740b6055f206102c806708164092019f206102c8127081640aa019f206102c8157081640aa049c205902b8067c81840b2057,0xc2d0bff0bd00ba10b730b440b160ae80ab90a8a0a5c0a2d09ff09d109a3097509470919090308ed08d708c108ab0895087f0869085307ef078b072706c3065f05fb059705680539050b04dd04ae047f0451042303f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x17f0b8dfc2c37f0abdfc2837e07f02000fe07a03b01b80bd7e07f02000fe076037017807dfe07f03780fff81bc0be03ffe07703780fff81ec0de03fbe85e6fa171be8586fa157be8526fa141be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbf607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2149bc8506f212fbc84a6f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81dc0d2059f703f81dc06fee07f03b815ff81dc0ae037f703c81dc06ffc0f207701bff03c81dc0aff40ea06502afd03c81d40abf40ea07302adc42c3710abdc42ab710a7dc429b710a4dc428371097dc42537108cdc42237007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206c0340140061e20710348146040e206f034c081fc0e206f,0xbf50bdf0bc90bb30b9d0b390ad50aa60a780a4a0a1c0a0609f009da09c409ae0998093408d0086c083d080e07e007b2078407560740072a071406fe06e806d2066e060a05a6054204de04b004810452042403f503c70399036b033d030f02f902e302cd02b702a1028b0275025f02490233021d01b9015500f1008d005e002f0000) else (0x70828413a099a104e8264123c20c1050827f8414209f048e0828413e091e1050827c133820a104f82668413e099048ec02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c8284132019d905c8284133b20b904c82568413209500cec8284132095a104c825c12b720b704c825f5c16e097043db826412e017d705b826412fae09904b821edc132097043db827c1320979904a821402baa09904a821674132095042e802c01400910470230111a00b004882381180880086802c01400910460220021a20a104880468412208d008e8824411e011a1048823c023a20a1048823e4411e08d008d0824411e08dcf057827c11f9e091047803f3c15e091047e7827c12208faf04f824411f9e091047821ebc12208f043cf824411e0878082040c20418082040e20618103881840830104081e40c3020790308106040fa061020c081f40e20418103e81c40c30207d03c8186040fe061020c0410207f038c081fc0e20418103f81c40c30207f03c8186040fe07d030c081fc0fa071,0xd230cf40cc50c960c670c380c090bda0bab0b550aff0aa90a5309fd09a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606b70661060b05b505860557052804f904ca049b046c043d040e03df03b003810352032302f402c4029402650235020601d701a80179014a011b00eb00bc008d005e002f0000)) else (if page < 7 then (0xc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec16f800b905b02d015009801c7c82e4152099c105c8264073f20c105c8267e41820b9054e082e4152099b905b8264073f20b905b8266e416e0a904cfc83041720b7c105c82dc133ec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82dc14e097f705f82dc12fee0b7059825fdc16e0b3053df82e416e037f305b82cc067e60bb05b82cfb817c0b005782a814c08ebe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbbc15e08f017f782fc15e02fef05f82bc11fde0af053823fbc17e0af053f402e01600a90530290111d00b005482981480880147402e01600a90520220051d20b905480a7a41520a5014f482a414e029b7057829c10f520a7043809f9c1520a7043db82a414e087af054829c10f6e0af054829f801800a104f0270130020e10608284043c20a1048808704142091010f08304142091e10508264043820a104c8087841820a104cd08264122021c10508264123c20c105082778414209d048e0828413a091,0xd940d650d360d070cd80ca90c7a0c4b0c1c0bed0b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1096b091508bf089008610832080307d407a50776072006ca0674061e05ef05c005910562053304dd04870431040203d303a403750346031702e802b9028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x7603701a00cd0650230099d80dc068033418808c0267683341960c5eb067832c097d60cd065812fac1b60cd065e7833419604beb0678334197b60cf066832fe41d20d9064f883a41a20c9e806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41a20c9024f483641a20c9e90648314093d20d90648317a41a20c9062f483641920c7d1064831c093d20d1064831f641a20c9063f4832418e0c5df06b833c18fae0c7043811f5c19e0c7023eb833c18e087d7064831c08fae0c9063821f3c1920c7023e7832418e087e7067832418fae0cf064831f3418a085022ea833418a045d5066831410b920c50428117941920c5042ea832418a045d5064831410b9a0c90628117341920c5042f283341920c5d5066832418b820be05e02e01600a00204001820be05e02e016004080030417c0bc05802800810006082f01700b00500102020c10588287041720a1020c041820bf020c041820bf050e082fc1720a1c105f82e4163fe0bf05b827ffc17e0b7057df82dc15e09fff05f82ec16f7e0bb05b82bffc1820bf01fff830417e09f,0xd730d1d0cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200aca0a740a1e09c809720943091408e508b608870858082907fa07cb079c076d073e070f06e006b106820653062405f505c6059705680539050a04db04ac047d044e041f03f003c1036b031402bd02660236020701d701a701780149011a00eb00bc008d005e002f0000) else (0x1c20df067817f841be0cf04fff83841be0cfe106f835c19ffa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337f41c20dd06af083741aa0cdfd06e836c1abba0db06a8337e41b20c902cfc8364192099f90708364193f20d906a8267641aa0c904cfc83641aa0c9f906c835c133b20d70648267e41b20d7064ec835c1aa099f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015be41ea0d906afa03701b00d506202500a9ea0d50698257d41aa0d3062f9836c1ae0d3db06b83541a7e20d1048814744192091028f88344192091e106883240a3c20d106482474419a091028f8834419a091d10668324123c20d10668327c41a20cf048e8833c192051d10678324123c20d106783274419e0cd048e8833c19a0c9de068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc1be0cf027f7837c19e08fcf063823c09fde0cf063823fbc19e0cb047ef833c19608fcf065831c11fde0cf065831f7c19e0cb063f7837c1a20cfec06e034019a0ca0620233b01a00cd065031011804c,0xd6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c109920963093408de08880832080307ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f043003da0384032e02d802820253022401f501c6019701680139010a00db00ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x7f83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f303bfc83dc1e60b7f907b83cc1affe0f907b83cff41f20f506afc83d41e60d5fd07c83d41e70007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00384041e20ef068ff83bc19e06fff077833c15fde0e706782bffc1de0e7057f783ac19e06fef075833c15ffe0ef07581bffc1de0eb057ff83bc1d60cfff07883bc15ffe0f1077833fc41de0e7067ff83c41de0e7f107783ac19ffe0f107783ae020f907883a7e01e00e90730390150068f007483981c80c805401a3e41d20c9034fc83a41920a9f10748324153f20f107482a7e41e20e9064f483941920a9f90748394153f20e90728327c41d20e5064fc83c41d20e5e90738324153f20e907382a7e41d20e7064f883a41ce0c9f907883a41cf0007083781b80d80680182000e106f03601a00a00304001c20dc06c0340140060808384142061e106c82840c301070837414301070837c143c20df06e8286020e106f8377fc1be0cf04fff837c1ae09fdf06b833c0bffe0df06d833ffc1be0db06bef836c1ae0cf,0xd530d240cf50cc60c970c680c390c0a0bdb0bac0b7d0b260acf0a790a2209cb099b096c093d090e08df08b008810852082307f407c5079607670738070906da06aa065405fe05cf05a005710542051304e404b504860457042803f903ca039b036c033d02e6028f0238020801d901a90179014a011a00eb00bc008d005e002f0000) else (0x8083f81f80f807803801010107f03f01e00e00600202020f10608206020f90708306020f90788206020f90788306020f90788386020fd0788306020fd07c8306020fd07c8386020fd07c83c6020ff0788206020ff0788306020ff07c8206020ff07c8306020ff07c8386020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff07b82fc0fffe0f706f81fffc1ee0df05fff83dc1de0bfff07d83dc17f0007e83e81e80ec05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f506e82f7f81f80fb075036817407aff07d83cc0f7fa0fb079836e000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81e80d805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20d903cc041f20d905cc041f20e903cc041f20e905cfc83d41d2079f907a83a41b30107c83d41d3f20f706c82e7e41ee0e905cc041f20f706cc041f20f7074ff83dc16e077ff07b835c0effe0f706b82dfe41ee0b703bfc83dc1ae077f907b835c16ff20f707382dfe41ee0e706bff83e41ee077,0xea40e4d0df60dc60d960d660d360d060cd60ca60c760c460c160be60bb60b860b560b260af60ac60a960a3f09e80991093a08e408b508860857082807f907a2074c06f506c606700641061205bb0564050d04b60460040903b203830353032302f302c4029502650236020701d701a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0xf904c82440f2019008e6826412204d00c8047241320910248064023820990488104032011a904c8244052019008c02080ff83fbfe07efe83f3f60fafc81e3ee0f6fb81dbea0f4f883c3de0eef483a3d2068f08383c2060ef837bba05cec8363ae0d6ea8353a20d0e7813b9a04ce5832b9604ae481238e046e28313820c0e081037e0bedf80fb720b8dc80e36e0b6db80db6a0b4d982cb5e0aed780bb520a8d3829b4e026d0828342020cc826332018cb825b2e016ca82532a014c8824322010c7823b1e00ec48223120088003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641a80d306803301960ca064031c188,0xa4409fb09b20969092008d708c008aa0894087e08680852083c0826081007fa07e407ce07b807a2078c07760760074a0734071e070806f206dc06c606b0069a0684066e06580642062c0616060005ea05d405be05a80592057c05660550053a0524050e04f804e204cc04b604a0048a0474045e04480432041c040603f001f80000) else (0x13803c00f7007801e3802400f3802400f1401200585002f002f02377eee36dec4358ff02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a5a010c069800b402000d2d816803601a5a02b806802eb405400d0051680a301a5a00d00476809801a0062d0126034b404580d2d006800bff07883040fe071020f883241820710248107e41be0a903c817c053f20c705481e408e029c906082a4092041014e082dc15204101b80a7e418209903c8104033920c104c8124082019fd05482640fa02900cfc82a413207901480672415209902480a40338e0a904c811c052019c1054826408202900cdb82a41320370148066cc15209901980a4033920a904a8124052015c1054825408202900aff83e412207f03c8047fc1ea09103f81d4023aa0cd048815409a011ff06482440fe049008f8832412207102480478419209103081240239a0c90488134092011f906082440f2041008f0830412206102080472415e09102480bc023fa0a904881f4052011cd054824409a029008e482a412204901480470415209102080a4023fe09904881fc032011,0xddd0dbd0d9e0d7d0d5d0d3c0d270d170cff0ce70ccf0ca00c710c420c130be40bb50b860b570b280af90ad70ab50a860a570a2809f909d709b5098609640942092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0xcd04882367412208d9104682171c14e087c7047821e9c11e08797047821e9c1120878f044821f1414a085c504a82169412a085950468217141120859504482170814409204502181090e085fa06d026f10368137e81c40dbec0b604bba05b025fd01e8077e810407b0407a01dfa03d01dc101e80efd80fc077f80ec057f80f4077c4062011e2041018f101880a710148046080c4053c406202fc405e029ed036de80f768037680f7d006ed012ca00df404bb405758037d015d6025ab015f602f015d2809690128016ec077d807fb00ec680366807401b3401a0059a011006f402200d8803400b1c04e0079c02e007,0x77407520730070e06ec06ca06a8068606640642062005fe05dc05ba05980576052d051804f704d604b50494047304520431041003ef03ce03ad038d036d034c032b030a02ea02c902a802880273025e024a02360223020f01fc01e901d501c201af019c0187016701520132011d010a00f700e200c100a0007f0060004100200000) else (0x7e83b419bda0e5066f883b419bfa0f1076f883b41cbda0eb066f783ac157de0eb065f683ac197ee0ef073f4839c14fd20e7063f783a41cfd20e5062fa83a41cbe40ea07303901840a2f3075f9839fac1cfe60e5db069832f7c1b60d3dd06d834ff41820bdfd05e82ef0417a0bbf10588247c41820b1c10588246c4152091b10578247041620afec05e02c01540a4046768237b417b7a08ded052d28236f414bda0b1b1046de82c6c414bda0abab046de82aeac14bd60bb055f582bc157ca0a5042f282a414b520a5042df827c11f7e09f04bef828413f7e0a104fd0827c11fba0a104eed02e813c09c049022b6c177b609fbb04fcf82773411a085,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05fb05d90590057b05660551053c051a04f804d604b404920470044e042c040a03e803c603a4035b03460331031c030702f202dd02c802b3029e02890274025f024a0235021301f101cf01ad018b016901470125010300e100bf00760061004c003700220000)) else (if page < 16 then (0x2800c0040010407003001000378018008003081700b005002080f00700300105041c008003081700b005001050018008002080f8070020fd07c83041700b00500102520f804001e40e806802c00e2900c8034015c0a00490220023f01c80dc053f20f607a03c41b00b803c5f01f808003e81e80e805cbe03f010007d03d01b00aa03cb0038010007d03081780aa050024c001c20de06c03341400608003fc1c20d80678334140060b0038010006102e015c0aa050027f6037019e0cd0620230099d80dc066832819208c0265801c006102e015c0aa0500278082c00e004001f40c205702a8140041ef03f81c7f81ec0e006c035c19c0c604f02580fe056027ec03401920c604401c40d20298801400600200088038010005b0038010007d03081540a004901053819c06e02f014009e049007001f241840a20490244114089b0038010007f030815c0a00490107740fa0559702b80dc030017809801c00dcf061028812409104782281090007883b81d00d00385c01e00ef04001fc0e206c02800c3f41f20f507503981840a2a483c010007103601a00a0030f606f03601ae0cf06482580ad0007f83e81ec0cf05f01fa000ff075837819e0be04f027012408a03f7903c41de0e406102bc145dc0be057829811c02ed0050024411c0880084b815c06e01800bc04c0250075581ac07602f01640ae055023005b081440990490244114089c9061028813209204502266c0b603b011c07c03801b80a400f6007002000c20550280134040019ff07e83ec13c09c049022be817c0bc05d82c81557007802000fe07103581400610007c83d81d00d705c02640f16007002000c205e02a8140041c20da06082e814209c049022bf81c008003f81d80dc06102f01600a003e0107e83841ba0ba04f02481153605b01d807c03801b80bc0520168003841b60d806802800c14006001fc0fa04101f00c0041dc0da05f02c015e0a604f027012402e9402a00d00380148098011b80d0066832818804cf306982cfdc1e60b3fb07b83cfd41e60b3,0x174216de164715e3158c153614d2146e144113eb1394133012bf126812041193113d10e7107610050fe20f4b0ee80e840e130da20d4c0cdb0cb80c540bf10ba70b360ae00a7c0a1909c2093708e10898084f07eb077a072406ce065d05ec0596054d04e90485042103be032702d10260020901a5012800d100880066004400220000) else (if page < 17 then (0x2fe084022009002800c004001632084022009002800c0040016e9169c14409e011007ae8169c144022aa808a0420028009550114086005001b3018dc17403ac7060f05a00d31b1834168034d14661061010b44197c184042ddc6c506d016b6d1acf591a2f3018e72f18df07174f061747c01c007f03881b00c205c02c014009e030cf06482bc1400910440042f413a04001a4b815c06e01b80c005e02a0076082fc16803601a00bbe01e008003c81d00e206c03401600a003801846013005802b80e0040019008801fe41e20c105e0280132040e806c035c19e0cd0648310091d00d706a832418808804381233c1840b005102801240910460228110010f9074033c19a0c906102881320920450122c20c004001040780380180083a01b00d0064831010e0488003fc1820bc0578280081f20e106e03401920c10500183fc1f20e106e03601a00cf0307f83e41bc0d806b831812c056b803c010007d03881a00a0030b0038010006102e014009204100cf883241400910460220021fe0f907883a01a00cf0385c01e008003881b00d00490180046800c0040010407803800c8047581a26fa0da03d01780b805b029012be41b00b7050026411008700c4001e20e806802f40e140060020008203e01e00c00337c07c83d41aa08003e81b00b803cb0038010007d03081540a002000cd801c008003081780ae0500100067f41f40f4076038417807ce805c02a414c0880147f83e41820be05e02c01400998003f41c20d80668324140060c605b829813208e044021fa01840b805782a41440920450220051a00cf05782441180880086483081520a20490228113d00d806783341920880428123fc1f60f304f027012408ac205b82a414e0a20490228109c20c105f02f01700b00204001fa0fa07a03700f9bc0be050027c12c08e,0x14ce146a140613ba13881349130a12d812a612741242121011de11c611ae1196117e1166114e10c4106e103f0fdb0f920efb0e8a0e340dd10d6e0ce40c5a0bf60ba00b490ae60a830a2009bc094b08f5089f082e07ca07b2074e06eb06a1063d05cc055b04ea0494044b03e80384032e02b1025b020501a2014c00e9009300490000) else (0x1c00c004001840bc05c02c010407c0380107d03b81d80eb06502ab4019e0b4048823011003401700433c1920a604b0244110087c605b82bc12c091044021fb817c0b7057824410e02ec605b82a413208e044021ef00f804001e40d006102b80e006fd00d806783241220880438122c00e004001e40c2057028013c0416007002000f206102a814009a020fd07883041700b005001033c1920c205802881400920488228110010bf03f81ee08003f81b80bc05701f7e83d01d00e506202925c0ae03700f806e03001780a401db00d5061028814009f04c824812208f0450062000ff07e83d01aa0ba04f027012408a03e7f83f41f60e60720308145fe0fd07d82dc13809904b824811540060018408203e01e00e0061fe0f907b83a81c80c20514001e20e806482801220880380042000f107403401600a004882200e0010f907903a81d20c9061028a520f804001fc0f2068030815c071f00e004001fc0f207403081700b005002780e006fec0ee074039c18c0a6c40520250118088042ff83c81e20ef07203081458c0b70578264122088043eb83241700b70500264110018c105e02e01600a003f80fc05ffc0b604001fc0ec05e02780e006e02f014805b601820b7050026411008700c4001fe0c105e02dc1600a004cf4c0ae055f407603a01ca0c40527f82c015e0aa053023805dfa0f507503981aa0c20517f83f41e80ec06e02f00f96107c02000f207603a0160071a701780a7b41a00a004882200210007f83f81fa0fc07d83e81f00f707a03c01de0ee07603a81d20e807383981ca0e407183881c00df06e036c1b40d706a034c1a00cc06583281900c70620065b00b7050026412808800c5e01f008003f81e40d006102b80e3f41f60e6072030814409e04e0248115fc0ae04001fc0f206e02f00dc06002f014803ba01ae0d006783241320880246b834019e0c90620264110048e106f82d00ac04e01a5c40d803c01800a804800cb082700b803c010007402800cb882700b803c010007402800cbe821808c02600b0038010007a7821808c02600b0038010007a4821808c02600b003801000797821808c02600b0038010007bc821808c02600b00380100079b821808c02600b003801000794821808c02600b0038010007b0821808c02600b0038010007b8821808c02600b0038010007,0x1a7d19f319aa193a18e4188e183817e21771170e169d162c15d6154c14db14921421138a12ff12a9123911d5117f110e1090103a0fc90f250edc0e930e3d0de70d840d210c8a0c270bc30ba00b570b010aab0a5509f109ce0985078d073706c6064905b2054f04ec04a3044c03e80384032002bc025801f40190012c00c800640000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x3d01b80d806a832413208502a74035419a0c904c8244110048e806a833c1920a204c824812208a0440123e41ae0be05c02dc14c09901b6a834019a0c90610290144099049023c11808a0440122500a803400f40700290045e01f008003c81d00ae05501c00dffc1e20c105e02dc1600a004cf683541920990440217b817c0bb05802bc11c02ef1074035c19e0c904c8220091e20ec074033c1920af0387403601a00c904a822010a048ff07e830415e0a00206a830416e0a004c822010e018b083f010007d03a01b00b803cff07883a01a00cf06081c39815c0a8053821805e029be830010004101e00e0060020ff07883b01a00cf06082c00e10007f83041780b005000fc043fe0df06b82e813c09c049022b54148099046022010a045a603300fa061027813408800cbc03e010007903a01a00ae038fe05a02b808203f01a4b815c04101b80c005e02a014803bfc1b40c105f827012408a8003681820bc05802bc14009c0490228081b40c105f82bc1380920457f03bc18008003f81d80bc04101c00bc0410007f83e41e80d805b82640f1d00d706803241320880438123a01b00cd06483081600a204902441140880240043541a00cd06483181320880247c030010007903a01a00b004101e00e0060020c005702000dc04101f00e006002f013008001d6007002000c205c02c013c041fe0fd07c83b01d40e606102f014409e04e024811407cd005e82801220880087f03e010007f03c81b80d005e02c00f8070037ff07e83c419e0910387c83c81e20ea0748308145ae0cf0530258122088043f0030010006102f01700a004101e00e0060020ed068033c15e0910440043801980c003c81840aa05002681100820380107e83e41e20e806802c00e14c0a003301920c5060021410005c02801340820380106a8324148099046022010b4e06701b80bc04f026811801d6007002000fe06102e01600ae020a605001980c004001700a004d0220104070020fe06002000fe07603701780820380178083fc1e20ec0740340160070e006002000f206102b814009e04101e00e0060020fe06002000fe076037017808203e01c0082c00e004001840bc0580268083f818008003f81e40dc05e02080e006e020f606f035c192099043815a5c0ae01f00c005e026012803a520c0040010407c0380107b03601ae0cf06302580be056a083e010007903b01a00b0038,0x1b361ad31a7019e6198318d2187b180a17a7175e170816a5164f15ec15a3154014dc1486143013cc1369130512a2124c11e81184113b10ca10740fe90f930f090ea50e420d9e0d3b0ca40c0d0ba90af80aaf0a1809cf09790923088c0836079f07490697064105dd056c04d4044a03f4035002c6026201d80182011e00c700640000) else (0x1c20cd060828013a094cf06102c01440a0049024411e08a0440043401840af05102801240910450220021a00b005002441100850086b83241840b805b82881400990490228031980c803601a00b80580280134092011002c001820be05c02800814806401a00c20570280124010007d8050026412c08802080e4053a00af0500244118088043fc832416e0a004c822010e018f906c030413209604882200315fc168034aa814806402280d0058028013c09a0490050022aa02280920290050027541880a904c82441100859b02d80fe05701f00e006e02600cf003001420980480082000ff077037817c07903b80deaa052019008a03401600a004f026812402200a0045801c007d03c81840b005002680839816c0b4057029c10c0349402a00d003d01c00c0052026c40588250110085aa812805402280d003801780a40140088003fc1ec0ee06d82f80fd6007002000f206102f0170092011f9064830817a0b8054828812408a0144001820be05c02c00c2021008c001f20f107603241220708003f41f40ec070033017607c030c001e20ec073834016007097830015008002080f8070030014809801155011402900c80280135501520a704500bc04e00ad00580244118088017803c00faa0c9052023011008500ad801c008003e81840ae055028013ffc1fa0f6077037817c07e8003e41820ab04c8100043dc0de067833418c08e0275c01e007d03881a00c20500187f83f41820bc05c02bc081b00c505c028013208500c6e033c19a0c40558132e00f004001c40dc0680285d82dc1600af053023805dc0c0e406a0330193fc1f20f107403601ae0b803c70033018007903081540a004d0248104070020f807003501900b8050026412808802c0062000c105e02e016009903080840236007001f40c205e02c0140041d00c205c02c01520a605202881320920454b817e0ae03700dc06002f014803bcc17c0b805b829812c0368003841bc0d806800840320119c04c81c00900180087e03b01c00d4068033418809c04601700998009c0380120030010c906282d009a04501a4e01c009003800c0043a01b00cd06483081440a00490244114048008714192085,0x18e11898180e1791173b16b1162715dd156c150914b3145013ed13c8132e12e2128c121b11d2116e10c7105610000f9c0f600ee00e890e180d9b0d370ce00c6f0c180b8d0b410ae80a850a2f09be0968091108bb0857080107ab0762070b06b506760613057c04f20481041d0393032202cc0268021f0195014c010300ba00230000)) else (if page < 21 then (0x4a015006801b80c00520240047c83d81e80e806c03040f1fa0f907a03a01b00c105c01e25208002080f80780380180083ac19e0cd064823010a04ca403200d00580280124088007b00380100079030815c09e020008cb815c07f02780dc06002f013003ba01c20d706803241100870245801c0080030816c0b00500107003000fa06102c01540a004101c00c0041aa0b8050026412c08800c6c030413209604a02200313807903801840b203800846013005801c0080032016002c001fa0f907b035417009903c668324148094046022010b10048018409a03001000440114003f81f408203801b80c00411804c015407002000c8058011fe0ec075833c19a0bb04f027012408aa403200d0055028012408c008ff07d03b01d60db06782abf41e40ed07303081454006002000fa04101c00c0041fa0f507903b41cc0c205150018007d03c81040700300107402e015e0a90530290111fe0ee05d82c015e08e0174a00d003801b80c005e02901200226c0b603f81d808203801b809802ddc0be05e82bc11c02e9702b80dc03e01800bc05200e003d301e00cc03e818409a044008d5408802b813c090047822806002f0100044014008a0030010007f02080dc052020f606f035c1aa0c9062830814409904902280adaa0a404c8244110085022d3019806c030815409a049008f403601aa0cd0648244110048d506482c4128088042fb02f81700b7054826410e036fd07d03d01b80a503e6b834019e0c9062030814409904902280914104c016007002000c8058011f40ee07603ac19e0cd05dfb03781ae0d506302580ad7e07f02000fe076038818409e03ef807802000f207603881b00d005802800e00610007f83041780af04c8103a01b00d706a83401920c2051026412408a0247f83f41820b705002640810007883b81d80c905801c2c00e004001f40f206102f01540a1fe0f106082dc1400990207403601a00c905c02801320880428120031ec0d706a830817c0b805b8288140099049022806c018c105e02dc1600af0500264081d00d706803341920c2051026412408a0247e837419a0ba04f02481150007f830416e0a004c8103f41f20c10580280132040cf06682c0140091044021f5419a0a404c8230110085,0x1993192f18d91876181217bc175816e71676161315af152514cf1479142313bf135b130512a1123d11d9115c10f810a210590ff50f9f0f3b0ee50e8f0e1e0dad0d640cf30c8f0be80b840aed0a970a3309d00987092408db085107ed0797074106d0063905e2054b04f5049e042d03d7034d029c023901af0159010200ac00560000) else (0x8003fc1fa0f407603981c80c205e02880f9e00e003e81c40d006102a814006002000cff83f41e20c905802bc0e1e00e004001c40d006102c015409a0300107f83e41e80e806c02e00f14007e83e41780b8058028010004101e00e0060020b803c00f207103601840920410187f83f41f20f407903981840bc051027813809204501f3841920c205782881400920488228110010b803c00f207103601840a0030014e382d815c0a7051009b541920a904c8230110085a003000fa06102080f8060020a403200d006102a8134092008f006001f40e206803081400820380180082000fd07a037016207cfb07903981c80cb061028ba41a80c80628308108055024e802bc12208c044021c0217007802000e20680308134061b00d706a8334192091044021c091f20f106803041700a00488220080010cd06482c01400910440042e00f003f81c40d806102780c3b816e0af047023405d1003081240820300088038018008c803401600a0049022009002800c0040016200d0058028011808802800c004001100600222009003081340820300088023c01800a804001c40d005002080e00600290100022e20c005402000d004101c00c005202000455409402a011406802080c005202400c802bf41f20e10668324140060e8070836019a0c904402140919a0c906102a4144094049022810b5502500a804501a007003701800a40140088802400e204d0100044011c20c906082441180880084401a00b0050022010a0500128080022008fd06a833c19a0c4048813230098030815c070037010006400b920b0048823811808803881840a329042013409202400a002000b6007001f40c205502801240820208c02600ae0380100064028008b003800fa07103081540a002000cec033c19a0c9062022010e0488003c41d80e806782c00e1f20d705b826412808800c5c02800f006002000e206802801040700300104441e00c004001c40d0061028010407c011d006782c012208c044021c0214806401a00c20550280124022005f907a03a01c20d806082e00f1d00e106c033c1920880438122000f907a03a01b00b703c7e83e41d00d806a8304170078a804201a008803801800a402800c0040016800c003e81840820380180083f41f20c105f02e01600a0b0050027c12208c044021c021b00d5066832418c0910440122bc140099048823010e0108003e41e80d806b82dc132078,0x1b781aed1a631a0d1983192d18881817176616dc166b162215cc15681504147a143013da1377132112bd124d11d0117a111610cd105c0fd20f3a0ed60e320da70d1a0cc40c610bf10b640b0d0ab70a2c09d6096508f50891082007bc074b06e80691063b05a3051804b5044403e1037e032702c4023a01d60180011d00ba00640000))) else (if page < 24 then (if page < 23 then (0xb083c012008003881a00a003001000440114c064829012808c04402140d805c02a814009a00cf8078030010007903a01c40d005802801040700300107f83d81b00d7067832412c056d406401e40c2059fd81fc0fb2e05700f806002f0150098022007a482180ae049013005801c008003f8030015c08003f81c40a00410178098041e009004001c40d004d0100044011e00c004001f40f207103401400820380180083f81e00e606f034019e0c605702380dc04ef006002000fe07103401400820380178083f81e00e907303781a00cf066832418a0ae04701c409c02ff006002000fe07d03881a00820300178083c81d40e906483081520a2afc5550497603701a00cd0448214099550252097045021808c0370130038014008aa812805402280d003801b80c00520110054a015006802480e0060029002d5409402a011406802480e006e030014802bd81bc0d806b833c12c056023ff83f41f20d505c02dc132078fd07c83041600990488102c20f006002000e206802801040700300104001fe0f907a03a81d00e406c03081440788003f41e80ec05f82f013c09c04902280f97007801e40e206102800c005200dff07c83041700af0500103c41b80d5068033411804c022c001fe0f907a03a01ae0d505c7e83c41820be0580264081fe0f106783341820b003870030010007d03081600a004d02080e00600208003fc1fa0f607703981c80c205f02880fd9e0cd0580244118088008003ffc1820bc05c02c0140040d706482dc152099047022010ffe0fd07a03b018209e04e024811407caa03500fa07902c015409a04900a4dc0fe07d02080e006e0300107c03c01d20c805401a3a017a0b805802a414c088be03f00fa07902a813408371040010407c03c01c00c004140060020008203701780800330007e83e41c20d505881f3fc1f20e806c03041700b703c46418008002080f0070019008d0018007d038810407c0380185c415c090037014007c030017804401c008ff07c83841b00cf06682800c17007801fc0f207103601a006002fb803c01000710340134060011d805c026412808802080840230007f83841b00cf06482800c16007002000fe06102c015c0a0020f605f02e016e0af04c821c06d9e0c905b82bc132088043f8030015c08003881b80a004101f00bc04c020a0030010004101e00dc060020f007002000f207103601840b805802800c0052020ff05f02e016e0a904c821c0ee036,0x1bd81b4d1aa819f719941958193518c4185317c9175916c2163815ae14f01466141013eb13951308127b1217118a112710c4106e0fe30f580ecd0e5c0e060da30d3f0ce90c930bfc0b710b0e0ab80a5509d80967090308ba0864080d07a9074506ee068b062705c3053804d504640400039d033902c80265020f0178011400700000) else (0x5c415c090038814009e03e0178044011fe0f907403601ae0c105c01e3c41bc0d0067831815e09102770033010006c03081540a004d024808000be00e004001fc0e206803081600a004f01055407c83c01b00cf066032412208a044021c100071030817009a048018002b801800ae04001fc0dc06102c014009e04101800bc04000efd076034019e0cd05d02781380920460228099e00e004001e40e206e030815409a03001078833c1840a2050024812208a04400429c0ce03701840ae050027812401df40f607a03cc1a40b2f807002000fe07903a01a00c205c02c015c0aa020e006402000fa06803081540a0049022008000fe20cf05782441180880087883341600910470220021c00c004001f40c2055028012408203e0180083301600a205002441100710308144021d00d506783341920990440123341920b00488238110010b882b80dc03e01800bc04c00eff07603ac1b60cf055027813809204553019807d03601840a004d0220033fc1fa0f407883981c80c205e02880f9a00cf057828012208c0447e83e41e80f106c0324170078f807001f40f206803081540a004901b8083fc1be0da06b82e81380920457003000fa07903081540a004101c00c00417007802000fa07103401840600118003fc1f40f6077027c0fd7807c02000f2074034016006ffc0f005702000fe07603881780a003e01800bc04d4806401d40d005d02c01540a00490044b815c07f03880f806002f013003b1b83681840ba03f81f40f6042f907a03841aa0cd06202500a9c80d4066032018a0c2024c001e20ec074038419e0af8003c81e20ec07403901a00c2057828bc01c008003f81c40d006102a814009e020a483c010007103401240400110070022c00e003f81f40c20570280124041e00c004001fc0e206c02801040780300178083c419e0cd0500244110087f807803601a00c905b82a014e08804381e40e20488003f41e20e406e03401840bc05802880f80708003fc1ec0ee05f02e813c09c04902280fdee0b703c81df0015c08003f81c408203801800bc04c0200075301920c504281c40b80550268047c01800ae04001fc0e206802080c005e0200074001fe0fd07b03b817c09e04e024811407ee106d02e8142099049022bc01800ae04001c40dc06802080f806002f010003ae00f003e81c40d005002080c2e00f003e81e40e206802800c3fc1fa0f407602f00c205d02ad0018008002080e00600250107e03c010007d03a01c40d005c02800f0061f00e006a032017009904a02200c20580108047fc1fa0f6077037816e05f02080fffc1be06102fd841800ae040010407c030017809804000e,0x1e231da51d421cdf1c551bcb1ad61a18198118f7187a180917c0171c1685162f15d9154214c51462140c13a8132b12ba123d11e7118410fa1097100d0f9c0f450ee10e3d0dbf0d4e0ce80c850c2f0bd80b5a0ad00a5209e1094a08f4085007b8072d06fe066705f6055f04d4047e03da0376031202af024b01c1012a00ba008b0000)) else (if page < 25 then (0x3c01820bc05c02c014008003f81c40d005002080f00700300178083a01b00cf0648310110048b083e41ea0d504001f40d805c01e4001fe0fa07b02f80fc06102ff802b812007103601a00a004f01f00bc022008e506a8264118088042dd00510278138022b4c09c00e5d0051027804401e9b03f81f20f707302d807c03801b809802d9006802c014009a0490120050010005fe06082e016008704081c40c2040fd06a828013a099048da02c0140091044021c09c04c01a7f83f41e80ec07303901840c105101f25c0ae038813c07c030017809801de00e006603201600a004882301100500087803801980c805802801220880428140021c20dc06c034019e0cd063831014006002662029013a0990440217b01b80d006202d011804c01a6b02d00fe07903b80d3601a80b805a028013809904b0220109a80b404e025412408a0420156980dd06601b00aa0500268017f817e0ba05b02b813dfe0fd06082e016e0b00507e03b01c00d4067833418809c04882300c2055026700320100068030815409a049010001fc019c08003f81c40d0061028013c08c00ea703380fe071030814009e0460077f83e41e80d806b8304170078ff07e830417c0b80580282000ff07d03d81ae0cf03f01be5e0ce03701780a004f023003b8019c08003701840bc05c02c014009e0460077402e01680a9051028012408a04400d0050010ff07c83041780b70580280133fe0f906082dc1400990205c0280132096044015402a005b40430210069f00e004001fc0fa07903401840ae05502868832416809102700d3f01f00f007003041780b80580280100040f106b833c1920c404c82200910006082f01700b003f80fc05f7c07e02000fa07402e00c78019807d030815409a0490208080023c00cc04001f40c205e02c013c09a0440064001c20d506803341400990304001e20e806802c00fa06dff07883b01d00c105781c3c41d00cf06682c015e070ff07883041780af04c8102e008003f81f40e206802800c005fe20cd060828012208e0444b815c05f027811c07c030017809801dc20a004882381100510086682c014009104702200217907002000c205c02c0140041e00e004001f40e206803081600aa0500180082e20ae03700f806002f015003aaa0534114084022009002800c0050022000da06082f01700af050027012408a,0x1abe19e61990191f18bb182417db179c1777173816ad163015c015771507148a1419138f1305127b123211cf1186110910a610420ff90fa30eff0e820df80d870d240cce0c6a0c060b6f0ad80a750a1f09bc098d090308ba083007cd076907120695060b05a7055004fa04a4044e03dd0387030902b3025d01f9016200fe007e0000) else (if page < 26 then (0x7e838413a099042ec02e01400990440214042015aa814806402140d0055028013c0920290057c03c018008003c81d00e206e03401600820380180083f016807903a8157e018007d03c81a00b005502080e0060020a083c01000710340134092030ff07e83d01e20e606102a414a0a203e7f83f41e80e105d027813809204501f2e208402a8134052014006002000b4102800c004001100700300112e05701b808203701800bc04c00ef1074035c1920b404c822009c04801a7f037c1b40d6067027b981ac0ce063830816808601a6c03501700b404f027013209604502201080188803381980b4057024812005001a00a4023410420110052014008802000bfa0ec068033c19a0bd04f027012408c04501338185c01e008003f81f40f607103200c00537007802000fe071036019c060029be03f010007f03e81980c805502100f004401e008803401571042015409202900a0030010005cf06682bc140091044440120050018009c02200c004001e000ff07e83e81f20f407303841b00c205c028813c09204501f00f1fa0fa05f02ec1640afe805a02c01520990440218068029013cb81e20ef05700f806002f013003af00f803f81e40ec0680308124071aa0b4054826411008602600d2000fd07a03b01cc0e406e030814409e04902280f96808701a0013f016804101e80d30016c08003f815c08203c01c00dc06002600b7f03dc1e40e606b02dad012403401480440136c0b40490218068029013db02d0082039014df02d01600aa053023806802ebc03e01ac0b605a02000d004901a00a6e00f004001c40d004d02480c2d010e029012c4012005002780bc02200c0046c03541700a004c8258110085cc06402d00fa06802c015406801100470033010007d03081600a004d0220080023f00e006a032017009904402140fa07903401840b0055026812404201100470032010007f03401840b8058028013c092008003f003541900b805a02a414009904282000fe07d03401840b004901a004400f0007f83681820b0050826412408a0206602d00fa06102e80d307028813c09c01100780390007883b01d00b005701fc0de02fa403200de06802f81600a004f0248022aa044012008a02800bc04001100500238019008003401840b0057028013c09202000458419006802c01400920460047883241600a004882381180889703041780b805802b814007f03700c005e02a0076a02d00fa07903ae702b80fe071037f403601aa0cf066832418c088fd07c83041700b005002640f2019,0x1ccb1c8f1c2c1b9f1aee1ab21a2819c4194718ca185917f51784170716be165b15c4153914d5143e13b113401281121011c71156107d10340fb70f460ed50e720dcd0d9e0d620ccb0c820c390be30ba70b440ac60a620a3309cf096c08ef0865077306cf05dd055f051604bd044c03ce034e02b7025301f0014b010f00d300700000) else (0xce04001fc0e206c03401840a004f02300c001d0007f83f41ec0ee05f027011e08503f7f83f41f20f407402e016e078f006082f416808003c81c40d006102a8140068030c906202d013209104401fc0c205f02400d3241680b0050022010a04c01a0043f419a0c9062024411806102e8157f41a00cd06202300c205d02ae883341820a40500274132088042dc413807d03080f003a014008d801c008003e81840b6058028013ff41c80d4064029014009d04c822010a049d505482641220880428116bf033c19a0b005002200219e0cd05a02c014008801a0043f41d80bb05802bc14808c8003f41f40f907303341880c205d028813c09c049023011407c02678032010007103401840aa04d02480c0011b40d606a034c0a5e40ba05a02cc065420910308087c01d2069014fc83a40e0069a104881040435500140060027782fc15608af907a81f40ebe20ef037d7e04800436413206102cee036019e0cd064831012208c0440130090010e806e033c19a0c906202441180880260120021e00a803881b00d005002780e006e02f0148023c01c008003f81c40d806102e01600ae050017f8038010007103601840b805802b813c06002fd706a83081700a2050026412408a0440063c01c008003f81c40d806102c013c060020f007001f40e206e03081780b005502800c34019e0c205802881400920488220021e00e003f81c40d806102e013c060020f007001f40e206102a8124052020b803c00fa0790388140092041a003000f206102080f8060019a603300d806102d813c09a00cb0038010006102a8134092020b003800fa071030817809a020f107603a019e0af04881c33815c097047821809e02fec06783341940c90428132500a803400a404c011002fe83c41d00d006081c35c1920a604c823810fcc0d6067031c10c046e6067032018e0860237303581900c7043011b9816c0a8053821804d9c0ae04f023c10c00ed605b027812e08600b4041fc0f80780380181aa0c9055826410bc20c906082d012408804280d0021c20d8068033c19a0c706202800fa05d02a8132bf03841920c104902301100108003c41d80eb074038419e0b0,0x18a4180d178f172c168815fe158e151e14bb144b13e7137612ec1296123d11da118410ab10210fe50fa90f7a0f4b0f1c0eed0ebb0e8c0e5d0e3b0e160de70d500cb90c220b8b0af40a6a09e0095608d9085c07ec0788072406c0065c05f805a2054c04f6049f0456040d03c4037b033202e902a00257020d01d1016100ca00640000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x7f83e41ee0e905c02d8140099047822006e018f007003541520a004c82441100850280043c01d00e006a83241520990428140091d00d706683241840a204c824812208a0247c02d00c205902480d3c018007d03881a00c205002080f8041fc0f005a02000ec06c030813c07c0340187f83f41f20e606e03081780a203e5e01f00b404001a00c205701c00dc069e00e0064830016e0b4057026410e08003c81a00b004f02080d004000ea403a418e06802c014009e049002e382d010e0790308164069ee0f007002dc1680ae04001e40d004f02080fc068020b40520264118088042813409204501a7a82d00f207501a5201900b4052026411808804281a00a004902300d00110007f83f41f20e907303901c20d806102e015e0a204e024811407e03e01e2c00e006803341880b404602000c205702a8140068020d0066831016808c03e01840ba05501a5c01de0e904001fc0e20680285e01f007d03c81a00c205501c4001fe0fa07b03b81c00da06b03380fc05e9402bc14e08701c00c00520240047c83a01c20c90630244110048f005702a00e206e03601a00a003001780a404c00e00468024411c08803080840336106701b80bc04f026811801de20e8067832415e09104401c0021c20db068033c19a0c40267783b019e0cd064823c10a04c8003c41d80e806682440e19007102c014009a0490148050010005f106682bc140091044021fc419c0cd064831c18409104601240234e07883bc19c05e028013c08c00efd06a834019a0c40460132bf03c41d00e606483081700ae054829c12408a04400a004c010aa8118062029013008c04402140b005702a808003200a0044001f20f107403601a00c205c02c01440780387f83e41ce0c9057821ffc1da0af053023805dd00d806803241840b8051028013209204501200314e06701fc0e2061028013c04e007e006602000d806102e01600a004d024808000ba00b004882301100610108066c014009104602200e2061028c400a0030015808002200e0044001fa0f107483701a00c205e02c014407c0387483240d2029e806b833c19209904882200916008003fc1fa0f907303901c00cd06102dc14409e04902280fc07c03781840b00550280083fc1fa0f907a03981c80dc06102880f9680a9050026410c0710148052d01520a004c82180e20500148053e01e20e006a03041700b4058028013208003601a00c205802b8140080034fd06082d01600a004c81e40ee05701a7c83a81cc0e406e035c1aa0c406102880a9f80f807803801820b805a02c014007103401840aa05001a00c00237007e03c016807103401840a00340186482a41440a004882200e2061028f0021810006102e015c0aa05002780dc04c00e004001e5011006802c014008804281a00a003801800a404c0200088023c01aa0c805a02a413208c043021410007103401600a004901a0047f41f20f60740360170078,0x2113207c1ff21f751eeb1ea21e251d9b1d2b1cad1bc81b571b011a5019d3199718e517f2174016c3165f15fb157014ff149c13eb1395133112c1126b120811b1113410de10610ff00f9a0ecc0e0b0d730d2a0ce10c3d0bcc0b350ad20a6f0a0b0973094408e107ba073d06da066a057804fb04710399031b02ab01fa012e00560000) else (0x6a832418a0b404300d3041700b705a02c01020790308100069f20e806483081680a204c824811404e0260120069e20ed05a0130069f20c906082d015e08801a00a2e00f003f81e40e206802800be200f005402400e2068028013c07003701780a40220089402d015007902480e006802fb403c8104072034fd07c83041680b003881bc08003601a4a01820bf05a02a00d003801a00a4022008aa812806002d015008a03c81a006802f01480280116007001f40f206102681240414c07883241680a004881f40c204901a0042d014209103c80e4068029f907402d011007101a00c40516804901a0027c01c00d706082dc16808704001f40f006802c01400680300107b035c1aa0c604b01fc0c205ff0070030417e0b705a023c10e08003401600a004901a00c00414806b831c16808703401600a0034a4035c16e0b4053023811008703401840a003400ce802a412208e046021c021d60dc068033c19a08c0266a02d013809504380d3341920c505a01500697c07e02000fa07a03081340794807883541820b705a026412208c03401840b004f02481040694807882d014009104602200d0058028013c0920340080023fc1e20c105a02a4132079034012407003601a0023fc1e20c105b82d015009903c81a00aa04901c00d0011fe0f8078830416e0b404c81e40d005502480e0068008bc03e01a80b403e81e40d006101c00d2520f803e81e40d006102a80e3fc1c20df06082f412408aff07702dc16808e01a00a404e0079403fc1e20b4054023810c06801c00d00520088003fc1c20cd05e02d013c09c03e00d264068028b404f016807403400f00738018008003f81840b005002781040700370104001e20ee0760324152091f105a02c01540a604882380c205f01a00ba000fd07c03b01c00c805e02000f2068030814009a04902200e0040008003fe035016807903a80d3fc1f60e6072030814409e04e024811569c16809e03f81840be03a01a5540bc8320114068030816009e04902080bc02200af106682d016008804381840a204901a57e078833c19a0b0044021c02155022008a030814009e04902080bc02200a002e002000c2050026810407c038018004401c008f106782d012207e03e01c0069fe0fd07883601ae0d5063027813809604902280f8056f1068031816808e030817c0ae04e01a7c030010007903a01600ae04101e00dc05f680b0048822010e0710308144069c00ce06002d015c08003f81b80c20580280104068030017808001df20b805b02d01600ae0440218068028f905b82d01320940440158068018c905c02dc1680a004c82200ac03400c7e83841920b40428130069fe0fd070837417e0af049022bfc1fa0fb07403981ba0c90610290144085,0x1f1f1ed61e591db51d791d161cb21c001b9c1b601ae31a5819b1194d18c2186c180917da170f16ac15e1157014cb1475141f13d6138d1329125d119e10fa10490f980f1a0eb60e600df00d580cda0cb80c620bcb0b740aea09f709ae093108cb082407a7074106a7061005ad04fc047f03f5038502ad023001c0014300ed008a0000)) else (if page < 30 then (0x15f81e20e806c03241840a205002481140880240042c00e003f81f40c205c028013c041e20c905a02440fa06102e80d3fc1f20f1074036016e09903c7f033c1920b404c821c08203f01a7c83c41d00d006483081820a204c81e00e1d00d806783341920c60440217b019e0ca06482d010a04c01a5801c00d006202d011808002b81540a004901a0082e20b4058028012208804381380920340148050011b60cf06582d009803494830008203e01e00e0060020ab03580fe07603081600ae04600b4a41e008003881a00c204d0187f83e41cc0dc05a010407a034f506e835c1920b4050021c068018fc06b02000fe07d03781b00b005702a811807e03c00b4a41f80f004001fc0fa071034015407e03c01850018007f03e81c4082037014fc832416807901a5c02200f004802000e206802800800220088003841b60d8068033c19a060e106783341820bd04f027012408a0265041680a804801a00700340100046000fd07a03981c80e106683081820a205082481155501e00a804802000fa071034014007002900880280110007a03981c80cd05a02780f80348003841b00d006082e01600a004902280c0040d005a024411808802700d005c010df06382b811e0860074c02180b004601c009804001900b0038010007aa80cc04c01840b0055028013407003700c8044014008002d5408c02600b005501c00dc04001900880280116008003f41f20ec07002f0168080030816009a03400c8046200f106683241840a20500248114050018008002200c0046e82d00c205d01a6a02d013809804a81540335502e20a804801a00a003801480440140088883c015007903881840a003801800a4011e00c005a02a010006803080e0068011cd064831416808601a7c83241820b405802a411e08801a00a2aa05381fc0ce05a01c40c205002780d004e00a0027803241680a8050026012207903601840b003801a0080021e00c005a02a010006803080e0068020008f803a01980c906002d013209103c81840b005502400e00680290106482d01600a805002440e206d03401840700340106483081680b00510280124091045022009c0340085c41680a804c01a00b003801a00c00417007803241680b005002440f206c03080d00535502e20a804c01a00b003801800a40400190050023c01c008003e81e40e206102c01340520208003d01e00e607203801800b404f027010007903401840b004d01c00d0052020f007403601a00cd06483001780b404882000f2068030816009003801a00c005e020f9074035419a0c904882200916007002000f2071030815409a020a003f81800b4057020008203801a0083c01d00e006c03401920c005a02c0100079030812007003401780800215501680a804500d003200a004d5402b815403201700a802ad0068011004fc83a01920c706082d0068028e8068030416808103c8184069e20e806c035419e0c905a0220090034,0x2145209e202d1fca1f671ef71e6d1e0a1da71d021c5d1c141bb01b3f1adb1a781a08195718bf185b181f1794173016b31642159d14e9147813e013701327129011cf113510760fb70f7b0f250e980e0d0d900d470cca0c230b650adb0a03095f08bb083d07a506fe067405740468040503940316023101cb0172014300e0007d0000) else (0x35416809904a82180695501680a404c8230114088026812408a03400555405a029013208c045022009a04902280d0014004a4032016806802c01400880340047f83d81820b7054829812c036a004a018008003401040700300148098040008b405402400d005001c00d0060020002d801e20e005a026410007d03c81840bc05001a0082aa05c415009003401400600290100044014008a483fc1c00b403e01e40e206102c015409204101a0082e00fd07681e40e20500248106800fd05e82000820380180082f00fd07a835410007903401600710006d03041780b805a028013809204500d005dc20dd05a01c40da0348002d014009903f810007e034017c001e20ef068033c1680a8050026412207f03c81a009204001c00d0023e20e905a01a4068029e106082d012204101a6803081680a2050024812208a04400d005c0109402d01500680248104070034002d540b8832015006802c014009203801800a40140089402d81680a8034010406803000455409402d81680a804501a007003401800a4014008aa814905402280d0050024810405201900880280117105a02a00d005002080d0032011b882d015006802800e00680300100047601aa0b7050026411008500c5a02b815006e03400f807003401800a401c008003f403081700b7054828812409104500a35816803400c805c00f7107f83d81c00c805b82d010006802c014009e04901a0083c01c00b404001fc0e2068027812406802000cdc415c06e03400f807003001780a404c008b804001e00c105a02000e2068030016409804801a5c01e008003e81c40d004f0184001b00d506783241820b403881bc0c004c01a4a01680a803400e00680300120022900c805a01a00b005002300d00115502200f004802000e206802800e00600290100044014008b803c01680a905001c40d006102080e0068029008dc01e00c905a02a014009104001c40d006101c00d0060020008dc01e00c906082d01500a004882000e206803081400700340180082aa05c415006802800e00600290100044014008b003801ac0d405a02000c205002781340696c0b4048823c06e034014809ff81f20f0064830016808003f81c40c204101c00dc06803001780a7c018008003e81c40dc06802080f80700308003e416e0b405782800800348003e41820b705782800819209904001c40c204902080a4032008b803a01b00c905a028011008703f81c40d806102400d00600108803c41a20c905a00d00600208803e41d00c906082d013207002080d0041e00c904c82000e206102481040520190047c83a01920b401a0062d014209903080d0043f20d7064830816e0a2050026412408a00c7c83a01920b401a00800311005a02400a004f01a00c00411005a0140068030010004401c00cbe03fc1f20e806c02dc16809904001e00d805c02080d28010007c83b81b60c005a02000fc03c01a00c0041d00d806b83401920c205a02881320920450150090034,0x21b6216d20d3202c1fbb1f581ec01e431d9e1d041c521bee1b8a1b191a811a3819c718e11898184f17b8174716a0162f158814e1147013f2138f12eb126e1225116610cf10440f9f0f3b0ea30e320dc10d000c5b0b8f0ab60a1c0991092e085607cc07680711069405c8056404d9044f040603bd033302dd02790208015600b10000))) else (if page < 33 then (if page < 32 then (0x2220f907883801b00d505c02dc16808003f81e00d805002681240820340107c83d41c00c005a02000fa06c028013409204101f00d0060020f507603541a00b404a8230098034b003801a80b404001f40c205002480d0041c00d604001d80c205e02c015c0a0046010005b801980c003881840aa04d0220104070019a083201680a803401600a004101c00d0053800b605a02a00fe068030810406803001480800112805b82bc1500a703400e0052008bf05a010407e034a4035019c0c805a02140d005002480d005200af905f02e016e0b405302640ac03601a7c835c17c0b805b826406c029013801e500e805a02c013208804301a007003401800900112e08003041780b405802b814009903701000680300077f03c419e0b4044010407e0340085001e20ee06f030016809e04e02000fc06101c00d006002f0105241c00c005a027810005802800e00680300105a02780b404101e80d003d4806a83201700b705a028013208503401840a003400c0022aa00bc02200f0050013541a00cf064830817a0b00510280132092048822aaa04a01680ae05402280d003801a00a4014008fc07603801a80d0066826412a08c0428170099f80ec07003501a00cd04e025411808502e0133541920c105c02dc1680a004c82200680188003f41e80ec06e03040f92907e03e01e20e006802d014009104402000d8068028013809203801a0082aa05c415008a03400e005e0290050022bf03c41840b405102801320920450130068010e8070836019e0cd05a0220090034c005b02d015007f03e81c40d00340148022e00e106c02d014008003f81c40d006002780d0060011a4032016806803081540a004f01a00a4011f20f106482d0068018afc0f106683081440a004c82481140109483c41b00d506402d014009904b0244108068030814009e04901a00c0048020002d201900b403401600aa05002781240680290045c41900b405401e40d006102801240820340148023e41e20b405782a4132034aa80e0064022810006803081780aa050027813409200a0047c83541840b705102801320920450220031f20e805a02c0132088030814409e0340087c83c41d00b401a00a4013820bf05a00fc06802f9704001e20e806082e01680a904c81c0068021008fe83e41e20e806a82e0132078b003c41d00e006803041700b405801e00e0061028013409204101a0083e41e20b404c81840a2034008de01f00b404001fc0d005801c00dc069d00d7068032416809904881840ba04801a7403601920c205a02c0144092048822811004c02400d00214105a02a00d005001c00d00600290100047f01f00e005a02000fe07903401840ae05502800d2c20f807882d01600a804c82000f206802c015408003801a0047c41d20d406482d00f20710308130068020ec074034019a0c905a02c012208f04401c40c205102701300900349402d015006801c00d0060029012001ffc1fa0f407883b01780a104f024811407cb003801ba0b404001840b005001a0083801920c505a02a410a08003c81c4068020008e483141680340088037b01b80cf066831010a04ca4032016e0b404c825c0d00610280124068008,0x240a2317224c21dc215120ba20301fa51f011e901e541dbc1d3f1cc21c1d1b6b1afb1a2f1997194118821836179216f8166115ca154014e913f6137612dc126c11e2113010a5105c0fdc0ecf0e370d920d3c0c7b0bf10b670b110ac80a2309c008da087707f9076f06b10626058204b6042c035402d6024c01ce013700ee00980000) else (0xcd05a02bc1400910440138069fe0f106483001680af04c8244082034f807882d015e0a004c82440c204101a00a4011d80d006202d011806102e8130069d00d006482d013209103081740ac04801a7883801920c005a02440fe07d030814009e03801a00c0041f00f106782d015e09904881840820340148022500b4054021c0d003801a00c0052008f807882d015e09904881840a204101a00a4011f00f1070033c1800b405802bc13c09c04c8238118088042818409804802080d00520089483e01dc0e006002d00d006102e015c0820340187c03c41680af04c82440c204902080d0052008a403c41a20b404881a00b005002480d001129070030016809e03c81840b005002080d00614907a03c41c00b403c81dc0c205802801340820340185a0184082034010ec02d01500a0046022010c04d024811808a03801b80d006002600c003a900c805a02c014009104401a00c205702800d3e01c00d406402e014009904402140b001800afc835c16e0a004c82200315502500d706a830816e0a2050026412408a04401a009203801800a403000af9078032016e0b4057828010006102b80d0060018008780300100071034014008203801b80bc052008f9070032016e0b405002201000610278134068018e061780b803e01e00d006783241880b404c8220100068030815407003401800be800c0040010407603801800bef016007c03641920b40500264100068030814009e03801a0043b01b00d006783241880b4047822010a0710308144069f20e006403041680a004202000c20340180060021700b4050026412c08802a00d0031e00c803c81c40d00580268124082008002f883241680a002400d0030010d806082d01520a004c822010a07102800a4043c00d906482d01600a004c821410006101a0043f41a20cd06403041700b4052028013809104282000f806802a814009e04901a00a7e41aa0c104c824411008500c6a83381820b805b82d015c0a001a00bc030010b003e41d80e006082d010005802801340920340107883a01c00c105c02d014a09103e81a40c2058028013c09a04901a0080009f20f106082f01700910308084033e20d506883041700b404881e40c204901a0067c41aa0d106082e016809103e01e40c205802480d00415501c00cc06402280c2055028013c09a049012008003200c005002000bf20f306b835418c09602b5a025410a03400c8057c41a20b404881300694807883b01aa0d005a02440fa06803081740b005002480d2c00f907883b41700b404882000fa06102c01400800340105c02000f105c02d012208003f81f40e206c034014008003601a00c2a013006802c00e0052026010006402c008b404882340980348003041760b805b82c0081f20f4078835c1aa0b805b81e2920a803400c00520260120023fc1f20f107403541820b703c7603701aa0d006682d011808502600d3e41720b401c80d3fc1e20e806c02e016807801a006402f4006002d00fa06101c00d0060020a004b81800b405701b807003701a00c004000ef105a02640e2034a6033016806c03081540a004401a0016aa052019006803081600ae0550280124014008b8835416809904a8134092034,0x245823f5237822e1227121e72129209220141f7d1e641dbf1d281c9d1c051b531b171a32199a190318ad17b81707167015cc14ca1466139a12e9124511d5114b10e810510fba0eae0e4b0db40d0f0c1d0bad0b160a65097d092708de089507d60717063e05b40578052104be045a03f7037a033e02c1025001b8017c00fe00640000)) else (if page < 34 then (0x1c00c804001840b8058028013c0920460220080011f80f907883a01c00d806002d00f005002781340700340180082900d606402d01600a004882200d006102800d2d014009904882040e20349483c018008003881b80d004101c00c00419e0c905a02a013208e04380d005e027c005a02a01320710308124070034fc076033c1920b405202701320910428130069aa0d0064826412208e0440214021e20c905a028412204101c80d0053e20c905a01e0068018f1076034019e0b405802040e006102080d2820f1070034019e0c805a026411c08c044021c0d005002701300820340187c03c41a00cf06402d0140099048823810e04101a00c2bf03c41840c1051026412409104502200c2051024fc83c41d80d006782bc122070fd07c83c41dc0d005801c2c01480a004a019e0c805a0284132091047021c0e20349402d014e0a204381a00820300148022500a8053828810e06801800a4048008b803c016809904881b80d005001a6802d0122088043013c06800fb404f016808203f01a00bc03c01cb005381ae0ce06482d013209104001b80b605001a0083541a00c905a02440c205d01a0077f41aa0d0066832411804c9402e41680a804c81a00680300120023b01b60d005a023009204501a0017fc1f20f107603401600af0387082d013209101a7f03001680ae05402000d003c01c00d0060029004554027804401e00a0024001c20d805a028012207103681800697007083601680a003f81c40d00600278104068030008dc01fe0f0077833c10007103601a00612e07f02d015c07102080d00600260074a01b00b4054028013208804381a00820340180022e00f003881b00d004f01800bc023c20c905a026412207101a0043fc1f20e106c033c1920a003078030015c08003881b80d004101f00e006002f0077403841b00b404401c40a204801a0047841680b0050024411007102880d00219c0cc05a01c40a2034aa812805402280f206801b80c005200a0047803841680a804881c40d0061028010406802900ce002d0150099038818409203801a0023e41c20bc05c02d014009102000d3c01b00b4054028013208804302000d0050023010406802f00b00380115f81e20c2051028013209204502200c2051024dc01e007f03881a00c204ff006002d010007f03401840a003801a00beaa04a015008a03c81a005e02900c802a5c12805a02b815006e03400e0068030014803800fd00e106c03341920c205802881400920488228110048f106102d01440a0049024411408802700d00217007802d00f206102680d00534906002d015007903081240680298003fc1f40f6077038416809c04902280fc0340174a01f20d805a02a0140099044021c0d003401800a40480180045242000f905a02a014006803081240700340148046e00b404c81e40e206c0280124082034a404a01900b4054026412206802800e00680300045a02bc1400910440138098034,0x215520b11fe61f4e1ef81e6d1df01d801ce91c791c091bc01b361a43199218eb18881832178017021684161315b01540148e141e13c8134a12da1277123b1197114b10cd101b0f9d0f1f0e7a0e090da60d430c9f0c220ba50b5c0acf0a2b09ae093e085907bf076806de065e05b905080471040d039c02f7022b0186010800630000) else (if page < 35 then (0xf8074033c1800b605a026412206802c012406960070033016807d03c81840920340105b02d0132091024011c069d20cf05b02d013209104281200680260046302d8168099048821c09c04801a7c03c41b00cf06482d015e0990488238082034f807403241820b605a026412205802b815409e034f8074831816c0b404c824410e04f02400d3e01b00c605b02d0132091043813c090034a603301920c505a01f40c204f02680d0019fe0fd07883bc1cc0e406c035c18c0c2060828812c07c02b554064831c11404f023802ad816809904881c4069b00cf0648244110071034811c053680a604c8238110087027812408e034a7033816806e030815c0a004601a003a5c12805a02b80dc06801b80d00600290070023a01aa0c905a02641220880260120069900c105a028013208804001c40dc0610280118068008c105a026412207102880d25c0b4057010406e03401800a805200e940354192099046022010a03801800a404c008a483c010007103401400700290130022d013209104081c4069920b405202641180880428150069fe0b605a02bc13209101c80d2d012208f04381c40de034b803241680b0050026412208e03881a00a004101c00d3f41820b405782800fc04001a7802000e206803081340600200088038011800a80400104070030014809804000d00468030413209104702301116809904880d001ff20f006403001680a804c823011008503081180680260045c41b00d006402d0132091047021c0e204e01a5201b00c805c02d014009904a02200d006102800e40694009104702200e2061028fc83b01820b4030817409a034cd06483041400910470223241680b00500244110034007801ebf033c1680a904702200980340087c03c41680af04c824409204101a7883441800b404f026412207901a00c0041e20ee0740334122070f807803001700b4054827813209604881b80d005802480e00680300107e83c01820bc05c02dc1680b0057028013208003c81840ae05002000d0060026f807883801900b4028013409204101a00a400bac0b403f81840be034f1066828012208e0447003200c205702a814009e04d0248080011e20c806082d014009904882380fa06802c01540696809104780d001fe20c805a028013209104001fc0fa06802c00d00212805a02a00d003801a00c005200f0045202500c805a02a013209103401400700340184a01aa0c905a02a013209104301a00700340184a018c0b705a02a0144099047022010e06801c00c00532806302dc1680a204c823811008703401040600290045002500f907b03601920c005c02dc1680a8040018406e03401800a6c00f9070030416809904001e00e2058028013c09a0340105e01fa0f807882d01600a004c818409204001a00bb041680a004c82200c205902480d3f41e20e006402e016e0b404001e00d0058028013c09a0340106403001680a803c81840b00500278134068029,0x216020c9204b1ff51f6b1efb1e641dc01d361cac1c211b631b0a1ac11a5119d4195618be18411790173a16bc162415a6155d14ed148a14341382131f1295120b11b5117910bb10230f710f1b0eb80e620df20d7f0d0f0c850c3c0b570a5809c10978092f08a5080107c5072106a3060b057304c1040f0336027701d2016200970000) else (0x5e02c00ff07c03b81c00cf05b02d015209904402000fa07903a81a00c2058027012407003701a00a404128074833c16c0b404c82440fe07902c011c0697c0b005201f80f807003201840b805a02c01440a004c824812208a04402000fe07d03c81a00c2058028012408e03701a00a4044018008802a520e905b02d013209103c816009c04701a5001800b403f818406e034014ca41f00b605a0264122079034016009c04701a67832416c0b404c824408e034bc03e016807f03401840b003801b80d3a019e0c905b02d01320910340160092034,0x69b054d04b502f202670203016b0108008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2249 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7457+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7457 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7457 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7457 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7457 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7457 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7457 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7457 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7457 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7457 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7457 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7457 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7457 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7457 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7457 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7457 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7457 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7457 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7457 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7457 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7457 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7457 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7457 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7457 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7457 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7457 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7457 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7457 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7457 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7457 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7457 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7457 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7457 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7457 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7457 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7457 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 9, refAt (2240+i.val) < 7457 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2249) : refAt (i) < 7457 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7457, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2249) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7457, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2249
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1167033281d2c227e0645032b8190c0c9607ab04f384274220a00ff03358120c021e00e1032d83194174e0a7100ff806bc187504838719819440c9e0063035b8194c22ce0665089f8045c023209050538802ac0cba066701b4c15d4232100ff83228195c0c86064b03d5843140cc6030908308194c220a09e708b381994213a0e3306558193c0d6e006b03a581944227e0567007f81cec0e72085703a680da4022e01190482829fc22be00ab06a48199c096a04e881b4c32fc0e96064503218042420ce010f064584324020302a10385403fe218a066308308194c22ce066502b3819140cae0643032581eac0612110504f3842741c660cab065f8193c0d6e006b03a581944227e0b3501b482414012a011707f18419c021e0d490070803f61cf204e48035c459c0cca074b0328844fc218a066303228195c0c86064b03d5838cc13ce0b5f0320845ec1cbe00ff007e803b410ea0d4f00808199c0156018b00f68120c060e006b00e880254022e024302448419c2306106103358159c1f6e064f035b8018c0d8e095707f1802341a92012d0351813940ef2077b03348196c051e0c1f80708307a0d8f0e33032781adc060e066503a5844fc218a066303228195c0c86064b03d581cec0e720751049881394228206690029801341a9202a1014780224010a0d6b0363838c21f6f083f0635c1ce413d9006b8719819040c86064504f382d7c01da087506558397c0cae064b03d5824140c9e02a308b1801ac063a078a8607c159c099a0a4581be82904107d0905835b829121073028f0142819a40cd608e904b280d8c0c630e71032741226091204830183845ec1c6601010333807b4218a066300c5819440156064103218191413ce0b5f007f803b410ea00ef0075803f41cbe1167033281d2c227e01d1004a8045c0486106708c1819ac0ace02cf0147819a40ef20b3f08838259409ca050f835b83524132502cf833381984059e0663071980704047601b302878242414460fbd032f4122622f60e3300808199c03da10c503318062c0ca200ab03208190c0c8a09e705af803fc01da08750655803f41cbe11670332844fc0d76112d014b8193c00c600b5003d80744012a0c0f00e04120e22f60e3300808199c03da06510055819040c86064504f382d7c01fe00ed043a832ac1cbe11670332843140cc60653035d84184225a029703278018c016a0905003d4040622f600ff0075819840c82064303228279c16be00ed043a80b3c01de00fd08b3819940e960651089f843140cc60e3303188194c20c20cb30635819a40ef2056b02418248409d20489033580a3423120e2f006c8036c0202117e8244c15ac218a06630329841841c6606bb0330811640cae064b027e820e4098e04c3024481efc225605328241c45ec1cbe063108b38199418d6066903bc815ac2012065b04e2843140cc606530830838cc0d7600ff00758198408b2064103218191413ce0b5f0076821d4059e0cab036f8353c01de00fd032b8192c1eba04b5024f812a41fe2118b03358045c11b6083905728270c09060489032f81c2c05fa0fb68804c38cc0ca60cb308628198c20c206bb08b3819940e960651089f810cc1b8604e507ae812d41a920ff108c5819ac012a00d908638402218d70e3303188194c196610c50331841840d76117b007f803f422ce066503a581944227e029505458036401b6117f07ae8040416760e2f032d819ac189b077b0601c10cc1225063188bd803fc01d60661022c819040c86064504f382d7c01da08750167838cc195606df06a7803bc01fa1167033281d2c218a0663032b8192c0f56030701b3815d413d202ef0011818c4140a084d04f9819a40e76085703a68393c205209390608810cc1b7e0dc30150813940952099984628313212730e5f03228279c16be064303208196c11c300e103458300c12a1063182ba80d9c0c8a065703218192c0f5610c5033180c1c220a0e5f07198279c16be06410830818c40c6605f907dc8196c01c20c6b03458300c1eba102b04a8814a40f4f065f0135c13c40cd100ff88bd8459c0cca074b08628198c0c8a065703218192c0f56065d0216824e404d60921033481e9c01fe030701b3815d417da0aa10412836cc2322077b04cc8117c0cb60c21032f403fe218a0663049c8459c0cca065d021681d2c04d609210334820c40cd6028308bd81944227e0e330329846240d7610610659802dc01b200db08bf803fc02020b3b032d844a4182e0d4904708193a22ff0e33035d8397c0c8a09e705af8190c0c820b5507d88193c00c6094b0873c1a7c00f507a788b3819940cba042d049c809ac1062066b03a5824840cd2118508bd81944218a066303228195c0c86064b03d5838cc13ce0b5f0320802ac03da022d08bf8194c231206bb0830802dc03aa00dd073381e9c0cb60875037f8387c054a10e688bfc459c0cca0645032b8190c0c9607ab0183815d417da060f08c8409ae1272065d08c28459c0cca042d08bd8397c0e96065108628198c0c8a065703218192c0f560e3304f382d7c0c9206410333802ac031601ed08c3845fc060e0d1b04af83a0c17da109d0334819ac0d7a118308538092c0492026b01b1817dc23190939832e845ec218a0663070b8199c03160938870bc459c0cca0e3307ae8397c0ca210c50331812d409821191035d841841966118b003f8025401b2119308c482a2c1c2d1193871981aec22ce066502168397c0ca2113f08628198c0c8a065703218192c0f56030705f682b340d1e06a308a080aac22ad119188b381994085a074b03228195c0c86064b03d58194c060e03670426827cc0e76073903a68438412b2114108c7c0aa41899118b835d83d4a127311670332838cc1eba065d0216845ec0e9606510862819140cae0643032581eac13ce0b5f0320802ac2316118f0335824b40cd2093901838159c12b20bed039d81af416b20363030180e6a1273066301478197409960e330328802ac1eba0e5f032981aec20c20f5303688292c096a093900ea8091c2321) (ReplayFast.packedGroup 2 0x66308308194c0cb20489021d838cc0c9e06b703a5844fc0c8a065703218192c0f56073b039e83f8c19160d49015281bdc0f861171032e41226109a073b04e240da61c66065103278018c0d6e065308b381994227e10c50331829c423060369032e4120e015200ab0875403fe1c660cab065f819440c9e0063035b843140cc61061032980c2400d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11670332819640906043b03278018c0d6e10c50331841840ca6030903a5844fc06d2066b02b3812240cce095704ac813940cba0d49036383f8a12af1167033280c24218a) (ReplayFast.packedGroup 0 0x255e22de11768363c38cc0ca2))))
def a0 : List (Nat × Nat) := [(53,0x16c0b404c824408e034), (126,0x10007883b81a00b405801c0098034), (127,0x2d81680ae04c824410e06802480d0042008), (128,0x6d02e8138092048823c114087), (309,0x1f20f506a82d00f8034), (359,0xbc05802900ff07c038018c0b404c821c10006802c01580a004f01c00d0040008), (436,0x17809702d81680ae04c82440fe06802c0100070034), (577,0x3c41920b401c80dc068029), (580,0x2000f907883241820a004c82440e0040), (647,0x12e07883bc17e0ae01b80bc05200e), (792,0x9402d015c0a803c8124070034), (867,0x5e02c012e05b02d015c099048821c0d00580280120068021), (979,0x1f20f505a01f00a8034), (1052,0x2500f106082d01600a004c82040f20610248100070034), (1136,0xaa80cc04502100fa061027813409202400a0028010005), (1154,0x9401a007003701780a4048008), (1180,0x33016808403e818409e04901a0090028005), (1195,0x1f00d806302d8168099048821c090034), (1228,0x3c81e20ef072030817e0ba05b02b814409e), (1314,0x10007f83b81820af050023808002e), (1537,0x7f83c41d80e806682c0122070), (1543,0x7f83c41820af050023808002e), (1551,0x70033010007d03081780b004f0268124018005), (1574,0x3fc1e20e806682c0122070), (1589,0x34017a0af0500244110087), (1803,0xf9074833c16c0b404c8244092034), (2011,0x2000ff068030415e0a0048822010e040), (2052,0x4001f20ec066830016c0b404c8244068008), (2163,0x9401a007003001580a404c008), (2239,0x12e09403e41e20b404c81a009204101c00dc06800e), (2245,0x12805b02d015006802080d0052008), (2247,0x7f033c17e0ba05b02b812208f), (2248,0x10007c833c16c0b404c8244080034), (2249,0x4b82200cf06082d81680990488124082034)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65703218192c0f5609e705af819041a8a018700c7806040cbe0661050d83d74096e10a7019981b84078209568199c19441c66064504f382d7c0c860641036f80b1c196a037e800ac01ac22ce066503a581944227e10c50331819140cae0643032581eac1c6609e705af819040612106103298026c002a0369021d8120c13f606bd002b83eec0cce060b019b819ac06660d4504ac8061c185e0cb5032f81bec058e115501bfc2d6c14cd033782b381334182a073b050b40cce22ce066508628198c06d20333033483bec06121061000a819140cae0643032581eac087609fb002b83eec0cce074d03058006c00260e33035e8194409060653011680cdc1eba033900e4807640496023d0643825f408ba097b032d80f8422da065c819cc06a4035e0ce7033040cde1f760e3302418026c0cc6064504f382d7c0cae06430325819041f3a024b012180724157201a901b1812dc0cc2045706d640cce218a0663018484184002a1167033280da40c8a065703218192c0f56043b04fd8015c1f76066703a6838cc0ca20483032981d2c0ef20571059f825941a360a1701bf835340cd60f5d06a480ccc066e03390715824ba0e9b0653014780a140e2f114703344182e22ce066501b4843140cc60645032b8190c0c9607ab018480054087609fb002b83eec0cce0e33035e8026c20c2065303a58194413ce0b5f0320844140c16060500f68429c0486022f088380a3c0cd10369800a838cc22ce066501848026c218a066308308194c00d6074b089f819140cae0643032581eac13ce0659084e8441406d20f5d00848075c027a0717033382814109a036702ba84644168a0669039d819740cd601af0141804c403920d49089a8409409c90717832c8192c0c860645032b8279c0f56030908628198c22ce0665084e838cc0136106103298441400d6036907ae8042404920117000a81d2c0ca200ab041c808bc140a036702ba83ec4168a06690843815ee222e066a8117c38cc0ca200ab0329819140c86023b08c1832bc045e066b02b38133406fa0c1504e68276c10ae074d05e440da60c8a065703218192c0f5610c5033180c2420c20653032c8441413ce1167033284274002a0e33004d801ac0e96065101b48199c015601ed00848045c0492083907ce819ac08270c15039d8306206d30645032b8190c0c9607ab08628198c0612106103298441413ce1167033284274002a006b03a5844fc140a084d01b3815d423220b45033481cec09d20dc3032e819ac1a92065b00d780a0c033a0c388018c076c0391001587198459c0cca0309004d843140cc610610329801ac0e960651089f819140cae0643032581eac13ce0b5f03208193c0d6e001507ae800c40cb2109d0882807b40cce084d01b3815d40e760733039c827cc09d20dc306a48196c1326011907be80432006311670332838cc0612009b000a83d74218a066308308194c0cae064b021d800c403da0ef50333400c622ce066508628198c1c660309004d800541eba10610329810ec1a360669077d819440906074b03228195c0c86064b03d58279c00620057002382fb41f7208d1077f819740cb6057502b3815ec08ba013f0333819ac190e08ca8018c459c0cca10c50331838cc0612009b000a83d7420c20653021d8346c0cd20efb03288120c0c9e0063035b819140cae0643032581eac20820fbb000d8199c051e003104ac824fc0cc20369022e8197c22e6065d01de845da06d30645032b8190c0c9607ab049f819841c660cab08628198c1b5a08ef01b18197400f201a7007fc07440391003188628198c22ce0665071980c240136001507ae841840ca6043b068d819a41f7606670147819440906064f003181adc00d6074b089f819140cae0643032581eac13ce0b5f0320830bc10ea06fb0645800bc110a088908aa8197c190e097303308115c12d603e1032e8348401fd002f83208190c0c8a09e705af821d4185e002f00188198408ae010f84b38299a0137064504f382d7c0c86064104f1832dc137a1041032c400561c66065103278018c218a066308308194c0612006b08b381994227e0645032b8190c0c9607ab04f382d7c0c8200150617821d40df6009b0426815d4232207330244819740cb2014306f082234005e002700188198408b209e8804dc19040c86064504f382d7c002a08750719819440c9e0063035b843140cc61061032980c2400d61167033281d2c227e0657032581eac0cce00ab008781964213a110500848045c049201190446824141072069f011d8026c0119010f8719819440cce00ab000a830bc0df6064103218191413ce0b5f043a8193c00c606b708628198c20c206530184801ac22ce066503a5844fc0cae064b03d5810ec10660da7000d8104c220a0605055c80254022e024305ad82214021e03690017819ac0cc20567022b8299c20be02c7032d8197c0ef60b3d06e1836f41bae04e504e0812ac22d606688209c43140cc60015061781bec22ce066503228195c0c86064b03d580c241066001b03a58322c1c6606510333802ac0c9e0063035b841840ca6113f0538819741a1e0413038b80254048a0b3f08aa838fc0cd10a7188b3819940876066708628198c0c8a065703218192c0f56117904b5825ec12be0d1b0741819840cbe08df87ca819aa082710c503318459c0cca074b000a830bc0df60645032b8190c0c9607ab021d8369c06120c8b0419838cc0ca2066700558190413ce0b5f043a8193c00c606b708308194c00d6113f0538819ac0ace0d6b055c822141876002f0209819841a1e0457038b8237c167e065f071e819a21ad7066501b1812dc1f490c3b83208190c0c8a09e705af821d4185e0b5b0442800bc0cc204570363c0f9c01ff06eb0533400560c9e10c50331841840ca6030908b3819940ca20645032b8190c0c9607ab0719832ac01fe0659021d8120c120a01d1004a8090c12b203690363819ac002a056705f68234c0f620489032e81bdc22e10959832c8459c0cca10c5033183514008e0fbb0333837a412ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x643032581eac060e043b04fd81af40136065102418005400d6074b089f843140cc609e705af81904038201cd0125800642306068f034283d74191609ed06a783c9411060027001740da6087610c50331819140cae0643032581eac035e0d7700da80ce40cba03cd05fd40cce1db20e3308b381994060e009b021d801ac0ca2113f08628198c0c8a) (ReplayFast.packedGroup 1 0x6ff05750244400be218a066303228195c0c86064b03d58052402a610808013c459c0cca03690719819140cae))))
def a1 : List (Nat × Nat) := [(10,0x16c0b404c8244068021), (19,0x1f00c906082d81680af04c824410007f02c0140090034), (23,0x5a02bc1400990488144068011), (24,0xa7838010006102f01700b0050), (77,0x1e20b405000d0052009), (127,0x94838010006102f01700b0050), (135,0x3a01b00d006483041320960440214090018), (279,0x5e01f00f105b02d015e09904001e40d006102c0124080034), (409,0x3241820b605a026412207902c8120068030), (411,0xff07883241820b005782640e0040), (412,0x3c41d00c905a026411007f030817c090034), (436,0x1e20c905a02bc13209103f817c090034), (447,0xf907883241820a004c82440e0040), (521,0x7f83c41d00c105782640e0040), (701,0xfe07883201680a004c824410007d0340160068010), (867,0x3601a00c906303041320960440214090018), (907,0x6082d015e0a003f01f0080034), (934,0x5a02bc14008103c8184080034), (1135,0xfe07e03e01c00b404001e40d006102b81540a0034)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x645032b8190c0c9607ab035d804ec0d1e043b025b8285c1ea6073d03bd822a400fe065b04e0c1a241591068f8719832cc0d761167033280c1c0136006b0328844fc218a066304f38195c0c8a064303258196412ce0109008b8092422fe118b03338180c052e0bc107dc808ec1bc61063032d40a16004e001500358459c0cca074b0328844fc218a066303228195c0c86064b03d5838cc13ce0b5f032080a14060e0567004d81a3c0cb2096704e0804ec225204e9032d81ad40e6e073d03bc819a4052a019d06d483dec21fd09c183478009c22ce0665071982734099a09c1035b8193a139b065904b3838cc22ce066501838026c004e0567000a801ac0e9610c50331844a409d2065b039d81de4109a06690333807b4191a0e6684e0c1a3c0cb20e3308b381994060e009b00138159c002a074b0328844fc218a066306a4813341fc6064f039d81d4400c6085504c98370c0cd20085034f827cc0cb607f101b380d8c0cce00790492c07441ccd068f80138459c0cca0567018381d2c0ca2113f03228195c0c86064b03d5838cc087608d303e1820940d7a0d490266804ec1fc5028580138005422ce066503a581944227e10c50331838cc0ca606bb0659804ec2252065b0081819640876107d048981f0c0c9e06b503bc80a7c0abe006304a5802d40cd20667035181fe41702008500ce83dc4024f01270095c04ac023d010388b3819942252065b07198194c196606bb001380054218a0663008180a7c0ab6055f03348199c03160b3a809dc1aec1a9204cd03278018c19d1010387198194c196606bb000a8459c0cca074b08628198c225204e9032d81de40cd20a8b014a8075416760e6706a282702004f001500358459c0cca0651089f843140cc60e3303358009c0cb2028506a28062c0222066704b38194c231206bb06598036401b6013b08bf83d740206065d00d7836ec1381010388b3819941c66113f0328843140cc6066b001381964050a096708c4803640ca6018b0333832cc01b6117f07ae80354016e028d008881d2c0c8a065703218192c0f56042d04e68040c124a10e08081c1a3c22ce06650719844fc0ca210c50331819ac004e065901428259c231200d903298062c0cce0cb3006d845fc1eba074b0216824840cd201030093802dc0d76011103278018c1296008503528352422520bd3032d41a3e1c6610c50331844fc0ca21167033281d2c004e065901428044412ce06530659819ac051a00b708c48036c01aa00d900c58199c22fe0f5d04e681aec0c8a065703218192c0f56068f035182f8c22ad09cd832981aec1cbe0665070c82b340cb606a3060b8455a13830667033281d2c2252065b087e826160ef2096b82b5813a212cf10c50331819140cae0643032581eac060e11048142c009c0cb20e5f03358005400d61167033281d2c0ca210c50331838cc050a096707ae8385c096a065d00a1806bc021201d7008b8046c132e118b08c482d3c0cd1096783358005422ce06650328843140cc60e3304b3810b4087e065d04b58194c196609738146838ba12d7066b08628198c22ce066504b3810b40cba01af02198196c050a0015003581d2c227e030702ba825ac0cd207790502813a4226a028d06a48372c0389096b814280d9c0cd610c503318459c0cca0967021681974035e0433032d810fc004e0659072f8005400d60645032b8190c0c9607ab04f382d7c0c82028304cb81b74033a10ff00eb836a401be0109043b8197c20660a3484b3c0a14004e065903358005400d61167033281d2c0ca210c50331838cc124206690141825640d760cb3005b8296c03aa00db006a8046c12ce01c104ab806bc2326065c84b3c459c0cca074b089f843140cc60645032b8190c0c9607ab07198050c029a065d032d8305c1c3e11290327832d4198d095983328194c060e0575041282132050b0027032c8397c0cd6006b08b3819940ca210c50331819140cae0643032581eac1c6609e70333802ac050a01ed07ce8091c0492118908718042212af0653032c8397c0cc60a6b00df82cec021a065f075c8196c0dfe0b428116c0d9c0aea0db28013c19ac002a1167033281d2c0ca210c50331819140cae0643032581eac1c66043b02418009c0ca61189035d80a3403aa022d03338118c1f7604b30490819a41df606d1049781ff4126a01c5032e80ce4020a11808497c195c0c8a0643032580634031201830485c197c143606608116c38cc218a06630328819ac004e1189006c8194c0d76116703328120c0876064504f382d7c0cae0643032581904045a0d4500c58061c031e0181032f8198414360f5d025b8462c16b208cb804d8227e05fa09848116c3b641c6610c50331819440cd6002708c48091c03aa065301468459c0cca0483000a819140cae0643032581eac23060f5d00f680ce41216090d06a4844a40cb5002787198194422ce06650241810ec0cd6001503a5843140cc60645032b8190c0c9607ab04f380c1c004e064f035b822240cce022d01428232c1a360669077d80ccc113e109d00f6830241989089f8719819ac004e064f035b80ccc22ce066508628198c087608cb068d819a41df6074b04448199c050a065101168120c002a113f03228195c0c86064b03d580ce4113e01c500ff8092c0cba023d04bd8321a06671167033281d2c087608890333843140cc6018b01994232e0ca21167033281d2c087608890333808b41c660027032781adc060e009b0241843140cc6064504f382d7c0c86064107ae812dc1572024308c1833140665088983328195c0c96036702ba83b6408c6022f8259836ca004f0e3308b381994060e009b021d843140cc60645032b8190c0c9607ab04fd8009c20f605f907dd4009e1c660645032b8190c0c9607ab01838459c0cca043b04fd81af40ca2048308628198c13ce0b5f03208182c0cce074d0013844140c0a01ed05aa8090c045d002788628198c060e116703328182c0cce074d03228195c0c86064b03d5810ec13f6002f071981af4066600268305c0c1c06fd) (ReplayFast.packedGroup 2 0xb55053f81fc4120d0a6787198459c0cca0307004d8009c0ace0f5d000a81d2c0ca2113f08628198c0c8a09e705af8190c0c82043b024182224096e033703338193c0d6e09cf01998074413b60669077d828d6051e093484edc38cc0c9e06b7033281de40ea20a1706a483f8a0d1f0e3308b381994060e009b00138159c1eba001503a581944227e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x56707ae800540e960651089f843140cc60645032b8190c0c9607ab04f382d7c0c82064f08af83524120e0363025a82cd40cce0bcb039d8197c09ca102f069c4241e00c6) (ReplayFast.packedGroup 0 0x29c622ce066501838026c004e))))
def a2 : List (Nat × Nat) := [(19,0x1fc0b605a0264122034), (129,0x3b81d00c005b02d0132091028013c092034), (147,0x2820cc03781b00be05c028013c09a00c), (149,0x2980cc03781b00be05c028013c09a00c), (157,0x25c0ff07883bc16804101b80d005200e), (278,0x7c83c41d00d806803081820b005102640f0070), (279,0x8003e41e20d806803241840b805802880f0070), (322,0x12e07402d8168099048814009e034), (409,0xc906082d81680990488164068030), (773,0x7c83c41920c104c82440e0040), (839,0x25c0e906082d81680990488140082034), (1092,0xf906803241820b405802640e0034), (1103,0x50826412207002400e0030010), (1125,0x7882d013209103801200700340148060020009), (1155,0x155025c12805702a011406802480dc06002f0148038014008), (1157,0x1d00d806803241840b4051026412408a02b0150090034), (1170,0x9483800fa0790308134092020), (1175,0x1d00d806803241680990308164068019), (1195,0x2c014807883801a00c806002d012208003e81600a004601c00d0060020), (1196,0xf9074034016809904881c0080034), (1203,0x3041680990488164092034), (1205,0x7e83e41e20ee07603a0160070), (1209,0x38018007f03081600a004f02080e006e020), (1218,0x3f41f20f107703a0160070), (1248,0x8803401600a004602200a004d0180080022008), (1254,0x3b81d00c806082d81680990488140080034), (1261,0x25c10007e83241820b405802b8140099038010006800e), (1306,0x16007001f40f206102e016009e020), (1331,0x4b81d20c906082d8168099048813c080034), (1336,0x12e09403a41ae0c105b02d015c09904881f40a004902000d0060029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f0142825f412f6065b032e8275c11da0de700c78283c0cc102858737818dc1ce10139833281b640cce0e3300f380a5c1cde06bb010b8091c15b20af3079c8375c0cb6065d0081c2f6c0cbd006b83328193c1cde066b04a682c941629002783688193c0cce10c5033180a5c1cde1061071981aec0c8a065703218192c0f56002703358253401a601d5006c8091c0236006b032c80ce408760efb00e283514030e01810485401ae0e96066708628198c052e0e6f0830838cc0d76001503228195c0c86064b03d58397c03da018b0733839c411460dd7032d819840cbe077b021980b44198610db04948387c0cba1023077e4009e0da2066708628198c052e0e6f0830838cc0d76001500138197400d60659072f8050c03da018b06478198405a20103054581ff416760bc7008d8196c0cbe1067008cc1dec204501038333838cc03da0e5f080381d2c002a10c50331819140cae0643032581eac060e056701ac839041172065f0412840bc14d1006b801381974200e074b000a843140cc6043b077d8244c0e76077b032d804fc00d6030704b8401ae0da20663014b839bc20c20e33035d8195c0c8a06430325824440ffa0bc703308351403160f008013c401c1cde10c50331841841c6606bb03228195c0c86064b03d5810b4125a04cb04af844a41516065b00ea8098401560b27032c825ec0cbd001588628198c0c8a065703218192c0f56065108b381994004e006b032e810b4125a04cb03348040c0cb20015041881f0c12be089d0483825ec0cce05690329819840c9e0c870368806041c210015808181964004e11670332801ac0cba092d0334800540e9610c50331819140cae0643032581eac1c6604b303338046402720653019b80c1c167a064f05f68196c0d6e015301998275a027310c503318009c22ce0665003581974125a0669008181964096606670147838cc0ca20483000a81aec0da20139032780a14016a0a78809cc040c0cb2006b032e8009c22ce066508628198c1c661073083e80c1c0135011988628198c004e11670332801ac0cba092d03348040c0cb204b3033380a3c1c660f5d03288120c0e9601d1012580a141bde064f033080aac1296045708ba4040e004e11670332801ac0cba092d0334810b4002a074b089f843140cc60645032b8190c0c9607ab07198279c1cbe0103018382cf412be109d05f68196c1c2e06bd03448199c003201cd07334040e1cbe002708b38199400d6065d0496819a4002a0651089f843140cc60e33032981aec1966100b00ea8036c01560f5d070b844b40d1d00ab8332824b40cd204cb02168198c1062112908be8199a00d7002708b3819940ca210c50331838cc11960a67032c8050c01560063003580464099601028055c43140cc60a67032c8050c1196002708b3819940e96065107198193c099a010304e680c1c06fa011908968205c1e4a0a408035c43140cc60a67032c8050c1cbe08cb0055804e401b6009500138005400d61167033281944227e0e33035b8018c023206530081832cc016a0d4903fc8235c22c202970353819840cce0079022c80dae06d6099e808cc43140cc60a67032c8050c1cbe08cb005580464004e006b08b381994227e0645032b8190c0c9607ab07198279c16be064104b383ccc021a01ed033380d9c14e20433032d8037c01c2065f06a7821dc197e045f04458403420710a718533819641c6600ab008c8397c00d610c503318050c12ce0f3300f68199c06ce08cb00e98009c002a1167033281d2c1226095903bd83e840cb50a678465802ac01b601d300138005422ce066503a581944218a06630719810ec0906091303bc81dec0cd2065b009f8241c0c9e06b7080582224066609d703334241e22ce0665021d8009c0e9604cd04a581f0c0ace107c8465c02ac01b601d300138005422ce066503a5843140cc60e3304838193c229a08cb032c812cc15f60667033483bec051e093504a581aec06660a4a84a5c1994066e06528465c241c0c9e11670332838cc1eba00ab008c80254004e006b03a5843140cc60e5f00a180d8c23160653019b8232a120f11670332838cc1eba00ab008c8025400d6065108628198c0c8a09e705af8190c0c8206b701428397c0286036308c582d540ca604830465c259c1e650363872f812dc096a0df7079940a161c660651003181adc22ce066507ae8191413ce0b5f0321819040cb20483025b81e2c16b208ca8055c009c002a1167033281d2c0ca2113f08628198c0c8a065703218192c0f560e3304f382d7c0c8200ab021f8050c027e0149032c8196c0906077b05698244c060e02fd07ae8194c20fa098904de81a3a01570027000a8459c0cca0651089f838cc0c8a09e705af8190c0c82028507ae802ac0ca60cb301b1841f40d1e09e3046ec32dc119709bd046540d8e1c660653065981aec22ce066507ae8009c002a006b0328844fc218a0663032b819140c86064b032c8397c06c602fd017881a3c225a055f024f812a422fe00d9008b8402c14aa0669032f81de411b604f10804820e6138608dc8347c194c0d76064f04a5802d40d3e06a107748241206c70659072f838cc0ca60cb3035d8459c0cca0f5d003581944227e10c5033180d8c0cce107b00c58193c1e66006304a58045c21cd0363832c8397c1c66113f03288459c0cca00270329804ec196606bb07ae8005400d6074b08628198c0c8a065703218192c0f56055f025a8127c0952117f07f880364022e100b082e829540cd20661032f81de411b604fd02788319c201209c305e182372015711670332838cc050a0f5d0013801ac0ca2030702b38026c0d1e0a67032c8259c021201170124802ac0d6e064f060780df4229a0f2504f980d8c0f1500ab8347838cc22ce066501838026c1eba074b0328844fc218a066303228279c16be0643032082cfc0c9e090701b1812d411d206670334802ac10720a71065742cfe004e116703328159c060e065107198191413ce0b5f03218190406fa114d04f980d8c16a90a718347829c41c65) (ReplayFast.packedGroup 2 0x7ab04f382d7c0c8206d100138199403ce06d90035804e40cb20e5f00ab8062c1a5e108505b58287c1d320f55032f80ddc06b205110661818d4145901398333838cc0d7610c5033184184052e06d100138199403ce06d900358193c1cde001503228195c0c86064b03d5804e4151600d303a380c1c06ee115901ac802d41d3a02130111809341bae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30701ac804e41cea02858625819aa02730359032c8397c1c66021907d983e0400d7062705344009e0cce10c5033180a5c1cde1061071981aec002a0645032b8190c0c96) (ReplayFast.packedGroup 0 0x199c1eac0e8e))))
def a3 : List (Nat × Nat) := [(10,0xb605a0264122034), (19,0xf807402d015c09904881f4082034), (53,0x1aa0c105c02a414009904b0220082029), (85,0x5801fe0e8070033c1680910380124068020), (129,0x1d00cf06683241680990440150090034), (140,0x5201e20d5068033416809103e81a00c205d02c0140092034), (156,0x5c41aa0c806082dc1680a004c82200f20680308140082034), (322,0xfd06082e016e0b405802800fc034), (409,0xfd07803541900c206082dc1680a204c824812208a03c81c40d0061028010406802f), (433,0x5201e20e905a02a40d0061028012408c034), (437,0xff07c83c41d00d806b82a4132078), (839,0x9703001680ae03400e006e034014808001c008), (1052,0x4001fe0fd07d03d01d80e006a833013c09c04902280f8061), (1134,0xaa80f105a026412409104501c009003801a00a4014009), (1189,0xff06482d01600af04c81c0080034)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b018f80b5c060e0359068d8312c213a042d0219840b40cd6065d032d8197c035e0fae818fc397c0c9e0e6f071981aec0c8a09e705af8190c0c82073307b48036401b60e7101ae80cc4063e09bb03d783f920667077903a58352409d204e702ad810b40cd601ff032e40b5e218a06630333807f40cb2018b072f8009c0cd2019303bc8401c0e96064f014b839bc20c20e33035d844fc0c8a065703218192c0f5609e705af8190405ae0c2f043a81bec00ca093704a68244c0ab6092d0219810fc09d2065d032d826741c5204c70261844040cbe0de50458833c205af01fd032c8009c0cd2019303bc8401c0e9610c50719832fc05ae094d0489810cc087e1123032d40b5e218a06630333807f40cb2018b072f8064c0e960027032780a5c1cde1061071981aec002a113f03228195c0c86064b03d581fe4126e00d901238036c01aa011b0033839c40472008701ae80cc41bc606a3039a82b3405ae065d0170c10b4153102d7872f819a40ef2064f08628198c20c20e33035d844fc0c8a065703218192c0f560143072382fcc05e20f8b0335407f6004e066900c981de4200e074b03278199c218a0663014b839bc20c20e33035d80054227e0645032b8190c0c9607ab04f382d7c0c82043b02738346c12260d490335825340ff2093701238019c00ca08a3043a81984059a0929049f819740316019f80a182fca0327002703348193c0cce10c5033180a5c1cde1061071981aec002a113f03228195c0c86064b03d58199403ce033302b4807f406ba0ea7016b81cc40e76073d03bf80b840cb610af087b818d417de019f00c9802e40162065f07188444405e20a86816bc199c004e066902b4839bc218a066307198199403ce029708308005403fa035d075380ccc0c9e06bb016b81cb41ed20217041883a8c1d3902d788628198c0cce0e6f0013819a40ad20665000a807f406ba10f3016b8193c227e02970830838cc0d7601e705cc819ac06660645032b8190c0c9607ab0170843dc0c6a0eb904578378c19f20d4500c3806040cbe0661088881434078208490222c1114089d02e18737843140cc60e3303328079c052e1061000a80d741d4e10f3035d819140cae0643032581eac03f2065d02148227412f60661032f806041d4a06ff074a80b7c05c20ad303d881cac22960a5f0617418d6002a035d07198199403ce064f08628198c052e0e6f083081aec227e064504f382d7c0c860641087b8273c0c6a065b00a882b64042a0217010d84254122e0637833b8353a0c6b0665071981aec218a0663014b841841cde01e7087b8005406ba0ea708798193c227e0645032b8190c0c9607ab04f382d7c0c82043106fc8198403020e95017081ec40c6a0215011184254126a08750152819720c6b066508628198c1c66064504f382d7c0c860641086b80834028e06ab032e83e340a2302a5043a407f60c9e113f0333843140cc602970332841841c6606bb00f38009c0cd2056905cc819ac06660e6f000a819140cae0643032581eac0c6e0731039681d1421e6088b056c8196c1bf2097d03308197c030208cb00ea8091c01b6094f011d8378c0a220b8d0457807141706038d04d9807f4041a10af0352818d40111038d81c680e1c141108cb8333815a41116064f089f843140cc602970332841841c6606bb00f382e640cd60e6f03fc803340c6a06af03538083400ee01fd0121841ac129e0de305c64222e1c66066500f3843140cc602970737841840d760213010b81fe4019a063504e9418de0ad20e3303328079c0c9e10c5033180a5c1cde1061035d844fc0c8a065703218192c0f5609e705af819040c6e02f104458084c042a0217011181fe4019a104d005c818d40d4206cf071883dd4011209e3065b807e40cba0429044e825ec1d1a0661032f83514117301a300c8c06440389088b87198199403ce10c5033180a5c1cde1061035d844fc0c8a065703218192c0f560ad9032d81dfc0f860bd90418803340d5e0af304458081a10630e3303328079c218a0663014b81aec15b2065b03228195c0c86064b03d582f64086206ff08308279c16be064100ea80364106209e306fc825f40cc2065f0445826941bba114b07574222e0cb6043108628198c0c8a065703218192c0f56014707c7420c61c66066500f3843140cc60297035d82b640cb60645032b8190c0c9607ab05ec839bc13ce0b5f03208273c102e01570707824f4185e0825816d82aea102f0e3303328079c218a0663014b839bc0d760645032b8190c0c9607ab0576826940d56114b07f241f0e0cca02970737841840d760e8700ae82bb40d5e06b10675803320c6f0e3303328079c218a0663014b839bc0d760645032b8190c0c9607ab031b82b640cb60ad3079783ac20c6f0e3303328079c0c9e10c5033180a5c1cde1061035d844fc0c8a065703218192c0f560213010a8085c0ff200cd035381a840c6a007b0044832dc03f20ea0831ac193c016a0fed07198199403ce10c5033180a5c20c2001503228195c0c86064b03d58279c16be064100338019410ea02cd01a9823e41bce065c82b4c38cc0cca01e70327843140cc602970737841840d760015089f81d1c060e115901ac81d441896066b04a6807d418fe0e750350830120667066707198199403ce002703348193c218a0663014b839bc20c206bb000a819140cae0643032581eac0cb20e5f00ab80ccc0cbe0d5d02b381d1c060e03590625819ac129a01f505d7839d41e7a0c65066483eca0acf06630333819640316066500ab8397c052e0e6f08308426416f60b4d0335806fc1eda0bbc8199c43140cc60667032c8062c0cca0157072f838cc03ce002703348193c052e0e6f083081aec002a0645032b8190c0c9607ab01998414c21320b7b05a6843cc0cd60de300df81d1406ba0eb902b38084c042e024d03fc83dd404760fed0580833220acf035d03328055c1c6601e7033480a5c0d760ad907b58330c115e031f059440cce0cca10c503318196402ae0e3300f3800540c8a065703218192c0665) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2748013c199c218a0663014b839bc20c20645032b8190c0c9607ab07198193c004e066900c981d2c200e077900fe807b40cb2043b02738346c1226066b04a680ce40ff2094300ea808dc0456107700e2407f60c9e002703348064c200e033303a58199c218a0663014b84184002a113f03228195c0c86064b03d58279c16be064100fe819641cbe) (ReplayFast.packedGroup 1 0x1fd80e0829cc20de09fb04de8227a0327066b032c843140cc602970737841840ff208ff013c83e6c18aa))))
def a4 : List (Nat × Nat) := [(19,0x7c03a01680ae04c8244082034), (200,0x16007002000c205e02d81600aa020), (201,0x3f81d00d006002d013209103c81b80bc058024010407c034), (207,0x3801800ae04001fc0dc06102c013c09204101800bc04000e), (254,0xaa816007c03c41c00d006102d015e0a204c824812208a04402000f207003081780b0057027812008203801a00a404000a), (368,0x78833c160091046022010e010), (409,0xfd07883a016809103801bc06802f), (454,0x7f83f41ba0cd05f82dc12408a), (546,0xf607a83601ae0d5063031412c056), (648,0x155019e0910478228014006), (691,0xf807803801900c005a01f00d005502080d006002f), (692,0x1fa0f006082d015c09904881e4082034), (795,0x5540228028012006), (993,0x5c01e00c005a01e40c204101a00a402200e), (1035,0x2e012807803a01680b004c824411e0790280104068008), (1042,0x36419a0c906102a41440a104c8248114085), (1116,0x16007002000c205b02c015c0aa020), (1125,0x14007e83e01e00ec06482f01700b405702a013209102b8154082034)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e708ac81994213a065900178052402a6065d06328196c185e077b0608837142251002f88ac81994087e030703a3843140cc60645032b8190c0c9607ab04f3834cc1f72065d009f8196a00270027032980c1c0c8a065703218192c0f56001308ac800bc0cca043f04fd4004e004e0653000a80c1c0e8e0a0d03a8819a40e720733039d8199c218a066301ac839f40c8a065703218192c0f560e33009c81f3c1cbe01ed00c58087c044e065f018f8015c002609630534830bc1f020a0104a9804a40cb60a3d04a88401c1a46065c818fc194c002a030703a3828340ea20669039c81ccc218a0645032b8190c0c9607ab0541830bc14020c5f0131c284c0af5022788628198c03160e3300f68397c0ca60015018381d1c141a0751033481ce406b20e7d03228195c0c86064b03d58279c16be0641011380664063e0847054181974185e0875067d8327c04c6066b06118284c09cd031f88628198c0ca60015018381d1c141a075103348066403160e3300f68397c06b20e7d03228195c0c86064b03d58279c16be0641035e8329409ce0cd10509836fc0cba066b064f821d2043f0667071981f3c03da013900138194c002a030703a3828340ea20669042b81ce40e6610c5033180d641cfa0645032b8190c0c9607ab018f81b5c0cbe03cf0617833f4043e06bd002b8139c11820a130330830b40cd5021f832f843140cc6018b03228195c0c86064b03d5838cc1aea083308478087c165d07cf809c8009c002a0653018381d1c141a0857039c81ccc0cce10c5033180d641cfa0645032b8190c0c9607ab07198279c0cb2031f032f80f3c185e06d703e783bfc0cca06bf027341f3e0cb200270333800540ca6074708628198c06b20e7d0183819140cae0643032581eac1c6606bd002b8139c08760a10836bc19140cae0643032581eac002a0027032980c1c0e8e0a0d039c8215c218a06630399804e4063e03cf061781d440cd2065f00cc8199c030e0c87039d80d641cfa0e33022b840f40cc206bd02738401c14260d230335819740d630c2d011581f8c0c6b007d04564139e0cca01e706bc40f3e06b20307036f80a8c059a03250409827b4079e0c52818fc0c1c0f56091d022e81b84117600570541404e6004e0653000a80c1c0e8e0a0d03a8819a40e7207330333843140cc60359073e819140cae0643032581eac1c660139032c80c7c200e06bf00f3835e40cbe097d048e811740cb606e1045d80dce031e0e98818fc19640ca60015018381d1c141a0751033481ce40e76113f08628198c0c8a065703218192c0f560e3304f382d7c0c82066504a5825a40136043b041983bec0cd6065d027381af41dfa033906a48073403b601310564845a41f0a03e4809cc009c0ca60015018381d1c141a0751033481ce40e76035901b9827cc0cce10c50331839f4227e0645032b8190c0c9607ab07198279c16be0641072f807b40316013903328284c1a46066b032e806bc1ee201d700ed8419c09ce09ed06a480c6e0f9e0874809cc43140cc6066700c5838cc03da0751033481ce40e660307000a819140cae0643032581eac200e06bf06bc81b641d32057f04d68197c1606065b031a8086404460a01032e81b8411da02a301928258c02670e5503304009e0cce113f08628198c0c8a065703218192c0f560e33035d841841cde0297001381d0c0266066500f380c7c1cbe0157009c8088c039a01d105a682b64040e081701838196c0d620acd0605404e60dae066108628198c0cce031f00c5804cc0cca0157072f838cc03ce002703a180a5c1cde1061035d800540c8a065703218192c0f5609e705af81904037e0eb9018d80c1c06e60359009c8197417ee066b0286830fc0cd20d2d03e88084c1e82065f07898415a0273030707198199403ce10c5033180a5c20c206bb000a844fc0c8a065703218192c0f560cd1032d82b6415f21145032f821640271031b83318199c0316066500ab838cc03ce02970737841840d760b6b05bd843cc0cd20de301ae80c6c149207af839b81cd60e66072d829f822bc1a1506d788628198c0cce031f00c5804cc0cca0157001381d0c052e0e6f0830800540c8a065703218192c0f5604c30476806fc0f96065d033580aac071604dd031a843cc06ba031b052480d0e0e460342831ac00540716074308628198c0c8a065703218192c0f56030701ac830fc19a204c7864c819a20987066707198199403ce10c5033180a5c1cde1061035d8131c0029031f8333838cc0266066500f38009c0e8610c5033180a5c1cde1061035d800540c8a065703218192c0f560659018f81984098606e1070780a8c1612065d04768088c169a030708a44130e0cce0e33035d843140cc61061073780a5c004e0133018f819840cca01e703a1800540df603e102618131e0446024b05a6826b41146030701ac80a16050a06688261c19940df603e108628198c0302065907198079c0c8a065703218192c0f5608ed032e810a412f602ab04078197c22820eb107c3837741d4903e188628198c0c8a065703218192c0f56015d00a38057c0663080f032e40c7e0cb20e3303328079c002a10c503318195c0c8a06430325837e40cb60151056c8084c044608eb032f807f4185e0dfb0888407f605460193819283462026700270333839bc218a06630830819140cae0643032581eac1c66112d032c810ec046e106f083d80c1c02660661022b8286c141603e1032f8196c130e09228099c401c004e112d032c810ec0e8610c50331838cc0cce0e6f011b841ec060e06bb08398197420c2106f083e819ac20ea066903bc8139c1a920645032b8190c0c9607ab019c80a5c0302091100c981b2c017a065d08968196420fa066b08628198c1c6606670737808dc20f602f1083780a5c20c206bb089f808ac03fa01d500ed809f4019a02770367804cc05af06d70718408de200e0e3303228279c16be064303208237203fb112d032c810ec200e066708628198c052e0e6f0830819140cae0643032581eac1c6609e705af8190403f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba702088103c185e08750032804e4076e03a7030880f92076f05fd07198181c0dfe0e87033380054218a066303228195c0c86064b03d58196403da021f032f828041fb20699080a4087e03160c47030c83282027306670331838cc08020ef101d980edc0dd60659032f82ddc170e01ed05f2404a6060e074708628198c0c8a065703218192c0f56) (ReplayFast.packedGroup 1 0x1398803844a408660027032980c1c0c8a065703218192c0f560c1103bd81bfc002a035903a3823a40cd2012907198004c0c9e06b70333843140cc60e7d04f382d7c0c82))))
def a5 : List (Nat × Nat) := [(9,0x3e01d00b40578264122034), (19,0x3e01d00b404c8244082034), (23,0x3041680990488144068010), (148,0x3a01820b404c82440a2034), (153,0x14805b82d014c08e044021c0d006102b0140068019), (156,0x1f00f1074033c19a0b404c8244068011), (201,0x35c1920b7057826411c087), (254,0x35c1920b70578264122087), (271,0x7c038019a0c805c026412208804282000fa07903401840aa04d0248044010007), (275,0x3201680af04c82440f20550280124080034), (283,0x7882d013209102400e0068009), (305,0x3c41900c105b82d014009904882000fa06802c0100068010), (322,0xc105c02dc1680b005001f80f8034), (363,0x5a02780f604b01d00d003c01c), (397,0x2aa053819c08a04301b80bc050027812401c00a), (399,0xd506402d015e09904882000d00580280100068010), (408,0xd005a02bc12208c0440138068010), (417,0x3b817c0b0057829814a08e), (441,0x3c01c008003e81e40e206102680a4040019), (496,0x5a02bc13209104601c40a2034), (609,0x5841f00f005a02c013209102b8140082034), (611,0x1f80cc05a01840ba034), (627,0x78030417a0b404001e40c205502800d0060029), (794,0x16107c02000f207603a01a40b0029), (856,0x3e01c008003f81f40f207403081700b005702a814009e029), (918,0x1fa0f807a03c01d80e006e030017807c), (922,0x1fa0f807a03c01d80e006e030014a07c), (983,0xfd07c03d01e00e006e030014a07c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x267006681e3c015a094d005e83c2c1f5a105d032f8078403ca01e704fd8335415990027880381d2c00260015089f843140cc603070094815d4004e00850330807fc0c16095904268281414260f1f032c810b40866073b0334819ac0c9e0967032e8196c226a028300d4832540392028580ed82faa03ff030703a5800540026035f08628198c03fe028d014a80a120af70c4b0334407fe218a0663083080054002605750013802140cc20129018380d7c0c8a065703218192c0f5609e700ff8197c1f5a045f05478404c0bf205290334819ac1f72046906a581b440cb607cb029bc1b74033a096080ffc43140cc61061000a8004c0aea002700428198402520307071983ea4200e074b01af819140cae0643032581eac00fa01cd00ec83c540cb201e70271823440d6a077b05198196a03cf06590331810b40866065d088e8196a010b035f028381e7200fb066303cd81f6c035202848013c04a4060e0e33000983ea40e96001508628198c0c8a065703218192c0f5609e7076c8196403da0027032f801f420b20661082e8075c010a1061014b8183c1a4e0fc48042c0c1c00260ed903228195c0c86064b03d581d2c218a066307198196403da0129000a83ea4004e065f003e841640cc2105d00eb8401c06be09590502839f4085a066904da8197200fb10c5033183b640cb2018b0719807b4060e074b000a80d7c015e0c810319817fc0c5a0e430334839f40af50027800983b640cb2030708038005406be10c50331819140cae0643032581eac1f5a063308178256200270015089f843140cc60645032b8190c0c9607ab07198279c16be064103338009c0ca60747018380d641cfa0013032781adc0252007d00428284c013608e907dc82fb40cd60669032d819740dba019d00ff806bc03ce103700c78072403ae01d90234807b41cca09e48234c279c0cae064503218192c0cb20241822e83bfa03cf066903278198c0cbe0c87050a8074c04ce025b035981a8419110085803e8009c0ca6012907198004c0c9e06b7000a80d64060e07470333844fc218a066303228195c0c86064b03d58279c16be064103328181c15da0215010d80904166a03a1033580de403ea0087004281a8c00ca087506a781b7c059a01e7032f830c408d209e3033b8196415a610048234c19140cae0643032581eac1c660cd306768196415a6065a80f3c00540c82064303228279c16be00130327838cc218a066300138194c02520667035b81994227e074701838181c15da021501ac80904166a066b00fa80e8406f200850032821d4059a006704c980dd406de0e7d061480934042601e7032b8192c0f560c6704b181c2c015e018f084b811a41ece0a1f04ca818bc173e0a2b01aa814dc0c2f062306ac40906218a066300138194c0252066707198004c0c9e06b70332844fc002a074701838181c15da021300f3801f406b20e7d03228195c0c86064b03d58279c16be0641039981ce409ce0847032f840dc212e099506fe8201a00fb00270329804a41c660013032781adc002a0359018381d1c0cce113f08628198c0c8a065703218192c0f5609e705af819041d0e007d03328079c0bf606190120819ac06ee0c3f059a836340e660739032f8247412c606e08120c43140cc60667000a8009c0ca6030703228195c0c86064b03d5844fc0e8e00130094801f40c8209e705af838cc0c9e06b70743819940bf6061901ac823040cc20181030382bb404fe024d00f3839f41a7a022b00d4809040c6a0377061f8185c0cd20c870352c067422b906358332807d40ca6027507b0822fc0aff075102bf418660c0e0e3303328079c1d0e064f035b8194c06b20e7d03228279c16be0641032c820bc042a021907c0829a40cbe04e7054b82cd407420d4f033580de40c23006505dd4181e1c66066500f38193c0d6e065301ac81a940db20669050c81d440cd608bf00fa830141ce905fb80f3802bc00ae05f7075983ca402730b47000c401f61d0e00270329804a40026064f0333800540e8e10c5033180d641cfa0307089f819140cae0643032581eac1c6609e705af81904142608e90335819a40272065b036e8067400fa065900f68062c194a09f5032f8353c10ee0cbf00328327c193a065d0216808f4015e005707e48425a047b0659032b819140c86064b0534834e41fb202d305b88198200fb0139032d81a24218a0663000a8009c0ca60359018381d1c11d2066900ce81b7402520e3300098193c0d6e0667073e844fc0c8a065703218192c0f56043b003e807b4031605fb0460819841f9a0d92803ec194c1426066b03338198c06b20e7d032b819140c86064b019c801f4038601c9002b835141b59007d832980d6411d206690509819ac1d0e06670331839f41c66065703228190c0c9601cd01258006400ae08c106d6819841a8a045d01158364c190e007c809cc0054004e065301ac80c1c0e8e08e903348284c0cd610070094838cc0026064f035b8199c218a0663073e819140cae0643032581eac22520d49009c81974035e023d030383bec0c220df904be819840cbe0c8700c081ac20c23065d000a844fc218a066303228195c0c86064b03d5817ec139608c100ed82fac0cc1060788628198c035e043303bd81bfc002a0359018381d1c0c8a065703218192c0f560e33032c807b4031603cf075c8066418ae065f081180ecc03ae06e100e08369c12c503cf88628198c0cb2018b0719807b4035e0e87000a819140cae0643032581eac13ce0b5f03208272c193e01cd00eb8353c1f7a0f8103428197c15920da70534408f6002a0027032980c1c1426066b08628198c0272065d00d780d640e8e08e9033483a1c02520667073e838cc0c8a09e705af8190c0c82019d011e81964076f01ed00c58276403ae09ca811ec17f4218a0663000a8009c0ca60359018381d1c11d2066900ce81b740272065d02198284c0cd601290333839f40c8a065703218192c0f560e330308823041b5a097d0330835140cbe0c8703f1808ac0c6a0d92803ec01f40479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x469049c8197203cb074b0009843140cc60645032b8190c0c9607ab07cf83eac2121012980138194c0cd206d108628198c20c20e33035d8004c02520659021d83bec08c60fbb049780786015a07fc8094c009c0ca606690368843140cc61061071981aec00260fa903a580054227e0645032b8190c0c9607ab032a819240c8207cb00e68075403ae) (ReplayFast.packedGroup 1 0x258177802b4004a0a8b00ea80354103e065f0163821dc0fa60e33032b8190c0c8a064b0370832ac0c8209e705af821dc218a066303d583ee417da))))
def a6 : List (Nat × Nat) := [(9,0x1f00e805a0264122034), (18,0x15501e20e807003601800b805a0280132096048822811008003e81840a004101a00c005202000c8038014008), (19,0x3c41d00c105a0264122034), (62,0x2c00e006082e016e0b4058028010005702a8140068020), (66,0x4001f20e806b82dc132078), (148,0xfe07e03c41d00b4050026412208003f815c0a0034), (156,0x17008803c00f20710308140060029010004401c008), (240,0xe006002000c205c02c014008203c01800a4040019), (242,0x7883a01680a004c82440a2034), (243,0x7883801a20c805a02440ae05502800d0040008), (286,0x3541900b805b82d0140099044021810a068030814006802600c0038010007), (288,0xafc0f107403541920c205102801320920450220090010), (322,0x16106701b80c2057028013c09200e), (475,0x554070032011408003c81840bc05c028013c09a0490148044014008), (487,0x1a00c805c02d01600a004c824411808003f81e40b805002780d0060011), (667,0xb083f010007d03a018409a03c), (701,0xff06082e016e0b405802800f8034), (703,0x8083f81f00f0070030417a080), (765,0x15501e009904881e40e206102800c00520190088038014008), (771,0xf005b82d01600ae05002640f206d028010006800e), (776,0x25c0ae03f81c407c03001780a401c007), (779,0x7902e81680b30548264052019), (780,0xf006402dc1680b0057028013208803c81840a004001a006002200e), (850,0x7403541920b404c824411007d0308174090034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1501688004c1c6600250332843140cc60d2f032f8117c03d206bf08a8820dc0432021701098397c0c8a065703218192c0f5601050183827a413de0f1b03138444a020b06d101af838cc0c960ae7054582c141fda00ad04bc82a7c21b60f7e804bc004c002a0661028380b441c6600250332843140cc60d2f032f8117c0d7e035f03228195c0c86064b03d58062c031a0967029682a7c0ca60ae705458111c058e0fed004b8113c0dc206f904bc4037e00260e33001281994218a066306978197c08be01e9035f84544106e0269011181b64002a035f00df8062c02fe096703308194c0a0e06d10410814b2004f0223033180674200201bf00c6805fc1c110025800980054227e10c50331838cc0c8a09e705af8190c0c820027032981aec20c201e5033481b44052a01ed02af819ac020a065902b58009409c2042d0219819740cb601af00ce83bf403aa01db013382b9c1c960fed04a6802ec04da08f5018d400960ad60105032c8004c03da055f08628198c004e065300f2819a4052a0025017e841841c6606bb07d48005406be064504f382d7c0c86064100988351408be0459028a8197c0cc20a6b05ef82aa4033200a507f68253403ae0b0b0617821d40df600f100868037c01ca065b03bd8262a0263056b008281964002601ed02af819ac218a066300138194c03ca0669014a81b4420c20e33035d8005406be113f030081974035e0131032d81b74033a0efd04938075403b60267073782b9c1c96025b01368352c17d607ef019ac141c0cc101318098818040cba056b008281964002601ed02af819ac218a066300138194c03ca0669014a81b4420c20e33035d8401c0e96001501af844fc0c8a065703218192c0f5606ff03bd82f8422520d4903078075403b60ae7058282fac1fda094d033080cd412f1060f8331806bc06be061c8098c004c03da055f0335843140cc60601032e806bc0ad60105032c8009c0ca601e5033480a54004a1061071981aec1f521007000a80d7c227e0645032b8190c0c9607ab015d8183c0ef6112906a4804c4159a01cd030ec2eac0fa20efd07b88265c0cc2065f00ce8405c031a0ffb054f404c60cc6065d00d78191413ce0b5f0321819040d0a068906a7821dc01da013100ed81f441dfa065f075c840420c03056b008281964002601ed02af819ac03ca066908628198c004e06530830838cc0d760fa9080381d2c002a035f089f818040c1e0c1708948193c129a0d4905738036c01aa061b86d18021a0c1f0663014a841840cb606dd061081a240cbe0acd00e68399c1ffd060182b5804140cb2001300f68157c0cd610c503318009c0ca601e5033480a5420c20e33035d8401c002a035f03228195c0c86064b03d583f8415ce0bdf00ea8197c1756066101688141c0c02065b036e8399c1ffa10168300c1d2c17c211290208810541445056b808281964002601ed02af807940cd210c503318009c0ca61061071981aec200e074b089f819140cae0643032581eac13ce0b5f032083e7c0286014d032e8196c1fc20e1f060b844a415ce087503278352401b60a3e8082c004c03da055f0335843140cc600270329807940cd2029503688009420c20e33035d83ea4200e0645032b8190c0c9607ab021d83bec08c60fbb0876824bc151607fd00ea83e7c126a01c5032e80ce41b92062b00828430a03db100703a5800540026035f032b8192c03da043b076c8118c1b6501ed88628198c004e065300f2819a4052a00250178841841c6606bb080381d2c00260015032c815dc03da06610042839bc2256018b02b5415de0e96043f00a68138a03db10c503318196402fe00270329807940cd20295001280bc420c20e33035d8401c0e9601ed0737844ac0ad70b3b0271c39e409c501ed832c843140cc600270329807940cd20295001284184200e074b000a8004c06be0645032b8190c0c9607ab04f382d7c0c8201ed06d98138c1836045f016d81cdc0e7a077b03bb8197c0cb60bb505fc813a6118e087680f6c43140cc6065900bf8009c0ca601e5033480a540da2106107198004c1f52001501af810b4086601e7032e8196c0cbe01a7036e8067408be0997063d814a203cb00250178843140cc600270329841841c6606bb000983ea4200e074b000a80d7c0ad60779049082714087e112b00428198403ce0fa3032f40096218a066300138194c20c20e33000983ea4200e074b000a80d7c03ca002502bb80a5c051a02950042819ac0cd2066105a883be41242065f02318079a004b01e508628198c004e06530830838cc00260fa9080381d2c002a035f089f819140cae0643032581eac004a056b03bc82484138a0aa106e1813a40cb2065d032d8352420a2018d02258075c03b6106705f5807b408d3008503304112e0cc60d2700e08197c034e01af0278819841682066a8094c198c031a1061034482b34039a00d507b483af2004b01e508628198c004e06530830838cc0d76001307d481d2c002a035f03228195c0c86064b03d5819a40da200250330804a40cd604ff02af811a408960f0b07d6819640cbe017f03e8829ac03ce01990133839bc1836025b0295c352c0a61044b88628198c0ca61061071981aec002a001301af802b4030605ff0535814c40a56044b032f411a60026012903358157c0cd2002503308009c0ca606d100f2843140cc61061071981aec200e001503228195c0c86064b03d58279c0c0101298334800940cc20027032981b4403ca10c50331841841c6606bb08038004c002a0645032b8190c0c9607ab04f3804a40abe04690300c3ee417da08d3032d819740cb2019d0828805fc03c104698009807940cd200250330804a40abe0015027f843140cc601a900138194c0da21061071983ea40e96035f03228195c0c86064b03d5818740c020531029583c2c1f5a061b06a28197c038201e700cc8099c03ff0c1b012d4009603ca10c503318009c0ca61061071981aec00260fa9000a80d7c227e0645032b8190c0c9607ab04f382d7c0c8202d1082c811640049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52d07d68352c05e2025f0364838c2021b001508628198c0c8a065703218192c0f5607470183830d41faa105c804bc19140cae0643032581eac218a00150009800940cca11510719807a40d7e08370331834bc0cbe0027022f8088c0432021701af8198405a20507004b80704021a065303a380c1c05de02c703708395c18ca013180d98288a021b) (ReplayFast.packedGroup 1 0x4bc196c01be01a100ca8025c02fe07cb00e0819ac034e01ab027f81974084a010d032982b9c151606d10737802b41b02))))
def a7 : List (Nat × Nat) := [(18,0x1e20e805a0264122034), (19,0x5c41f20e006a82dc16809904402000fa0500268124068020), (75,0x5f02c01480a003e41d00e006c03541840b805b82d0144099049024411408804001f40d8068030814009804901a00c0052020), (130,0x5002500f906b83541800b705a026411008003e81a00c204101a00c0040008), (148,0x10007e83e41d80e005a020009a04902080e006803000c804401c008), (152,0xf606b835418c096030817c0ac04f), (255,0xbe04001f80f1074034016008003e81d00b803c), (410,0x1f20f705b82d00ac034), (549,0xb004001fa0f907403801700b404001600a004f0268124068020), (564,0x10007c83a016e0b404c81e00ac034), (625,0x10007883a01a00b405801c0098034), (628,0x554062029012808c0450220014004), (661,0x8003e41ec0e805c01f40f0075), (699,0x2000f107402d01220700308144092034), (781,0x97044015c06e02800f806002f010004401c008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6f067a40d1e1c66064f035b81994002601ef08628198c0c8a09e705af8190c0c820f0f01838398c0ca60237014b8273c01b20153852581fe40cd2092d04a6404fe0cca0013025b838cc03d6066700f7843140cc60645032b8190c0c9607ab04f382d7c0c82013f00a68054c0cba002f05f68194c1e1e02fd087681aec131a023708378193c212e00d90525834ac0cd2092d07f0407ae002610c50331807ac02a2014d033280ba60966065880f5c004c002a113f08628198c0c8a065703218192c0f560e3304f382d7c0c82065b037f810d403d6066506a981d2c1f3e04b3025a813040ef60be1027280afc005e065906a483c3c0ca60e5f00888050c1c3e06bb032e830bc10ea04cb087482f8c081e066b07f08193c080203ff07a3801940dd60eb9005682e04153e112100e2407ae0cb606ff000a80d7c0026113f08628198c0c8a065703218192c0f560e33080381afc22a201eb08ac8055c028e03e10329819640cba064f08308118c097204a3025682e640cd604ff001380d1c074603a7037080b3413d602e9017e8393a068f0e3308ac8194c0cb6043508628198c02ae06ff01f08051c0cba015d032c8118c0c96064303228195c002a035f076c8004c094604ad089f845440c9e06bf00f58401c20c20b99033580c240cd20377029c802940baa05ef025c813fc004e059902d2817ac0f560aa306178257414ee08cf01a382ab4226e0731039580bf421e10347832d810d4218a066300ab819640c8a065703218192c0f560147032e8226c0cc20aa306178153c0cbe08b702e780f9c077e05c102df816bc0bd21159089f845440ca606ff01f08193c1c6606bf0009807ac200e106105cc819ac0be205d302ce822ac0b5205cb00ae816340b8605bd02ee817d40bc605cd02e4816d4002a058902ed8161c0b5a02a9020883b140816104902f08175c0b8e073704548231c18b202d90164820240b2e035301aa816440bda0fed03c080d1c0b6e05e504534153e218a066300a38197402ae065900ae819140cae0643032581eac12de10490877414e60ca6064b0321819140cae001501af8196c0dfe0659076c8118c002604a30256844fc22a2064f071981afc03d6100708628198c20c20b99033580c240cd206d1036c813fc097207ab04f382d7c0c820a8b010b8075401b200db01308083409be025d028a8226c154606610617821d422220a77003283e340cbe08cf034f805ec0a72008d00e283fb4035a054e828ac004c002a0645032b8190c0c9607ab071980f34074e06e101528443a06ef0659032d81bfc218a066303228195c0c86064b03d583ae403320e4d06a140c2609fe08db02ac81ee40a5e038d0074c39440f7d002783358194c20c2064504f382d7c0cae0643032581904137a00ad04e780364151607f9033483fb4004b08db02ac81ee2002710c503318195c0c8a064303258004c004a066500138055c028e0151073d81962004f00250332800540026035f08628198c0c8a065703218192c0f560e330013819641db20463078880c240cc20515032e825ec18fa0845032f8196c01d2037700d4819ac163e0653029ac02b41fe90377829a819a4218a066303258009c0cb2064303228195c0f560515032e825ec0cbe001304228196c032e04630477830bc0df60429063e83c440612066100c183b64004a066508a8838cc0d7e001501af80ddc03920d3503358076403ea0b9b047d414d60c82064303228279c16be0657032581eac004e065900098118c0a2a065d0477821d406120661021480f8c01f60f110014821140cb6097b032f843140cc60183076c800940cca1151000a80d7c03da0d810830813fc0a1607a503358077603ba0ee6828ac004c004e06590788843140cc6030903308060c08c60ed900128199422a20e33035f8005406be01a701bb819ac0a2a066900f68360420c200ad0285807041a6e01d5013e81abc144200cd07f681d1c060e0a88828ac00940cca0e330862800540026035f035f84544004e0659076c8118c1e220663018481984030601a701bb819ac03e60645032b8190c0c9607ab036c834d403b606a5032f40dde0cc604ff058f836040ca60669083081b44015a084304cb40c2600260027032c83c4408c60ed900128199422a20e33035f8005406be10c50331819140cae0643032581eac0a0e0df906c08196c0cd206db00ce836740cba01db033582c7c0ca610610368802b412b60f0480edc216c008e0d308013c00940cca1151071981afc002a001301af843140cc60645032b8190c0c9607ab04f382d7c0c820e5f00f48009c061210610329807b40e8e09670334820dc043201db002b800d40072037707c083ccc20ba0f550314819840c5a0d9704798116417fa0eed04fe80a840cd604e1828381f5a06ef002700ed800e4218a0663002b800940cca0e3300f481afc22a200130830807b40cd20837010e8084c0ca6074701848397c002a035f03228195c0c86064b03d58279c16be0641076c8118c0c5608e7058f82d5c0f160eab032e409b61b560d4e80edc00940cca0e3300f481afc22a2001308628198c004e106100f6819a4106e0219032981d1c0612001503228195c0c86064b03d583c4420b210fa8013c00940cca0e3300f48397c22a206bf000a8004c06be10c50331819140cae0643032581eac004e066900f68037c03b6066101688141c08b20d8107378062c04be0b4d0562807040c5a063b082c8113405e2063907ee8042204bf063304f4407b60ca601e583a382d3a03b710c50331805fc004e06690012819941c6601e9072f845440d7e0013000a8037c191e065d00868086403ae011b086b8081c0f9601c10357819ac035a04ff026f82e141366037700674043602fe0e5f03228279c16be064103f9827c420060d4f032f8038401ce0ab1032d4037e1cbe0665071983c4c1e210097822f813c40a6900278012819941c6601e908a881afc002a001301af843140cc60645032b8190c0c9607ab036c820dc1a5e0217010c8088c04d2065f022f8009c012d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x652800dc1994027e065b03bd81bfc002604b7021f81d2c1c6601eb0333807bc218a066303228195c0c86064b03d58279c16be0641032781adc068e009b04198447c174e001b061780e9c1de20c27062b8103c08160661075c8285c12760181014c8197c07c2066b05f3806a419ee01c502b8807441cd103e1833281d2c0cce0b3d04968194c0cd2) (ReplayFast.packedGroup 1 0x6e0c8a065703218192c0f560e33000d83344161202ab040780c1c05fa02f1061783a1c20da))))
def a8 : List (Nat × Nat) := [(9,0xe805a0264122034), (13,0x3e01e20e0068033c19a0c905b82d016009904882300e00610288130090034), (18,0x3fc1fa0f907b03981c80cf06102f814407e), (19,0xf907b03981c80cf06002d015008003f01a00c203401800bc052019), (75,0x8003f41f20f60740354170099), (111,0x3e41e00e806482d01320800308124082034), (116,0x7e83e41ea0e606e034019e0cd061028811804c), (134,0xa403f419e0c805a02440d006102b8140092034), (159,0x6482d0132091038014409a034), (169,0x5001e20cf06002d015c09104001e40e004101c00d0060020), (237,0x3c01c007f03881b00c205c028013c060019), (238,0x16106b01fc0ec06102c015c08c016), (242,0x1fa0f90608264122040), (245,0x1f20b404c82440a2034), (246,0x3f41f20b404c8244080034), (303,0xf906c030413209604882200f2041), (310,0x155029c0ce03f81c40c2050027809c014004), (372,0x1f20f107482d0090034), (388,0x3fc1fa0f907303901b00d006783341840b805b828812408c04501f80f004c), (443,0x36019e0b404c82440fa05d0260120068010), (496,0xff07c033c19a0b404881c00d005802a80d0060020), (624,0xfe07c83801b00d7067031816e09e04b01fc0ac04f), (650,0x12806783341920c505a02a013209103400e0068030), (666,0x3801980c003881840aa04d0220104052019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x607010982144143e115500338389a011b06530333838cc1b3e064504f382d7c0c860641025b8284c139e08cd0335402260df6001307198367c003610c50331819140cae0643032581eac13ce0b5f032080224057e0e87034482b24041e007f0847812dc139d0089837d8004c1c660d9f000d843140cc60645032b8190c0c9607ab039581d2c0e8e091d03328194c169a0e91032f401de0c82064303228279c16be0875071980194185e06fb00098367c003610c503318195c0c9607ab0259812e40cca0ad900468084c042e1061003b83d2c0d4e02bf03a38033200f7064103218191413ce0b5f043a838cc00ca0429061781bec00260d9f000d80054227e10c503318195c0c9607ab0668801ec0cce035f0259812e40cca008d083080224044601d305a6826b42172074702bd402360cca001b03228195c0c86064b03d5838cc13ce0b5f03208194c03da0747033480afc106e0e8707e34022608c60c2f01d3810a40df6001b000a843140cc60089032f837740f36066101688141c077209028044c004c09660665025c830bc0df60e3306cf8006c218a066303228195c0c86064b03d5824742222072b010983a8c040d007b861780e9c085206fb0009838cc1b3e001b000a843140cc60645032b8190c0c9607ab003d8117413c2096f048e80b1c2222072b045280744057e0da700c7817f420f201be803dc19140cae0643032581eac19a2064104f382d7c10ea0e330032810a400260d9f000a844fc218a0663032f801ec049a024b01218091400ee06ab034f802340112008f03358036c20c2065303a38284c1d3900db88628198c0cbe0187076c8004c1c660d9f000d823ac07c20f910103401ee218a066300c383b640c8a065703218192c0f560cd1061780e9c0c8209e705af821d41c660065021481bec00260d9f000d844fc0472023b067b835c400ce01bf01118074403a60077035581a7c011a00890137819ac07c210070103401de185e06fb03208190c0c8a09e705af821d40cae064b03d5838cc1f1a007b03a2832dc057d0067800a843140cc60645032b8190c0c9607ab08308194c0e8e035906c88369c1c0d001b800980054227e10c50331819140cae0643032581eac1c6601eb0333807bc00361007035f8454422b2015700ae8051c02a2015f0329819640cba065b0830839bc0dfe080f032782e640cd6006706d2844dc1b120931045481cac054a097706178197c074e0ef104e88061c11360c570824831641892040d020780b7c0cc2038d04d98232c173e09008033c19140cae0643032581eac218a0663000d80574028e065d00af805440cb606ff04078193c03d6066708ac8194c1cde106100ab8196422a20e33035f8401c002601ef032a8192405fa02f100338084c01b202430525803340ff206690367802e418e2087b042f821c410c6086d04328219c0cde0671003b830bc074e0db908278197a00ef0655032b8192c05e20649000d845640ca60645032181eac218a066300ae8051c0cba015f00a88196c0dfe080f03278454420c201eb0333839bc00ce00d903fc802e405fa0e33035f803340d9e0c71043d8217c10e2086304368219410ce066f0338804440486021300ab81964200e001300f780054059a03bd047c824ec174a065f01ec8413a00cf0645032b8190c0c9607ab08628198c0036015d00a38197402be0151032d81bfc101e064f00f58199c22b2065307378418402ae065908a8838cc0d7e001300f78005413ce0b5f03208036c019a06a7008883e3400ee0875003380b3411f1011188628198c0036015f00a88196c0c860e33035f807ac0cce11590329839bc20c20a4b033481dfc05e20147032e80bf40c8a06ff05f88195c0c9607ab00ae8203c0c9e115103fc802d41fda00cd03598055c0cb20013000a81d1406520e0f039f830bc0e420110806dc195c0caa02f103248192c05fa0c73042e821bc10c2086b0415819b400361159089f845440ca610c50331841840c8a064303d580574028e065d00af805440cb606ff0407838cc0d7e001300f58199c03de1007032782e640cd60e6f00ab81964002a09e705af81904048e00db00a18383c027e0c2f043a829dc074e0065044d802340cc2069f04a7823c41f1a0ae9055d804440cbe02db01c3833dc14120d4280a1c091c03aa021703228195c0c86064b03d5843140cc6001b00ae8051c0cba015f00a88196c0dfe080f0327807ac0cce11590329839bc20c20157032c845441c6606bf08038004c03de073103a28145411360c570200819841d7203ef00c0807140346086903388413c0cbe045d055184442027f001b08ac8194c0c8a065703218192c0f5610c5033180574028e065d00af805440cb606ff04078193c016a0fed00f58199c1cde0157032c845441c6606bf0009807bc002a09e705af819041c1e0bd90617821d414ee03a7044d81984129e011107c6844440d32065f0463833dc05b6077f0824404460656032705b082aec05b20990800dc38cc002601eb0333807bc227e10c50331819140cae0643032581eac13ce0b5f0320819940e96001b032c8397c213a015900888050c029a0f0f01838398c0cba065b0329838740d76112d014b821d40c9e0065009a8036401b609cf003d8330c0d3e065f004680f841299013583298054c0cc9001b8332810fc0e960e330009807ac0cce01ef08628198c0c8a065703218192c0f5609e705af81904096e013f032d81bfc0ef6001b072f80f6c213a015900a1810041e1e0307017e80bc41cc60be1032e81034081e0653015581aec052e064f04e7803640ff200bb07ef4006e027e065b037f81994002604b7021f81d2c1c6601eb0333807bc227e10c50331819140cae0643032581eac13ce0b5f03208006c0cba013500a4800bc057e0be1032983c3c05fa02f1073181aec052e098d011b8299405c6106f03278343c139e06df065f81bdc03a200d90121824ec07ce01c50066808e40cbe03a90356805ac1519001b809f8196c0dfe0665021f81d2c03d6001508628006c0cc5) (ReplayFast.packedGroup 2 0x7783218190421f2066503a5812cc013604b703338273c053202970147802540ca609db03344019e08520c2f037d819040c86064504f382d7c10ea001307198367c00360015089f843140cc60657032581eac00ca007b032d801dc0cce008908308194c0e8e035908a080afc1b4e02ab0743823040cc20181004681994211e))
def a9 : List (Nat × Nat) := [(13,0xb404c82440a2034), (51,0x6783241680a004c824410c08001c00d006002f), (59,0x2aa03a41920b4057028013209104081a00c203801a00bc05200e), (68,0x3401920b4050026412208504001e409a03801a00c005e020), (154,0x14006783001680ae04882000f207001c00d0060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23b011c8364419ed004f83338198c06c20e6f0027402260cce0e33004d8198c21960f350737802bc009f06530460829a41cfa008c8024c19140cae0643032581eac1c6606bd035b83d6200770015003380b341c660cab00098367c003610c50331819140cae0643032581eac13ce0b5f03208401c0d7e115100448194c0e8e0359008882b4c11ce065b032e82b6404260219011180934029a02e704de8012400760f3500a4812e40dee066704768063c17ee02cf0335400ee1c6600af001d844240ccd004983228195c0c86064b03d58005400ce02cd00448194c06b210c5000d845440e8e011105698196c11ce065d0009838cc1b3e0663035f8401c15b2022300a680b9c043606db065f81a2c1a5202130655844fc0092004f001c8052402a7021508a580a840546064f071881a6c010f089703628021a029b0663022e8115c1e4d0111800a802240ca6035903a3845441c6606bf08038019c059a001306cf8006c227e10c50331819140cae0643032581eac022200570460827ac11760a690176819840cce03dd01ea8197c1c9e08f70273836340dfa060701d082cd41b22114101bc80a941be6065c8088c019c197e06850743802240ca61151071981afc200e001306cf8006c227e10c50331819140cae0643032581eac228a0019032d8083c2266114b086b402261c6606bf00098367c003610c503318418401120667073780444029a0153030183d2a02a7001500a680d640e8e011101268088c042600890333839bc218a06630830845441c6606bf08038019c059a001306cf8006c0c8a065703218192c0f56014905698239c0546065b032e815a42096066901b980b9a029b0111011180874042e02130107802240cce0e6f08628198c20c21151071981afc200e006700098367c00360015089f819140cae0643032581eac019a07f9035681b2c0d9e0f0700a480a94229602a10151819740c9e00db005c8198421a20e3080a4c367c0f6203d104798443a0223008903338401c00ce001307198367c0036113f08628198c0c8a065703218192c0f56108f086b8196c22960431089981f0c0f61008988628198c20c21151071981afc200e0015003380b341956001306cf8006c0c8a065703218192c0f5609e705af8190408c604b904f5827bc137a0ac105628084c1e5500678009838cc1b3e001b000a844fc218a066303228195c0c86064b03d58279c16be0641043a8019c0cba008903338118c096604b90251812b40cca06bf08a8804440ca61061009f81984034e00f50622819ac029204ff011180754135a10d70103819a403f606af02ac8236c1e060dd480a4c198c0cae064503218192c0382079b00c18050e1f5a065e809fc1afc05a2105904f7826f4158901118009802240cce04b303328454409720463000a80d7c00ce065d061781bec0c82064303228279c16be087507198367c0036113f08628198c0cae064b03d581d1c02221061009f830d40cd60c45084d819ec01ea06830109819840f1602d104f7404fe1c660665035f8198c0e660751048e819a40cbe083700cc82bf4044607e30703404460e8e001300448199c0966066508a8838cc0d7e0463000a80d7c00ce065d061781bec0c82064303228279c16be087506cf8006c227e10c503318195c0c9607ab00f6819a40db20837010a8088c022206b30399824740cbe019904da82e240cc20d4b082c8310403b6066a8088c38cc0d7e0a0d01d08193c06f2006506304022600ce065d061781bec0c82064303228279c16be0875000d80054227e10c503318195c0c9607ab0719802240cca06bf08a8804440ca6074701ac804fc141a03a103278181c06f2006500fc82f5c1d39013f8719819940d7e073302738453a022300890332845441c6606bf076c8019c0cba0c2f037d8004c1b3e001b000a843140cc60645032b8190c0c9607ab04f382d7c0c82106107378036c0cc202d1022b8044406ba0359056282d3416d609bd0334801ec05d6065f03758061c15f201bf06b98196a0223001307198367c00ce065d076c8022401b60661022b8005405a20e6f08628198c20c2066508a881afc185e001b089f819140cae0643032581eac13ce0b5f0320827dc05de09bd00c7817ec059202c706ca8197c158a0af903a3835d201b70e6f08628198c20c2066508a8838cc0d7e001b047682d340e8e04c28044c3b6400ce065d061781bec0c82064303228279c16be08750009838cc1b3e001b000a843140cc60657032581eac0136083301f5812dc0d7a00db0830839bc052e107b032780194011209cf032d8074400fe0ebb05398450c0cc2035902fc827da01b70e33061781bec0c8a065703218192c0f560833035e8004c096e03eb004d81d2c00ce065d03208279c16be087506cf8006c002a10c503318194c06b20e7d0509823a40cd6066900d78036c1b4e00af07b88073403a20ab307c64036e0ca603590331839f41db208c1003d802360cc2008d032f4019e0026001508628198c00ce0361006d843e40cca074b02598199c052e0e7d03294036e002a006701b0838cc0c8a065703218192c0f560c2f037d810a4179e064f035b8190413ce0b5f043a8019400260d9f000d843140cc600db039581d2c0e8e091d03328194c0cbe10610737802b416de06670460819ac08c604a302568198402f60c07057c819a40612065a806dc005400ce036103208190c0c8a09e705af821d41c660657032581eac185e06fb021482f3c0c9e006500098367c0036113f086280afc1d0e008f03338118c096604b9006d802b413de08c104d480b4c0cc2109f0078803ee01f603e6806dc19941c66064f035b8006c002a113f0329807b40cd206d906e7807d4012b0c3303354023e06c20e33032781adc0cc60ed90737802bc0ca608c10330801ec0cbe008d03328139c224a0d8c8046c194c0cc608e905098237a00f7045d07a44019e1c660645032b8190c0c9607ab061781bec08520bcf032781adc00ce007783278004c1c660d9f089f843140cc6064504f382d7c00ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d003bc01dc052e074c8046c19140cae0643032581eac218a0015000d8004c1c660d9f003380b340076066503a5812cc009e0cab025b80fac0092008901218036403a206670250812ac0136066300468194c20c2107b009a8292c019a07f9032e819a40d66094d04768156c17a20661077083682011b066701ac822ec12c608c106a28197c0cc2) (ReplayFast.packedGroup 1 0xef04b303338013c015e10c5003b8198a009f0013001d819940966066703a58005400ce02cd07198367c003610c50331819140cae0643032581eac009e))))
def a10 : List (Nat × Nat) := [(29,0x3241680a004c82440e2034), (36,0x3401680a004c8244068031), (39,0x3241680a004c8244068018), (51,0x3241680a004c824410c034), (59,0x1e20e906482d01400990488204068029), (61,0x6a832416e0a004c822010a018), (67,0xb884b815c06e03600ec06002f015009001c00c), (68,0x2500f807883801920b705a02c01500a004c825811006802800d0060024), (71,0x1c00c905b82d01600ae050026411008504001e40d005001c80d004c011), (74,0xf906082dc1680a004c81f8080034), (109,0x3e01e00b404c82440f206802b813c082034), (125,0xd8068032418808802b812008e007), (159,0x2aa03e41e00d806b830016e0a8050026411408804001c40d005002080a404000a), (161,0xf906102dc1680a2050026412408a0440150068018), (169,0x5c4168091047821c0e206c02d00d006002400f007001c00c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113f03228195c0c86064b03d58279c16be0641033281afc0112003502fd8186401360227036f81bec1b06065e801ac01241c660013001d843140cc6065900c58008c01120327033281afc0ca6074700f88397c00360015089f819140cae0643032581eac00ce009d0312800d41b2a0cbf0166837040cb60c65037f8358c18160a8308a581bdc0542060704d28456c143e0219007582e7c1f7a066107bb8197c08a607d70335402760cca0015032980d64218a0663001d819640316001b03228195c0c86064b03d5838cc013606df06fe8416c1b2d009b8719819940d7e065303a3843140cc6003b032c8062c002601f1072f8006c002a113f03228195c0c86064b03d58279c16be06410370821dc12c6065f01138038c0c0e07bd07bc4019e1c6606bf03318149c0c5a103f082340126007610c50331819640316002300448019c009100898719819940d7e0013032c807c41cbe001b08628198c0c8a09e705af8190416560f5500f68362a00cf0e33033281afc002a065301ac81d1c0026003b032c807c41cbe001b089f843140cc60645032b8190c0c9607ab04f382d7c0c8205fb05d6818641f0202270822401261c6600130193819940d7e0023032981d1c218a0663001d81964031601f1072f8006c002a113f03228195c0c86064b03d5801240dc202cd00338197c12c6031f0316818940c0e0a1f010382e7c0432022307bb8042420ba01c10335818a400fb0e5b03304019e1c660665035f800540ca6035903a3843140cc6003b032c8062c002601f1072f8006c0c8a065703218192c0f560d5d02738196c07420e590605401261c6600130194819940d7e001501ac81d1c0076065900f88006c218a066303228195c0c86064b03d581bec1bfa09f9062e8211c0cbe0d6f032e8301c207606688011c43140cc6003b032c8062c00260e3300f88397c00360015089f819140cae0643032581eac0d76106100118199400920b2b03a280cac00ce02cd07c080b4405960c2f00eb82eb40cc20fdd06fe801f40cbd00678009838cc0076065900f88008c00920b2b019581994218a0663083081aec03160e5f000d819140cae0643032581eac00ce0a6901768197c1aba0c07032d819a40dfe008903018187c0ad20a8306ca4022600760659072f843140cc60e33035d8004c03e200230332835740cb606ff00c58418400360c07002482cac227e0b4d05bd8159c037e064f00b5805a41b2a0f7905d682a0a00cf003b0009838cc0cb201f10011801241656066508628198c20c206bb00c58397c0036113f03228195c0c86064b03d58279c16be064102fd8189c169a0b7b00df8019c185e0d9706fe805ac0cbd0067801d8004c1c66065900f882cac0c4e064103228279c16be10c50331844fc0d76001b03328397c0bf6032b03a2841840316065703218192c0f560cbf08218196c1816114b01508449a009300230332843140cc61061071981aec0026003b032c807c41cbe001b000a844fc0c8a065703218192c0f56035f02938012405ce025f031682b12009306650331841841c6606bb032c8062c1cbe064504f382d7c0c860641016683e0405a202cb043a82eb422a60fdd0330801940c66105503274008e218a06630830800ec0cb2018b0009838cc03e20e5f000d800540c8a065703218192c0f5600490291812d400460f8101688421c0cc20bed0027c323c0cb900238011830bc002604b502938005406be0e33001d8196403e2001b08628198c0c8a065703218192c0f560641017380bbc04be05ff01638423417da0fea8011c004c096a0527000a80d7c1c6606bb001d8196403e20e5f03228195c0c86064b03d58279c0dbe0cbf065580b34104e10b70177817fc00460fb905558196a00930015002780b340091004f801d81964225a064f08628198c031600130719807c41cbe001b000a844fc0c8a065703218192c0f5609e705af81904185e087500328013c0cba0bed00448180c00ce07f504e7402260df60645032b8190c0c9607ab03a5810b4058602a905f68401c218a06630830838cc0d76003b032c8062c002601f1072f8006c026a1065006a8361200cf0e3303208190c0c8a09e705af821d400ca0c2f08628198c20c20013001d8196403e20e5f000d80054227e0657032581eac06b2060302fc8273c047a01d1008b8197c037e0169053a4013e1c66064103218191413ce0b5f043a801940cc61061035d8196403160e5f00768019c0212023b00eb8045c0236088d00e0839c41eea009d00d7839140cd50049801d81964225a064f071981aec218a066300c58004c03e2001b03228279c16be065703218192c0c820cbf00248197400ce023b011c8013c1bc60089008a8418c1c360fc48044c004c1c66065900f88397c0036001508628198c0c8a09e705af8190c0c820fb504f28197c0cb606ff07244019e0cb20e5f03228279c16be065703218192c0c8202490710827941f89004f832c8006c00260e3300f88397c218a066300c584184191e0661065f844b40c9e06bb000a808ec04720b9f06f18019c038201b30027819a415160c87008d801de1bd60a228027c1de4009d00678719832ac218a0663083081aec0026065900f88397c0036001500e88075403ae1083048281fe406560fed05164013e197e06630830838cc0d7601f1072f806fc03820eb9012c806bc0cd608af07b48046c1bd602ce8024c38cc0d76003b0152810b421c9003b800d8004c002a10c50331819140cae0643032581eac1c660d9f0033832ac059a003b033281d2c0966009b01f5812ac096e066700248022403a200d901218013c015e018f003b808e41bc601110830841ec037e0eb9077d819a40ef20f6905d1822bc0ae2094d069540446002a0013001d819940966066703228195c0c86064b03d58431400360e3306cf8019c195602cd03a5812dc07d6004900448090c009e00af03318063c00ee023b05cf808e403a20653050980d640cd608e90451819a40cc20efb064380f04011b0e5b00e4401de1c660013001d801dc0cc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1007072f8006c0c8a065703218192c0f5609e705af819040092065f088d80664194a02b9015981dec079e065d05d3830bc10ea00670291812d41ebe04e48033c06640316099b010f83f4200930659072f8195c0c8a06430325829a41a720fad07c081984049208a2801ac008c0ca6074708628198c0076065900c58004c1c6601f1072f8006c002a) (ReplayFast.packedGroup 1 0x49801a843140cc6003b032c8062c002a002303298284c0cd6001300f881d1c06b208e903348445c0d7a))))
def a11 : List (Nat × Nat) := [(17,0xb4050026412208003c8104070034), (26,0xf005a028013209104001e4070034), (29,0x1920b40500264122034), (36,0x1680a004c824410007901c00d0052018), (39,0x1c00ce06402d010006803081600ae05002480d0040008), (51,0x1f80f807603801a80d006683201700a004c824411808804282000fa07903401840aa04900c0044010007), (59,0x2900f607483781ae0d504b01a00b0056028013c092005), (62,0x1ec0d506302d012c07f030817c0ac034), (68,0x1e00c805a02a013209102c0100070034), (70,0x16007b03801ae0d5063025810007f03081700b0050), (77,0x3c01680a004c824410808003c8100068018), (78,0xf807802d01520a004c824410007902000d0030010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64503218192c22a20297014f80a34052a06650333819ac0cd204a9027f81e8c006e0661022c82a0409da08c5001cc15540aae038704aa400de00260e3308a8819941eba001b001180c1c0ca610c5033180a5c0cce04b3032c80054052a066901af80a340cd60b51032f806141cbe092d032e83ed4027a074b0787844fc03ce0beb001ac352421bd0023800d8004c002a113f08628198c0c8a065703218192c0f560e3304f382d7c0c82003b032c8397c03e20023001a841841cde00ad033383eb420b2065f033080614200601d7009e82aa40cd20037087c80a7c051a0665033581d2c03ce07790272824b41a920beb032e400de003610c5001a8192c0c860645032b800540f56002307378199c1c6600ad07d68197c0cc6003b032c841840c8209e705af80614002601f1072f841640cc2100300eb82aa40cd20361064781f2c037e0d27032e819ac1d72065b0212815640dfe0ddd03b282b74135206ed06b481bac0a3a02ed046c8200a006b0015001180d8400260e33001d8196403e2001b089f843140cc60645032b8190c0c9607ab032981d1c006a00370334807b411d20751033382cac141a00af030c80272006f0035032981d1c002a002301b08004c1c66003b032c807c40072066b001b807b411d206670595802bc0c12009c801cc00d40ca60747000a8008c06c200130719800ec0cb201f1072f8006c218a066305038284c166a056303328199c0d7e00af05c78139c0136021907ec8197a006f0035001d819640ca6096703a380054004603610009838cc03e2001b089f843140cc60645032b8190c0c9607ab001b819940d7e09ad010c8088c20ba066100248116420b211390057800e4154a0e5d07bf8197a00930e33033281afc0ca6036103318199c185200af0273801240cbd0037801a800ec0cb2065304b381d1c002a002301b08004c1c6601f1072f8006c227e10c50331819140cae0643032581eac13ce0b5f03208445c0d7a00370333802bc0092065f088d80664194a02b9015980f3c0ef6065d0152830bc00ce08748024c19641cbe064504f382d7c0cae064303258190412c60a69069c830bc10ea023d016983e040cc2068300bc808ac1dcd0037871981af4006a003b032c8194c12ce0747000a8008c06c2001b0009844fc218a0645032b8190c0c9607ab02608213413e61019039d81ccc0e72085701ba81c2c00920fad001c800dc01c6065b0344840d4039a0f068071c004c1c66065900f88397c00360645032b8190c0c9607ab04f382d7c0c8204330233828040bfa03fd0370821dc076a0cab034282b2a0093065304268215c0e72073b001a800ec0cb20967000a8008c06c200130719807c41cbe10c50331819140cae0643032581eac0cbe0049088d80664194a0661015c80b4408b2105901778314c0bfa0fce801ac194c0e8e0015001180d84218a0663087c81994142600e28011c0054218a06630011843e40cca074b001a8194c142603590071c19ac11d202830334400d6004610f903328004c1c66003b032c807c41cbe001b000a843140cc60645032b8190c0c9607ab04f382d7c0c8206bb014b80a7c051a02950333819ac0cd2035f025a8127c095204ff05a881de4125a08db032f81974030a0fb5008b8421c1eae0f3504e783ee410ee0cbf034c8193c13860d69071b80a9c099a038b05d04008e00260e33001d8196403e20e5f000d80054218a066303228195c0c86064b03d58279c16be064100118199c06be0035082c83eb40cc2065f00bf8400c03ae011b002481aec20c201bf03e88323c0f960d27075c819a40cba066b032d83da40ab206ff03bf81f840a7e0add004ac14741351004983208191413ce0b5f08628198c0076065900bf8004c1c6601f1000d8397c200601d7000a8194c03da066903f4806a401290035800a8008c0cce035f0009838cc0076065900f88397c003610c50331819140cae0643032581eac031a004903a2812d4064e0625033281afc006a065300f6819a4135a021907c08042420ba062903308141c08b2097901aa8113c06de0623006ac1e1c1ab1003587198008c0cce00130024812d40cca06bf03a2800d4218a0663001d81964031a01f1072f8006c0c8a065703218192c0f5609e708308189c169a01c1006a8435c195a0207032d81abc1aca00cd032e8046c192500d58024838cc0c4e10c5033184184002a0625000980c9c0e8a0023033380d7c0076065900f88006c0c8a065703218192c0f560217010c81fe420ba0fed07f440126006a10c50331800ec0cb2018d00118004c1c6601f1072f8006c002a0645032b8190c0c9607ab04f382d7c0c820049035d841841eaa00e300df803540cbe00eb0334806740cb60fb904d68199201d70667022f8198c20c2035f07198191413ce0b5f03218190416a204f1033581f2c0cc20a81080b815bc027e0664806ac00ec1c660049035d8038c0c82064504f382d7c218a0663032c806340036001300f88397c1eaa0ff30830800d4002a0023033380d7c0cae0643032581e94103e065b033483ee41ed2066508798081c0e8e0089835782bd20093003508628198c0076065900c68008c0cce00130719807c4002a065300f68022404c60668801ac43140cc6003b032c8063400460667000d838cc0d7a05f7002b8038c037e0eb90024807b4006a0ff9033440126218a0663002b838cc0036001300f881af40bee0f9700c68397c0c8a09e705af8195c0c86064b0320817e41e9e10a3075882a2c105a106703a5813040cd206b306d0400d6218a0663000d800ec1c6606bd0071806fc002a0023033380d7c0026065900f88397c03da00890334813042042108708338408a004700130719800ec0cb201f1000d80054218a066303228195c0c86064b03d58062c0046065303a380d64006a0a130474819ac0cd21117035e801240bee05ff002b803540cbe00e300e082eac13ae01af03308319405a204530653830ba01c7001307198196403e2001b00e88075c222500d583318015c1f26081e8024c01241c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b07378423420ca1112804dc35241c660653035d8198c0cae064b053081fbc0cbe04ed03df80614118a07b50262819ac1c1a064e8024c004c096606590260838cc1eba001501af800dc00460307032981aec05e210c5033183c3c0036042d0219844ac0cba065b05308440c030a065e801bc008c060e0653017880bf40026001508628198c0cae) (ReplayFast.packedGroup 0 0x126227e074b080383d74096a049f0254813040966065900248437c0136))))
def a12 : List (Nat × Nat) := [(17,0xb40500264122034), (26,0x3f41f20f106802c00e006f), (27,0xb404c8244102034), (28,0x8003fc1f40f6077035c16e09e04e024811407e), (36,0xfd07c83d81e20e907003601800b805a027813209104001840a004101a00c0052020), (68,0x14007e83e41780b8058028010006d02080e0060020), (74,0xf907a83a418a0b8050026410a018), (106,0xd305d02d0166032)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3ff01d980ed40ee206e10495840a409de03c903f784234021500ef832c8198408b205070168803bc01f2044e8083c19641cbe0013071983d740cd2002301838194c0d7602f1017e843140cc60f0f000d819140cae0643032581eac0cbe01850554829ac03ae00ad07de82b94020e0ce1032e8196c01ca06fb0088c1dec189100f9872f811640a0e035f03298198c01f2083500df82a7c0316044703f7403be0cb20e5f0330811640a0e035f01688194c0cc60e3300778197c01f2083500df8070c153e018b03f78111c08a203cb00d98197201f30e33032981aec03a201d50082403be0cb20e5f033182aa403ae0a5507de80f1c0cb900bd801180c1c0ca60039033481b440cc20459000a8141c05a20037071981aec218a066307878006c00260645032b8190c0c9607ab03328355417220ae3010c8088c1cc600b305c48070c1a960a81005e8121c0afa044d05bc804fc0cb20aa9032f402f60cca002301838194c218a06630787800e40cd2001b0009838cc1aaa0df5035d82e4404d206d90368800dc0cc200b3012e81b24044601c3057180294002a035f07f6825e40ed60507016880d5c0c8a065703218192c0f5600ad054f8116405e202fd04f382d7c0c82065d00d2806cc036204510226838c40f0e06f90617821d40df602c7016481bac01f20893068a81a3407a208cf032d81dd4131500b3800a819140cae0643032581eac1c66002301838194c218a0663000d8004c1aaa06bb07878199415c600ad054f82e44042e0213022c800dc13ce0b5f0320806740332065b032f80414058e09e3037082b5c0cb1009d833183bf4017a00b3004dc0654009301a10718400e60cc20459000a8141c06be02d1001b8008c05e202fd08628198c1e1e001b0009844fc1c66064504f382d7c0c8606410024819941aaa009b001c803bc1db20111032e82ebc188a065f08b480272022300ef000a8008c05fa02f103308026c0072001307198141c08b2004906aa8199405a2003701838194c0d7610c5033183c3c0036113f03228195c0c86064b03d580ee4089a01b5024081c2c029a0b6700fa82e64015a09a500fe82a7c04460c2f016381e6c0cbd00ef800a8008c05fa02f103308026c0072001307198141c08b2004906aa8199405a2003701838194c0d7610c5033183c3c0036113f03228279c16be065703218192c0c820659072f803bc02220451022681da4078e03c50617821d40df601150385811040ea6044303ab8197c14a20d5d032d8109407fd0115837d819641cbe00130719835540cca001501af800dc00460307032981aec218a066307878006c227e0645032b8190c0c9607ab00a682d9c17320065005280e14227a032704bc40446218a113f000a8006c0cc60023078780bc4006e06610283811640092001307198355405fa009b001c8196401de06650168819140c8601b5024081c2c029a01f504d28086404460111008a8197a029b064f03a180aac070a096c8088c1964006e10c503318008c1e1e001b000a819140cae0643032581eac04260217010c8088c0382018d054f80b1c0dc202a5086e403be0cca0661022c8141c06be02d103318197417ee0baf06228062c0cbe00ef004ec2d440fad00398283819140c86066b02ac81e8c0071009b8009838cc0cc2001502838116400920d55033280b44006e002301788006c227e10c503318026c0ab2066b004e819640222065d03eb803bc1889011183228195c0c86064b03d5843140cc60015004e819641cbe0e33001180c1c0ca606bb001b819840a0e045900248199400260d55000d8026c0ab2066b06ec8085c04260f0f01688086404460115032f804142312051b03b380bc405fa013f0226840a41cb60405020b8105414a201c3089d83ae4185e011100a4c1bec18e9013f832c8397c078e03c50084830bc031a013d816382a7a022b0659072f819940cc2066305d781e6c14aa065d00da82d4a02230e3306aa80d7c0ca606bb032b819140c86064b0450812f40a8203270359825e401c70fed0067402760cc2001502838116400920665001b8004c1c660d55000d8026c0ab2066b06ec8088c0a36076701688008c060e0653035d80bc405fa10c5033183c3c227e065703228190c0c9604ad0450802740cbe00e30076c196c01d706ff02188433201c7066103318195c0c8a0643032581b6c015e044d0227840a41cb6075505288070c1a4a070b075c81d3c0a8100af81e180ee41afe065c804ec19940cc2066305d781e6c0cba01b503dd4026e002607670719800540a0e04590024835540cca035f0168800dc00460307032981aec05e202fd08628198c1e1e001b089f819140cae0643032581eac01360a6105408197c0ec604ed03df8228414a2077103b980274015e00e300c4805bc153e0ce1072781bec0dd606e900758196c15b2022300e1835dc0cd604d1026982e0c0c9e055307f682e4a01d70013025c8195c0c9604ed0528838cc002a0507022c801241aaa066501af800dc00460307032981aec218a066307878006c0c8a064302188100c14520401029e8197415b2073f05d78084c042e074303358442c0c9e095d01c6825e201c7065f0009838cc1aaa0665001b8008c060e0653035d80bc405fa10c5033183c3c00360645032b8190c0c9607ab057c8196c0dfe043103ef810041d7203a700df83384015a0b4c8057c197c00260e3306aa81994006e002301838194c0d7602f1017e843140cc60f0f03228195c0c86064b03d58397c07b603df00c283c4c15f20ce1032d81bec0801009d832b8192c0026076703df81dcc0ee204ed0528819140c860023017e80bc40ec608a10719835540cca003701838194c0d7610c5033183c3c00360659025e8397c030a0d5d069781d140652065b037f81cfc0e9e053d06af80ffc01ca042507bc81974043201fb086b4026e1c660d5503328194c0d760663076c839bc0a3e0b6b032c843cc031604af074b83b2c0cb50049800a80d7c006e0e33001180c1c0ca606bb0178843140cc60f0f000d801240025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x653035d839bc218a066307878292c023601d5000d82f1c0cbe02f108958004c03de003700c58399c037e0119032d400e6002a06610168800dc0046030708628198c1e1e001b0009819140cae0643032581eac1c66035f02838116400720669005e81d2c200e0f5d025a8130409660659072f8041c01de0eb900ce8196c0dfe077b02198315c09ca) (ReplayFast.packedGroup 1 0x17b01ef035d843140cc60f0f000d82f1c1496065f006c802f40cb20237025b841c4222100bd87198008c060e))))
def a13 : List (Nat × Nat) := [(28,0x1f20b404c82440ac034), (36,0xb404f01f40c205d02d00e806801e), (77,0x5a02780fa06102e80e806801e), (78,0xb0038016809e03f81f40a004f02080fc068020), (87,0x1ae0c906382d010007f03881b00d006102800d006000e), (89,0xf9078035c16809904881f40ba034), (94,0xf107483001680a104c82440fa07902080e0068029), (113,0x2800c005f82d010004101e00d0060020), (117,0x1fa0d5066832412204c), (118,0x3f41aa0c905a0244098034), (136,0xfc07883801a80cf066831013809104601840aa04c), (158,0x7c835c1aa0b704c822010a018), (164,0x1ca0d504c8244110085), (166,0x77033c1760b705a024406802e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64f01a080ad405560d1701f34039609fe066501af838cc0ca606bb032b819140c86064b037080b3419c20b51033482e441bea021307f68436c06a500e180098026407b603df025981994095a04a3076c8118c002a035f07198367c00720037001180c1c0ca606bb08628198c1e1e001b03228195c0c86064b03d581bec01c2022300ea8435c195a083701038196c0cd206b503578315c019e038d01398038e0ab2065b027f8195c0c8a0643032580c240cba01fb059c403860cc6017f076c80d7c037e0eef075c8197c16a2096f03348067418ad0099801c800dc1c66002301838194c0d7610c5033183c3c00360013000a8191413ce0b5f0321819040cb20e5f00f8805fc191e065d004c8398c0cce00e1043a827c403ae011b03e580704037e066b00d683ae409fe00e5024f8130409960ee300718154201cb064103218191413ce0b5f0070821d41c660037032c8006c002601f1072f843140cc60039001183c3c02fe0c8f032e803940556064f0032827c403ae07cb03358086401e20c2f037d802641cc6066701838194c0d7602f1000a8195c0c9607ab03328435c195a113d041b8196c198604af0252819a40cbe055906cd40396218a0663001183c3c0cb20037000d800e41cbe00130719807c40c82064303228279c16be00e1043a827c403ae07cb03358086401e20c2f037d802641cc6066700bf8323c0cba0307032981aec002a113f032b8192c0f5600e7007281994175a0cad0897844f201cb113f000a8004c218a0663001183c3c060e0037001c8026406c20e330329802941cc6066700708006c0cb20e5f00f8819040c86064504f382d7c10ea09f100bf8075c038207cb0335806fc1d7200e5064781974085a0e128073c38e400ca04dd0327403960236065903208190c0c8a09e705af821d401e20e5f07198194c0d760769068983b8c02e600cf044683fb41fcd00e187198008c01320e63033380c1c0ca600a5000a80d84006e0659000d8004c03e20e5f08628198c00720f0f00bf8323c0cba06bb03228195c0c86064b03d580b34054a00e100eb8045c023607cb00df8436c221a066b075c81da409fe0ee3007180d4a01c30037032c8006c00260e3300f88397c218a0663001c8008c1e1e017f064781974054a0015016680c1c0ca606bb0178819140cae0643032581eac021a01090334803cc11ee110d03278074401b209970536806fc15ce01ab00d08434a01330037032c8006c00260e3300f88397c218a0663001c8008c1e1e017f064781974060e0653035d80bc4002a0645032b8190c0c9607ab04f382d7c0c820fdd0086827c402120669043a803cc151602a5006c844320073003707198008c060e0653035d80bc4218a066307878006c0026001503228195c0c86064b03d58198405a200390333807bc1cde00e1033282d340132065905958397c0316032b019383f7416f601c100df8449c1ef2010900b4804b40cbe065d06b3824a40dc10099800d843140cc60023078780c1c0ca60e33035d800dc002600390333807bc1cde00e10332803bc15c60669000a8198405a202f1017e844fc0c8a065703218192c0f5600e7056281d14065604b101938129c11420099010b8435c15b207c3032d82f6422960c2f066182aec0cbe02dd00c38039201330653035d8199c1cde066500778198c15c60669032b8192c019a0f6903fc83dd40d5e0fed004c8081c06a60991012682e7c0a1a0a51011f8342c02170de302a1403be042600d9054e4039e218a0663001c8199c01de0187032f8042c0c86064504f382d7c0c820e3304f18008c060e065307378004c03de0661035d800540cae064b03d58039c08ae03c101f380ad41666110e8085c03840cca002301838194c007206670737838cc002601ef0330800dc0d7602f108628198c1e1e001b000a8191413ce0b5f032b8190c0c96064101eb80e8c075603ad032d81b8410ee0ad9036d81a2c03fa0217010d80484023a064f03fc841340daa10cf0083c02e41c6100ef83218191413ce0b5f071981904137a09e3001b803840cca002301838194c0d7610c5033183c3c0072066707378006c002601ef05a68198405e20015032b8192c0f56106500e0803940cbe00ef0335842641aee064f01d5807f40dc100ef801180c1c0ca600390333839bc1c66001300f7819840d76001508628198c0c8a065703218192c0f56050d05c182424146e00e7861782784222100e588628198c00460f0f001b803840cca0e3301838194c0d7600390333839bc0036001300f782d34037e0eb905bd80bc420ca0661022b82b8c0cd20015016880bf4227e0645032b8190c0c9607ab00b683a440cb606ff03bf810c407fa03a703708338403fa0ded01ae814540cb900e1801180c1c0ca600390333839bc218a066307198191413ce0b5f03218190401c2065f00c380394017a09e3011b402f6002604b7001180bc4218a066301838006c0ca60667071981aec20ca00bd03348401c0e960e6f00f7800dc1e1e064504f382d7c0c86064104ba8273c019a064f00ea841a415f601c101b4819aa01cb002301838006c218a0e33032981aec0cce0e6f033183c3c006e02f100c383f74017a066908958401c002601ef032c8397c225a0ae507bc83ed40cb600e5032e81bfc1ae207fb009a4038600720667005e819a41c66002301838194c0d7610c5033183c3c05e2112b07378004c03de0661001b8006c002a0645032b8190c0c9607ab04f382d7c0c8200ef072f8062c225a106507ee8193c139e04b707bc8359c0dc20877072b8038401ce08f3032d80ac41b7100ef88038008c060e0653001c8199c1cde0e330009807bc006e06bb017880bf4218a066307878006c227e0659011b812dc01de1111003f8036420ca00cd0532803e60d5a00188077c004c0cb204b7001180c1c0ca600390333839bc046e06610229802f40cd20e3300f78005405a20037035d80bc405fa10c5033183c3c0c8a06430655807f407820f35070a803641d1d00bd801180c1c0ca60e6f0719802f40025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x65d086b82ebc01c500e183208191413ce0b5f032b8190c0c9607ab08628198c002a001b001183c3c060e02fd01788004c1c66009906cf812cc08c60ed9032981aec0cca0037025c82b14015a00a50072819d41a9e00e1037d81b7c0946003905c8837d404260217011183fb40fb6065f048e83424058e03ab0517804140d32007503418019400da) (ReplayFast.packedGroup 0 0x1c7))))
def a14 : List (Nat × Nat) := [(28,0xb404c82440ac034), (76,0xc805a0264122034), (94,0xf807883241680990488160068008), (112,0x7f83e416809904881f4068008), (113,0xb803fc1fa0f907803981c80e006c034019c0be05c02dc168099048823010007803881a00c20550280130068020), (114,0xff07c83c01b00c005b82d013c09c04c822010807803401840a003601a0080030008), (119,0x4a41e00c004001c40d005002080e0060020), (124,0x88014007a030010004401c008), (131,0xb404f016808203f01d00d005e01c), (133,0x2000fd07d03b01780b403e01e40ea034)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe101068081c026e01f500fb810f40cba064f01558203c0e86073d039c81c9c0dfa0b49019e403860c86064504f382d7c0972064d0320826f4097600e08084c190c0c8a09e705af812e40c9a0641025d812cc01ce064704de819940d7e0155008282c4c01c30213007083f4a020b064303228279c16be064d03208039c0c8e09bd033281b6c0d7e028901008194c0416035b010983d4201ef06db035f8351c02aa0eb50079c082c04020b128073c19940db6064d035f8191413ce0b5f03208006c06ce0d47032983a1c02aa0289075a8081a01c704b90326812cc0cca04bb04f38038c0c8e001b01b380d7c1a8e0e8707e04038e09660665014081b6c0972064d035f812ec0c8a09e705af8195c0c86064b0320826f401b6064f00708083415b20837079c82c4c03ee0663021c819741a8e02ab03e683034101e0311056783f0201c3064303228279c16be04b9032681904137a04b3033281afc0976065703258084c042e0975055c8194406b60653041682b0c1a8e106106a881f3415de0662806dc0a040db206bf00fa8273c017302130106402ce070e037101b6402c60dfe064503258190c0cae07cd00a88383c155a0dc506174027602ba064503258190c0cae07cd000d836241d51003982ae838d2004707a3040d82cc40631001b83228279c16be065703218192c0c820e3308628198c0026001b001183c3c060e02fd01788194c0d760037001c802641b3e009d04f1832dc137a09890803802c421ae0837010382b640cd206b503578196c0dfe00e3033581e8c0166074f005c8197409be0a2500678199c1cde018105bd81ff41bc60eb904574033e09460932805cc00540c86064504f382d7c1c660641004e826f413c60023017e80c1c196e09890803802c40026009906cf8194c0d760037000d820dc0cd210c5033182b640cb606ff0071819ac01660387038480bc40f460207035a8435c0cae064b03d5807e403f6064f047a81d0c0f1a0ccb061782f641ac2076b019380d2c1afa071d02ac812fa0167009903218191413ce0b5f071981904013a09bd04f18008c05fa0307065b8262400260d9f08628198c0ca606bb001b8401c01620ad9032d810c40dfe001b010381ad4106e0669086b80bc4002a0657032581eac14120bf101fe81974079a03a700fc81b841186064e8058c190c0c8a09e705af838cc0c82009d04de8278c004602fd0183832dc13121007004c800e4006e0653035d80bc4218a066307878006c00260015032b8192c0f560213010b8088c014a066701af8118c097204a3006d81e6c0386065f075c8038409fe0b510771802e4221606690067802c41a4a00b307f68193c0cb6037705858338c150900e188628006c0cc60023078780c1c05e20e33032981aec006e003900528199c0c86064504f382d7c0c82009d04de8278c05fa0cb704c48401c0026009906cf80054227e0657032581eac0cd600e7037080384161200f185cc8193a01c30015032b8190c0c8a064b08628006c0cc60023078780c1c05e20e33032981aec006e003900528199c0cd600e7037080b34044600db00e0809fc043a09e705af81904013a09bd04f180bf4196e0989089f81eac0cba0c4300b8803dc144208f704a6402e6218a0663001b8008c1e1e001b01118036c03860eb903cd8197c01320013018380bc41c660653035d800e4014a06670251812e408c6001501af8085c0426064303228279c16be0641004e826f413c602fd065b82624200e0657032581eac09fe0b5107718442c0cd200cf0692806840166019507f68196c06ee0e310542802e419c60b0b03274036e0132001308628006c0cc60023078780c1c05e20e33032981aec006e003900528199c09460223010b805dc034601a700d4806ac037e065d033583ae408520ee300678036c01620e3100cd8433c0cbd00db804c843140cc6003900d381974085201a90335838cc0c8a009d065b800540cae0643032581eac0c9e02ab0407802f609ba0ace8052c088c042e06530331839bc030200cd00e0829b40d9606cf00d5838c2013b00130719802641b3e0039001b8008c060e0653035d80bc4218a066307878006c013a0667073780604017a066505a68070414da01ab00528085c1fb600cc8052c43140cc60039001183c3c0036009d033380604006e0099005e819941c660307032981aec1cde001306cf82d34038201a90335806fc1d7200db032e810a416f60de30571819a405e202fd03228190c040e0ad9035a8196c115e06ff066d4027600260e33004c8367c006e002301838194c0d7602f108628198c1e1e001b032b819140c86064b02598199401c2066b007381b84013a0669005282b64203600e28052c03840cd600e703218008c05fa0e3301838194c218a0663078781aec002600990259819940036003706cf812e4158a00ad02318005406be0645032b8192c0f5602f1037080b3419c2009d0334813c4095a04a30450800e4035200a5089f8084c043a0223013f8436c038201c3047c83ae40cba080306218144c02e2035307f682882013b066b0332838cc0ca606bb033182e441bea0223077b802740cb900e788628198c007201a90009802640966066507198367c006e002301838194c0d7602f107878006c0c8a065703218192c0f5606fb0073819a417220df50111802740fb601c30692819740cbe0eb9032d825bc075607e08073c1bec218a0663001c806a4013204630009812cc006e002307878006c01c6022303cd8070c0cbe0eb90072c13c412fd00e383328004c1c66009906cf800dc00460307032981aec05e202fd000d80054218a066303228190c21ae0207056c8426c1bb201f5035a8196c0cba014d021882fc201c30e33001180c1c0ca610c5033183c3c0d760013004c812cc0cca001b001b8367c09720ac50052802b4095a04a3076c8118c002a035f001c80bc405fa0645032b8190c0c9607ab027f803940df600e103348156416a2052f032f813b40f7e0a4d00bd82be40cb6043101d38377407fa0a77011180e3401c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x64b032081b6c01ce064704de803dc0f9a0109008a8038401c6020d010382b6403ea043d03318193c05f209fa808ac190413ce064505af819940c9a064300738191c137a00f7014380a24020a0663032981d1c062210aa8071c04240c8a064b03218195c0c8209e705af812ec096604b903328193401ce064704de803dc0f9a00e3033481b6c0d7e) (ReplayFast.packedGroup 1 0x39e13f607e70106811f4190900e38259819940972064d035f812ec0c8a09e705af8195c0c86))))
def a15 : List (Nat × Nat) := [(13,0x5a0264122034), (17,0xff07e83d01d80bc050827813809804902280f8020), (28,0x1fe0fd07083341780b404f02700f8034), (78,0x1e00c905a028012207903881b00c205802880e0068020), (82,0xb883801800b404f02000f205702800d0060020), (88,0x7783b019e0cd06482d016009103881840a2034), (89,0x7f82fc1760b905a02a0130038), (92,0x9483c010007103701b00d0030), (94,0x3fc19e0b7057823811a02e), (103,0x3fc1fa0f907603a81d20c906102f014409e04e024811407c), (109,0x55407802a011407f03e81c40d003801780a4014008), (112,0x2e20f907483241720b404000e0068019), (113,0x4001f20f407483241720b403f8134070034), (114,0xfd07c83701b00d5064826410a054), (115,0x5c02000f007083601a00cd061028814009f049024411408804001fc0e206c0340180060010), (120,0xf006002d015c08003f81c40d004101a00c004000e), (121,0x2e00f003f81c40d80680280134060011), (123,0x57e2aa03c015009003f81c40d004d01c00a4014008), (130,0x7c83c01720b405402040fe0680280134070034), (132,0x1f20e906482e416807f02680e0068011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3080b4c12e4097604b30758819940c9a06bf02568128c0cae064503218192c003607cd037f810c40e8e064700b48369c178a0f2d017b83b2a01cf011d0331804b40cb6011901f683b6400b2052f025c8193402be04b3033281afc095a04a3025d8191413ce0b5f032b8190c0c96064106a381f340dfe043100b48039c21360ecb032e8036c11f50169800d8191c0c9a015f03228279c16be064303208084c02b20ab903a3819441b4e0507074f8060c0cc1015f83228279c16be06430320832dc137a0d470097c006c0c8d011d825c819340966066503228279c16be0643032080474196e09bd06a3842cc0c8d011d80968196c085e03ed076c801640a5e04b30332812e40c9a06bf025d8191413ce0b5f032b8190c0c960641008e8084c043a111503c583cd41572069703288353c10ee0507027b81a0c074e070103308233c0eea0a7702008197407ee01f300dc804ba023b012d032d8046407da0ed9002c814bc09660665025c819340d7e04ad0251812ec13ce011d03238006c1a8e015f032983ac402d2005f017a83b44149e0eca80b4c194c13ce0647000d8351c0cae06430325819140f52065b0217812cc0cca04b9032681afc07da04bb0172842f4157e0499060e819740cd20471032f83f0418a204f70380829dc119d015f84f3804740c8e001b06a3804b4023200590259819940972064d035f812ec0616013700ae82f14040e013f833481ad41ec60fca809bc196c085e04b30332812e40c9a06bf01f6812ec0c8a09e705af8190c0c820abf03c8820f41f7e011b00b4819a2023b012d032d810bc023200590259819940972064d035f812b4094603ed025d8191413ce0b5f032b8190c0c960641009b80474060a02fb018b80c441d9e0ecb06a381b6401b60f3905e283b44041a064f032e807dc1e6e0741076983b540cbe0945040281e340da20a5b0069819441dba0fee808ec04dc025a065b02178046400b204b30332812e40c9a06bf02568128c07da04bb03228279c16be06430320804fc1a8e015f002a8047402ba0bc507b9819a41c0a0876808ec12ec096603ed025c8128c095a0059008c804b40cb6042f009b804fc02be09e706a3819940c9a06bf032282d7c0c860641008e81e44107a10bd0765805a608e2065d006d83b4c1ec9015f84f38351c0c9a0665032282d7c0c86064104f9839ac00fe015f008e83b241d960741006d8193a02bf06bf00ae8015c1e61013f8217812cc0cca04b9032681afc07da04bb032b819140c86064b03e681bfc0e8e0f5b055a81fdc1d920bc50334404de025a065b02178046407da0ed9002c814bc09660665025c819340d7e04ad0251812ec0cae064503218192c0ca6013f03e6804dc02be016907588426c037a113704fd81974055a00f080b4c19140c960643032b81f340ca6042f0259819940972064d035f80fb409760abf024d819a40a9606d1079c841fc2185015f8332819340d7e02070852842fa026f042f009f8194c0cca064d035f8016c026e0ac4809fc19940c9a06bf04f38351c02420eb1008e83b2a026f042f0332819340d7e064504f382d7c0cae06430325819040f9a06ff017c80c0c1d9606d9006d83f041e72020d03278197403ee0743015580534155a0ed50385404b6023203ed076c801640a5e04b30332812e40c9a06bf025d8191413ce0b5f032b8190c0c960641036d8045c003607cd0323826f4027e0663021b804b402b20b1301068081c026e01f500fb819740c9e02ab03a1827ec101e02f9018181cf40e720727056780cf41f820b490334405660ca6064303228279c16be064d03208006c0c8e09bd032b8192c04260ac304e78354400aa0f58809fc190c0c8a09e705af819340c820117000d8191c137a0665035f82b640426022103c583cd41572069703288353c0a160507034181a040cc201a900c1805d2025b074703218191413ce0b5f0326819040036064704de8192c0cae07cd033281afc086e0f5b018880e6c13e60ec9049883b941cd50119802c812cc0cca04ad0251812e407da04bb032b819140c86064b014380a24050206630329819a40ea200e3032d8045c062210a0808bc19340cca064504f382d7c0c820d470743803da01c70ecf040a401660966066502568128c07da00e3032d80164022b0287014480a040cc60653033483b2c05f60814802cc038c0cb604b90326812cc0cca04ad0251812ec0c8a09e705af8190c0c82011507438045c02320ecb006d8193c00b2064701b380d7c1f8100598259819940c82064504f382d7c09720e870326812ec1d9a016101f68196c02ba066300a5819741daa015b036c81afc0c8600e101068048406b60f3b079b819440cbe0b5900408016406ce0ebe802cc1d0400b20055041e811c41da609468090c194c00aa06d10768803320233012103238038402310121838281c1c1d0e04b90326812cc0cca04bb03228190c06ce035f075883f040cc6066905ca82afa023304b30332812e407da04bb008c8198c085e011d8331819340d7e011b002c80bec0e260ed1032981274105a046f065e404661d0e0665032681afc0c8a09e705af8190c0c820eb100ae8015c06b60ed70328801fc16b10117808a8038c0cb604b30332812e40c9a06bf02568128c07da04bb032b819140c86064b000d81f340862064700708045c0232011b002b83cb20237066307df8126c08fa065c808cc006c0c8e0059017c80bdc1d4e0662808bc006c1d0e0665032681afc0c8a09e705af8190c0c820ecb036c8036c1e720bc501068193c0cba066300fb833441daa0303018881c2c029a036c808ac038c0cb604b30332812e40c9a06bf02568128c07da04bb03228279c16be065703218192c0c820d47000d81f340dfe04310323826f401c200e707658036c1e720ec68073c190c0c8a09e705af819340c820d47000d8191c137a0431037f8192c0cae07cd033281afc01ce109b032e8203c0552064f06e682f6403ea09cf03a3843dc0ca500e784f38351c0cca065703228190c0c960663017c842fc01cd) (ReplayFast.packedGroup 2 0xe70329832cc015a04f705678191c119e07a90584829dc185d00e783a8825140e820543019e81e0c0e3e08ce802cc12e40c9a015f0259819940d7e04ad025180fb409760ed903228279c16be06430320801640a5e011900968196c023a0663007383ac402ba0169075a83b34040e09a5076581aac03ea0707038183cd40c9e0945003f81d04138e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b30332812e40c9a06bf058980fb41db200590807814bc095a04a3032b819140c86064b00ae8426c178a020704d2837640cba0669076581ad403ea070703818193c055e) (ReplayFast.packedGroup 0 0x8cc205408de0713024e4039e0976))))
def a16 : List (Nat × Nat) := [(44,0x10007c83d01d20c905a01fc070034), (113,0x4001fa0f407303901c20d806683241840c10510248114060), (115,0x17008003e41e80e9066832416808003f8184068011), (138,0x8003d01cc0e406c03341920b404081fc0e2034), (139,0xf005a02a012007f0340134070034), (140,0x10007e83841b00d0066832413e060), (141,0x5c02000d806802d014009f04001fc0e206803000d0060011), (144,0x6002d015009004001f40d003801a00c0032011), (151,0x5a0244068018), (155,0x2e010007c83a41c20c906082e01680a004001fc0c004c01c00d0022008), (159,0x10007a03841820b403e01c40da034), (172,0xb883401800b4054024411008003400e0068030), (175,0x5a00d0052009)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc568029c084c041e064d00af8192c197e0cab086c81a141a3a0897000c81a7401060cb08026c198c0c9a015f03228279c16be06430325819040d4e06ad036681b4c00ea00190638819fc1c46087504cb84364030601328007c12cc0cca0669036c8198c0972064d00af81afc07da04bb03228279c16be065703218192c0c92064100078351c02ba0bc507b78083c04260269002b8014c009a064703d480b94002e0c2f043a80b1c058a065f0638821e410ba086f00b681fac0d4e06ad00b7c333c00e9016d832a8195c04aa02530718801c60e0e070505dc4005e0c8e064d00af832ac2111000f8259819940db20663025c8193402be06bf01f6812ec0c8a09e705af8195c0c86064b03208006c0f9a074703238005c0446005900ae8015c00e2065d00078196c033a114500df844c4031a0bf5043a4003e0e8e064503258190c0cae07cd03268057c0cca06bf04f382d7c0c821133050183344001e08750073c193c019700650057c07d41b9d007183328198c0036064703a38016400ae015d057e8197c0c8a064b03218195c0f9a06d900ed82fdc1e7e019d00c18196c0cc2113305428003c015d0059800d8191c0c8a064b03218195c0f9a0665036c8198c11ce0ad3032e8196c17ba019d00ed4005e0c8a064b03218195c0f9a0665084d82f141d4100058259819940972064d035f80fb409760ed904f38195c0c8a0643032580164201e052f00028351c003607cd0323802b401520653032881d1c0a1604ff0283813dc0cc208cf000b82b4c11ce0f1d00388196c0cba0c85013f803260db6001d80a08082a002f09e706a381d1c0036064703228192c0c86065703e68199406220313033180a1c03520183000b8088c15b2109b032d819740dfe0a7703e282f62002f066303228192c0c86065703e680704121a014707078196c0cba0c2f037f829da000b03ed076c80164201e052f025c819340966066500738088c04fe0005000d8191c015a00a90329819440e8e050b027f8141c0cc20017003880c44003a066301438031e0352081c8038c19440ca604b3033280fb40c8a064303fb827cc0cd2085301bc80a0403ea027500d4806e40cc6065d0030c109c1d910017832981d1c0c8a064300b0805740cc6000b818883b22000b00e7013f8083c07da0ed9002c8403c0a5e04b903268057c09660665035f812b40946064504f382d7c0cae064303258190402f2017700028058402aa015d00a58198c0232065d076a8002c002e0317018580bec060a064700b881c2c015a00a90327828ec0ca204ff027b84064119e0731039780fc41ca20401024782d92002f0663032e83b540c8a064303f3812640fca047d044c811fc08e202330769830040c9e01f5013a803241f4e09f28005c12e40c9a015f0259819940d7e03ed025d8195c0c8a064303258194c1f82016f0056813dc0c9e0647046782d8c0f52030f0413805b2000b017700bc8039c041e03ed076c80164201e052f025c8193402be04b3033281afc095a04a3025d8191413ce0b5f032b8190c0c96064107b7800140ca60cb300568418400be04ff0283813dc0c8e0663008c8233c0f5202e70413810bc0fce017f0165830bc0f220ce5000b81c040d120a768002c19040c8a09e705af812e40c9a015f025d812cc0cca06bf07b7809fc0426020f08078128c0c8600cb0003827cc000a054d0327807d4018e0b1905ff8002c0006065d043a8353c084603bd06558347416d20a7f087a819440c8e050b002b809d408fe06628003c0184062e06628002c1d04201e04b903268057c09660665035f8128c07da04bb03228279c16be065703218192c0c8209f3078f80e6c06f606510392802a400e20a7f0323834740d520cab03d480b9c1a9e001706888000c0cfa0007000283434067e065d027a8060202ef017900738084c041e03ed076c80164201e052f025c8193402be04b3033281afc094604bb03228279c16be065703218192c0c82065b036d805540d120b6d000b805dc158e005700308194c0c8e09f303d4826c405ce054d01a781c540ca2007103f8829fc046a0d1d06f9832ac1a9e065d06888000c0cfa00070327834340e8204f5019f8060609aa08ce80bbc12cc0cca065b00aa8039c041e04b903268057c0d7e0689000b805e409760b6d013f8086c042603ed076c80164201e052f03228198c02ee017f006580c5c13e6054d00c08193c19be0ca900fa8031c084e049b044c806ec11c9018183318403c0972064d01f6812ec0c8a09e705af8190c0c820741078f83b240ca204270038819741a3a10c080bfc12e40c9a015f02598199407da04bb03228279c16be065703218192c0c82065307e0802b400be04f703238233c0f52082704f7821d4069e035100018001c000a064f032e805ee09aa07b280bbc12cc0cca065b00aa81b6c07da0ed90807814bc0972064d02568128c0c8a09e705af8195c0c86064b0320819a402ee06530659802b400be04f70323829440f52082704f7830bc10ea034f016580d3419fe00030450833040f2a0ccb0327405de0cd2065b08078191413ce0b5f03208032c062e075100bb405e601ce021b010780164201e04b903268057c09660665035f812b4094603ed03228279c16be0641014380a24050206630329819a402320751032d81b6c02aa0689055b8005c062e017781cd81d0416420ae103278197c02e70c4f07eb4039e09660665025c819340d7e04bb00738196c02d306db00aa803ca022b020101054039e0966066502568128c07da011501f683b6400b2100f0297812cc0cca04b9032681afc095a04a3025d819140c860b1300738198c085e0119036c83ce4041a065d00fa83b540c9e016900b7805c4107a047107698300202e3074103228190c060a030b0769825140c8e00ad0402405be0972064d00af812cc0cca04bb032b819140c86064b032983f04015a04f703238233c0f520b0900b6c1dd407e2016b868f830ba02d30663035f8046c05f602f50096c194c023b00ad0323404660cc6042f0334804641d95) (ReplayFast.packedGroup 2 0x2bb0323831cc15fa00a9042e8197c0ca2086f00268014c185e087501d58020c00ea06990354826dc003210d50000819f40cba004500c18198402660d6d00b6404ce0cbe03ab0259819940cd206d902568128c0cae064b012e8392c1d72065b053b8363a0107015f033281afc0c8a0643033f8019400da114503278196c068209a3039481c2c08ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6d90331812e40c9a015f035f812ec0c8a09e705af8195c0c86064b03248190402ba0bc500038083c04220213010c8088c04d20f2907b78006c0f9a02f7018080af4056e) (ReplayFast.packedGroup 0 0xc19940cd2))))
def a17 : List (Nat × Nat) := [(0,0x3f01f20f007483801920c105f02d01600a104001fc068011), (2,0x8003e41e80e906482d00fe034), (3,0x1820b405080d0042011), (5,0x8003841b00d006082e016009204882280c0040), (7,0x7e03e41d20e006483041700b405002000fe034), (11,0x9403e41b00b4054028011008703400d0060018), (14,0x17007801c40dc06c034013c09a030), (44,0x7803801920b4058028012207f03e80d0060010), (48,0x100070836019e0c906082e01600a004902280c0040), (56,0x18dc18409f03f81f40f6042), (87,0x1e00ae05401fc0e206c034014006002f014809801c008), (99,0x16007002000fe06102b8140040019), (100,0xb803c00e206e034013c09a030), (101,0x1e00ae05401fc0e206c034014006002f0148038010007), (115,0x3c01680ae05401fc0e206c03401400680300148038010007), (138,0x17007802040fe07103601a00a0030), (140,0x4001e80e6072036019a0c905a01f00c0034), (142,0x16809802080e4068029), (150,0x1800b404c00e4068029), (180,0xb803c00fe0710340134060011), (181,0xec06783341940c905a0218098034), (182,0x31b82d00fe07d03d80d003c01c), (183,0x12808802a012006802800c00520240088030010007), (184,0x1c20da06783341820b805a02bc14209e02600e4068029), (185,0x2aa05301ba0cc03601540a004d017804401e00a), (189,0x3ac19e0be057829811c02e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e7032b819140c86064b02b18062c030206630587811ec062202fb018280c5c1a8e0179055b801fc1cd50181876c80fb40972064d0000819ac0c8e056300c5812cc0cca0011032d81b6c02be06bf02568128c0976064504f382d7c0cae064303258190400ba0151028b80d6c0ca20ab9010980744135a020b03348366409be08db063183ae416720c3d02ab80e440cc20b83023d8060c038e005706a381f34115100118323800040cd604b30332812b4094603ed032b8192c0022017f00c080a440cd2077f0631406061db204bb01f6812e409660665032681afc0002066b002e8145c0c8e056300c5812b4094609e7032b819140c86064b00708063c0f7208db033481b64178a018106a3812140dfe018700c24063e0cca09e7032b819140c86064b01c880e3c07020ecb05e28351c0f9a0d64802ec19340c8e056300c58057c0c8a09e705af8190c0c82052f0620813fc0a02005d03308194406fa0383001582ae40c9e00a103c94062e201e00a900c540386042600010335812e40c9a015f0259819940d7e03ed025d83b640c8a09e705af8190c0c8200e1055c8062e0096052e80c3c0a44106e0bc506a381f340e8e030106d2406160002066b02b18191c09660665025c819340d7e04ad0251812ec0cae064503218192c1292005d03dc8236c0cd206d901488060409160e24802ec158c0c8e064d00af8191413ce0b5f0321819040a2e04ff027e819440cc200a9055c800ac03060081001f8017420c209f280c0c00040cd604b30332812e40c9a06bf01f6812ec1db2052f02a88403c01c210ba80bfc19ac0ac6065703228190c0c960663041d82c5c08f60ed5023880bec1292017983db81d8411aa080903dc400460002066b0259819940972064d035f812b4094603ed025d8279c0ca600ad00088351c02ca066302b0804640526012080b2c194c02fe06648008c12e40c9a06530056800040cd604b30332812b4094603ed025d8195c0c8a0643032581f340dfe001100b28193c0e8604dd015583344101e0a4700bc805fe05360eb080bcc19140c860663076a805de06060167817c81c2a02cb04b903268194c015a000103358057c09660665035f812b4094603ed025d8191413ce0b5f032181904139e00d900138198c02320b17014981b44062a00cc8013c19340ca600ad03218191413ce0b5f03208057c139e00d9033581afc05361061001382c8c009704ff0328400460c9a06530056819ac0cca06bf0289815840aca066307588009c11f50001825c8193402be04b3033281afc0976064504f382d7c0cae0643032581904000a028b00008194c0032066302b0815b40cd206d907e081b440022001b03e6810dc0c8e00ad006d8430c02b20743079c808340cba01f7015580534159e02c3040781244060602f90589810741dd6070a8008c12ec0972064d00af812cc0cca00050000800640cc6056d033483f040ac20653028980a2c0a4206bf02568128c07da09e702f28351c0106016100aa8052c02b6065d00088012c0c8e00ad00904012e0cca06bf01458194c0cd20b6303278196c0cc6065703228190c0c9607a90584830bc074e070106e380f9c11360a7701df81d840096049305ca81f840f1209a701c281cc402870409020580cf200970661032d8198c1b8e0665035f80a2c0ca6066905b18193c0c8a0643062d811c4091a046b032f80144009603450099c1c2c00db02af01c48017e059608008025c1b440db206bf05f48095c0fd6053b01308012c070a0a39016980d5a00a3016706ad4012e0da206d901348098404ca020d03c7809bc04e207ad076f4004613ce0d470259819940a42028b00008194c0032066302b6812ec0972064d00af819a41f82008300ad8170c0296065d02e5805540cb605c900b0817340b1e06d105ba81b640bde056102f9817640b7a051302f4817d40b6a07d902c28169407da05d302f181774095a04a3076c817ac0c8a0b5f032b8190c0c9606490320816b40022005f002a8012c00a2058902cf816640c8e07a9058880b9c13d60f0d07d680b4c05960c2f043a817440cc205cf032f8165418de098104d4833f4058a06e7045b81f2410ba0dc701f38164414ee086f038580efc18b60d0503b0805b40d2a05c1024680d140fd60e3102eb816ac04c2089100db8059410520edb0032801b407e605af02d38168c01cf05c702c14020e13ce0d47033481b4409660665036c812e40c9a015f035f80fb40976064505af8195c0c86064b0324819041d9a08370056809a41ede0647002f8012c00a207a9017383eb40596065f063781fac00eb085d0029c05b410dd001980008194c096606650145812e40c9a015f035f812ec0c8a09e705af8195c0c86064b0320841841fe2001906a382db402ba0eb107b782dfc015a109b05e28081c1dae09a5032e819a40d6a0a9b02ac809c400a6064702b681e6c0f5201428029c196c0ca61061024b827741dee01c3061783ae4008b03a707c1400660ca6106103268057c0cca06bf03228279c16be065703218192c0c82001b03e68191c015a0eb10562810f4028e0151032e8196c0dfe080f0327807d4001f10f704e7400060a2604b3033280a2c0a4204b903268057c0d7e03ed025d8279c0cae064503218192c0af2056f0331819a4001e039901c9800041a8e07cd01898006419560e0f041b8084c044610d9053f8194406a602d503798198417b201a906928196a003309e706a38006c0c8e064503258190c0cae07cd033281b640cc6064d00af81afc16be06410617821d40df60019088c80ad4008a014700ab805440cba065b040780e9c0c9e03e700fa80194077203bf010681984005208808022c279c1a8e06fb000d8191c0c8a064b03218195c0f9a0665036c8198c0c9a015f035f82bf40cbe03ab00228203c01cd004d80328373a008b066303328191413ce0b5f0321819040cba0f3f06bf845a407cd001984f38351c0036064703228192c0c86065703e6819940db2066305ec80b04155a065b02148067403b6065c8000c12cc0001) (ReplayFast.packedGroup 2 0x18500bc80be40e1e0d47055b80554041e007f07b98082c0f16118b06a78137c1c71018583268191c0ca600ad00af81afc0c8a09e705af8190c0c820fed038880614163600d904e78462c0716064e80c2c15840cae064503218192c0cd20cef046d802cc1999018180088196c0c8e00010335812e40c9a015f025981994095a04a301f6812ec1db2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64700c08194c015a04b30332800440cb606db0000819ac02be06bf02568128c07da04bb076c8191413ce0b5f032b8190c0c9606410331820ec0ac20b0f023d81c3400b6) (ReplayFast.packedGroup 0 0x2dc12e40c9a))))
def a18 : List (Nat × Nat) := [(0,0x3e41e80e906482d00fe034), (7,0x554078030015008a04001c40dc06802080e006002f0148080014008), (8,0x1f20f4074834019e0cd06482d0130034), (12,0x8083e41d20c905a01fc0c2034), (19,0x1f20e6072033c1800b405401f80e206803080d005e019), (34,0x3b01b80cf066832410a04c), (37,0x1fe0f907b82d006c034), (38,0x1e00ae05401c40dc06c034014006002f0148038010007), (40,0x1b40d606a034c0ae055), (41,0x30682d00fe07d03d80d003c01c), (45,0x1f20f4074834019e0c905a02600c0034), (46,0x3fc1f20f407483601820b805a02a01300780340184068030), (47,0x37817c0b7050027c13208e), (54,0x37819e0b7057828013e099), (58,0x2e882d00fe07d03d80d003c01c), (65,0xfc07c83a41920b805b82d012008003f8140082034), (112,0x5c42000f907a03a41920b404000e0068019), (115,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e6072038c1c40e006e036c1b40d906b83501a60d0066032c1940c806383100ca), (153,0x3781b40cf05d02dc15e0a004e026412408a), (161,0x67832c18e0be05802bc15402e), (178,0xf006002d015006803080e0068011), (179,0x7083681740a104e024812208a), (187,0x3841b40ba050824812208a), (188,0x4001fe0f907303901bc0cf06102f814409e04e024811407e), (191,0x7c83981c80d8068033c19a0c105a01f80c0034), (192,0x1f20f4074834019e0c906082d0130034), (195,0x2bf05c01e00c9061030414409d049023011407d03881a00c2030), (197,0x4001fe0f907a036016807801c80d0052019)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x461000083b6404660cb9054880a2c0af20275005d8194a00ff0001032d8198c08c2001d032b819140c960643040681934108a0e87078883b6413ce0b5f0320800cc00fe076101dd80fa40dca03a301d483e140dc20877032f832ac0de20021043e83374035a0505028180492035b03bb0335800041e220ed90296829f40a6608c908078194c051604db002a83a3a00ff066b032b819140c9606430406819340cc6046100008196c108a06c3074383c441db2007f036f832fc10820cab034280e8c0752065f0010821f419ba017f0296829f40a66100f032980a2c0ada0055065e8033202ff04f7027a804960ca2066100548047e0056004180be8010200ff066b02f9819140c960643032b81f340b1e080d0326816940cc6046102e9800040cb6084502cd817340bb205c902e183a1c0b0a06c307888177c1db205eb04f382d7c0c8205ad02f2830bc10ea098107028347c074e0b5d0371817bc0cd203f301f48212c08e6046b02c981714077e040902038102c0ba2066102ea8173c0cbe05c102f08175c0b1608b700be800a40b2a028105ba817d400fe04f7027c81e140b620651065a8179c0b5600a902d0816cc01a2057902948126c131e039101cb816740b7205bb02c0403460ca206530368832ea00ff0001078883b640a5a0a7d08078194c00aa06d1058e8213a0067056105a5400760efa03a50420822d40e3a0c2e8008c1dd414ad0001876c8279c0cae064503218192c097604b301f6812e4094604ad0332819340d7e000103358004400360d47000e819740066011f003f8055402ba065b033182c5c0ac2047b017a80bfc061e0941008c805e4196606d107f683b4401a1007f80198279c0022001b06a3800040cd604b903268057c09660665035f80fb409760ed9032282d7c0c82007f04a0815640ac20669033182e4420c20f6e803fc047c00660ed9025d812cc07da04b90251812b400020011000e8197413ce001b06a3819ac0c9a015f033281afc0c8a0b5f0320832cc23160165075a801fc0cc60b9102b082c3c0232030f055b8196a023f0033076c812ec096603ed025c8128c095a00010008800740cba09e7000d8351c0cd6064d00af819940d7e0657032580d9c0ac601a302978462c09e60213002d82e440cd20a510631400ce1db204bb025980fb4097204a30256800040022001d032e8279c00360d470335819940ca6036702b18068403460c410297800cc00b7042b00aa8057402fe065a8019c19040c86064504f382d7c097604b90326812cc0cca06bf00af8006c1a8e0651032e8194c095a064b032b8235400b6064f00488158c06ce03ed06488001c13e6054901c0800cc00ae10b10331400ce0cba04ad03258195c11aa04cf03308194406ce09e7000d8351c0c86064503d4812cc0cca04b9032681afc07da04bb0173837fc00660d0d065f8005c077a068500928106c135e041902138196c07f2076f0331844d4023d00918031801fc01220ab9053f834740fe200e1834f8017616e60d4e802dc158c06ce0a1d03a082d140e3e073b042b8326c05e60bd4800ec279c00360d4703358193402be0665035f8191416be06570325819040296001d032980d9c0342005b018580c340cc60f6f04d68082c216a066900fd806040c9d005b83298158c0cca09e706a38052c168a09f3032780e0c18ed001d83328279c00360d4700a5819ac0c9a015f035f8191416be0641000e80a4c17220ecd07b7832cc20c2094102b08198a003b066504f38006c1a8e014b03358193402be06bf032282d7c0cae06430325819040cd20d9902ac825040ca20cb308c583ad400fe0f090739841840c9e066307b18380c041601fb002e400460002066b025c81934095a04a30259812ec0cae064b0323800440cba005b0329802b4030a066302b08007401c2065103348366409fe08db00ca406160ca6064d00af819940d7e014700c2406560c8e066b0332819340d7e06450321811bc1ec6046d023a811dc0cb6065f00a083adc032a020b00fc807ec21150195832d81934015a015f03228279c16be065703218192c0c820213010d83d341e6a0c4f06a381a640d52087703e681bec16f900e1825c819340c8e005b0329802b40022065d0259819940d7e04bb0149803840315001d825c819340c8e005b0329802b40022065d0000819ac02be04b3033281afc095a04a301f6812ec1db2064504f382d7c0cae06430325819041572021300c5819a41b320195028b80db406920b3900fd806ac0cc6011907b1800740cb501ab80a380a6c134901958325819ac0cae0665032681afc0c82064504f382d7c015a064300af82ae40426018b03348366403a2052f027e81984032a066300a380a6c20c2018307c4406560cd2066b03268057c0cca065703228190c0c96046f07b1811d40cb60ddf00a0834fc0c9d018b814983ce200b70011032e8191c0002066b025c8193402be04b3033281afc095a04a301f6812ec1db2064504f382d7c0cae06430325819040ac6018b002d8198c034201a3032882ae4032a014b00a08351c0cb601a783e6806960e8e031105694068e0ac604ff01ad814ba03430657032581ad40db2019b8631819a2032b007f00c78084c0cd605630332819140c8602070105807e403f6064f01be80174052609f3041f8145c1c76055080c7c0c44062e0f0880c0c0df40ac60751059c8145c1355005d83358195c0c8a06430325819a41b320475059c8145c1bbd005b8326819ac0c8e056300c58057c0cca06bf03228279c16be065703218192c0c820147002e8145c06b60651055c8084c135a0669063181ad41a7e020b0327807ec06fa0b388008c191c0002066b025c8193402be04b3033281afc095a04a301f6812ec1db2064504f382d7c0cae0643032581904002204270215810a40846066306a38196c00ae0a5d07b781b6c16da007f04d68082c053a029b03348062c0ca60c63055c81cc41cd900118323812e40c9a015f0259819940d7e04bb00088196c0302065300568016c02a20185814d841841589) (ReplayFast.packedGroup 2 0x6e501d180ea410ee065f00108337200ff065703228192c0c86080d03268198c08c20001032d81974108a05cb074383c441db209e705af8190400fe075b03af80fc41de206e1043b82104195603bd037781a14074603a9020f810840cbe04cf026a8135c08f20899023f800840c9e087d043f804940a5a0a7d08078194c035b00550553404960cd6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb5f0320814b414fa100f0329801540da2082d006b804941082084b0617821d40cc206e30427805f4176e065e8092c195c0c8a064b0321820340c9a0e8704f382d7c0c82) (ReplayFast.packedGroup 0 0x24b064b00008195c0c860845078883b6413ce))))
def a19 : List (Nat × Nat) := [(0,0x1f20f40748324168034), (8,0xff075833c19a0bb04f027012408a), (14,0x1e80e807283601a00cd06482d0090034), (25,0x3fc1f20f407503a01c80e106c0308144078), (32,0x11804c015c0aa03800c8058028008), (45,0xf907303901b00cf064830416807e0388144068011), (46,0x155025c0ae01f00c005e02a0130044014004), (63,0x7c01f20f407603401920b404481c40c004e0260120068011), (72,0x55408882b815008a03400dc06002f0148044014008), (104,0x6002d816808003f81f40ae03801a00c004c016), (112,0x155025c0ae01f00c005e0260128044014004), (143,0x11804c015c0aa03801b8064028008), (146,0xf907b03d01c20d8068033c19a0c905a024811208003e8120068011), (191,0x8c03e41ee0f305a02600aa0340148064028008), (192,0xff07e83e41dc0e907303901840c105782880fc040), (194,0xf006002d0150068030813c070034), (197,0xb803c00fa071034013c082030), (199,0x11007083041680a1028013c068030), (202,0x8003f41f40f607803841ba0c905a02a013007e034013c082034), (205,0x3fc1e80ec07303901840c105a02880f8034), (208,0xff07a03981c80c105a01c40da034), (209,0x3fc1f20f406c030416e078), (210,0x38419a0c90608244110010), (211,0x1c20cd06483081820a20490244114010), (213,0xb803c00e206e034018409e041), (214,0x11804c015c08203800c8050022008)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5f0320805140c9e0853078e80e7c057a02b7015d81cec0e4a073303a8829040682066900fb80c941a6a0c2f05d880ebc1b690145813e819ac0ca6074700fa809d404ee0fa7005f80314184a09f3035981d4410ae02f703348066404a60e31000f81a1c11290141823082a52015b000107888062400ca0ed90298814b40aea056f022a819a40cc201a9069a4027e09fe05630298401be031201bf05528376a00cb0001078883b640c8a09e705af8195c0c86064b0320801fc1a8e07cd021e801bc013e066300a38055c02a20163032e8196c0dfe0e9304078197c0c9e0189035c8028c08aa0661005a819d40dbe03a706a78350407ca002901df805040c9a015f00328053c028a100f0056814c40ca6056303a3819ac166e088300a54053e20c20da703a38194a028b064d00328057c13ce0d47037f8006c024a0ec303a382cda0283065f00a88196c0c8a064b03218195c0f9a001b06c482aec0e1a0eb68092c194c0c9a015f00328296401bb0081006b802ee17160078805ac279c1a8e015700a38197402a2065b0051811540cc2064503258190c0cae07cd021e81bfc101e064f035c83a4c0cbe0163000d83c4416be06410370821dc077a02a507078008407ca0e5306e681d1c0752064d03298057c1956008b05538035c0ffe087c8051c19140c960643032b81f3411de080b06174027e00de007f000083b6408c200a70299815840cd5006f84f3801fc1a8e0001078883b640176066b0279813ec09fa0501027f819840ca2002b006e8198c08c20af70807801bc0dfe00a10854401be13ce0d47021e819140c960643032b81f3400360d0301b681d1421560315003781974028a014107cc401be13ce0d4703228192c0c86065703e681d140582111903298194416be0641040780a940c9e0c2f043a82754016a0719003780cbc013e015f00518221c22ca068e806ec3c440ca2002b04f38351c087a064503258190c0cae07cd000d82d7c0c82014700ab8054402c60183032e8196c0dfe0e930407804940c9e0653004584184016a0b23006b80374007e011985318027c0187067906a7402ee13ce007f06a3810f40c8a064b03218195c0f9a001b000083c4416be06410061804640cba00a7033180a1c02ae0151032d81bfc1d26080f032f8193c0312012503298022c20c200bb03fc8075401ae014b0370821dc054a0021072983a2c0079014b833183c4413ce0d4703228192c0c86065703e68196c1d26065f00c481bfc101603a7022a835040cc20eb9048c404960cbe09e706a3805440cb606ff00ab810f40c8a064b03218195c0f9a001b03a3835941c1e0301061783adc074e0a7701f28231c0776071d03b04029e0232065d03228192c0c86065704f38351c0f9a046100508340c0232065d03228192c0c86065704f38351c0f9a043d023080284101e064f00fa83c440ca602890045802ec001d00a183228192c0c86065703e681bfc0df6065b03708053c1525008b832b819140c86064b0807802b4014e064d07a281942001f064103218191413ce0b5f0788811840c9e000f043a830bc0ca606c106a3810f40c96065703e6802841ba20c7d01dc80eac0cc2065f00be800a40226074503268057c00ca09bf004581a7c0d420079006c8208a0227064f032981b0413ce0d47000d842ac13720315049b81fe40cf20a268050c194c0d8209e706a3810f40226014f032d838140cd20f2103bd80282001f065303608279c1a8e043d03228192c0c86065703e682d7c0c820a9301528397c02260e53016081ec40c9a074b018a802b4001d011984f38351c087a064503258190c0cae07cd000d83c4416be064100a38051402820663032d811840dfe0e93049e8260c157a0d03032f81d0c0e8a03150370821dc0ca6064f0326829bc00420289005d8057c015a066103fc8034601ae0aa68061c279c00fe0d47021e819140c960643032b81f3400020f1103ae81d6409ee0783027c813d409e606510330800ac0186065d00a380514028201b90331837440cb60ce3037b81bfc15b60e5306818193c0c9a0653005480a24117900c383308194413ce007f06a3810f40c8a064b03218195c0f9a0001078882d7c0c8200d103318030c0e62073d045480b041a06080f018a84464054a06530327821d40d8202890053801bc173900d18330800ac13ce0d47021e819140c960643032b81f34050e015700a88060c0352065b037f8203c0c9e01f50060809d404f2027b00ba80efc07ca03a703708383c0e8a074708c48193201870651000083c44005609e7003f8351c087a064503258190c0cae07cd05af8190408c200c3032d8053c15260c2f043a8341c0df60653040781b04051200a70327801bc01a20cbb033481acc103500c382308279c00fe0d47021e819140c960643032b81f3400020f11037f83f0c1a06080f00ab8044c0ca6064f036080a24014e00b700fa802841e42066902b6804620143046103228192c0c86065704f38351c0f9a074b02b982f841c3a04eb020883bcc185d007f800083c441db2064504f382d7c0cae06430325819041d0e014b00ad8055402ba0161032e8196c0cc608450230842b4101a064d000e8030c00fe05e30102815cc176605290548814cc0c9e100f01b681944139e074900318028409d60d01026481d8400b604f500608277c0cc100c380008196c08c2001d032b819140c9606430406819340cba0845036183a1c1e220ed904f382d7c0c82077f03ba819a40066066b014080494018606e1043b82104195603bd037781a14074603a901fd8107c0cbe076d001081d8410fa017e8061c196c0efe066900928192c0cae0ed9000081184003a07750019819ac0c8a06430406819341d0e0f1104f382d7c0c820675036f80e9c0dc60d4f06e380fa4109603bf01dd819840ec200290119813dc0f0607850328832d4015200d102bc814a400aa01b701c88030c13fe0c6d04a28221c000700030327406de0e760731039480e740f4201b3818281e6200ab005500d8c2cb4148501258230819140249) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f016080cec112a111903e34051e0ca6074703288406404ce0223035f819540cae064b03248193c10a60f1d01cf80c0405ee06b303a8831cc0cd2085d036c8066404ba086f012d8095404a2024f0439808a410da08650433819bc0ce20cd904d08077c203d014583cd8073c1e2201890335819440ca6074703228192c0c86065703e68006c13ce) (ReplayFast.packedGroup 1 0x7e08aa04f7028581984028a014700fa809d404ee0fa7005f80314184a09f3039d81acc0e720751042b80bdc0cd2019906098094c1a6a0073071883c5c09d6))))
def a20 : List (Nat × Nat) := [(1,0x1680ae01a004401e007), (7,0xf9074038419e0c906002d015c08c04001c40dc05101f00e0068010), (15,0x17e0b8058425c11008003f81f20f707403801b20c906082e016e0b4058024411008003f81c40c205e02c01540a004001c80d80680300148080032008), (42,0x5b01fc0fa07602080e006e030013006402c011), (50,0x3e41e80c905a01c40a2034), (55,0x5801c00d0066831016808c04001c40c205502800d0040019), (63,0x7c83d01920b40388144068011), (69,0x7c83a016809102080e4068019), (79,0x7f83e41e80e806082e016e078), (80,0x3a01c20d8067832416809104681c40a2034), (81,0xe806c033c19a0c905a0244090034), (83,0x1f20e8070832416807f0388144068010), (86,0x3e41ec0f407003241820b805a01fc0e206e0308154068030), (90,0x1f20e806482d01080710308144068010), (93,0xa004a01800a804001040700300148098040008), (97,0x5540138028012004), (104,0xa082600ae0380100064028008), (110,0x4641800a804001040700300148098040008), (137,0x7083401800b405802b811808804001c40dc05802880f807003400c8058020007), (140,0x155026c11805b02600ec05801f00e006e02000c8058014009), (146,0x1800b4054026010005501c00d006002f010006402c007), (160,0x7c83d01d00e10648304170078), (167,0xd005a024411808803080d0042019), (216,0x2d80fe07d03b01040700370180098040016), (217,0x3841b40c105d028412408a), (219,0x4001f40ed07083681820be0590248114040)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d024b819140c960643032b81f3413ce0b5f03208073c03aa0b4d001f828e4019a01e9032881abc017e0d37033081974005208ef043a400861db2000107888006c02be01610294819a40ade065302968191413ce0b5f0320805f4037e01cf00ea800fc007a0a390010819441a9e017f805f83d0a02fb0669032b8192c1d720197032d810c40dfe077f03ef8315c0a8203a503c182b7a00af002d035f8011c02be001f000d8019400020f11076c8195c0c960af7024a8119408b60455032f8198400ae015d02b18027c0a620651027d800ac02fa0a58802bc00041db2065703228190c0c96029d014d80a440a6206530334813cc09f60301017b81d4415e1002d835f8011c02be001f000d80194005a00570335805fc053602910329819a40e8e07f680bfc00041db20af7022d8197c08c2046507888191413ce0b5f032b8192c0c82015d02b18027c0a620651027d83afc02fb01cf040f806fc0cd20175875c803660ea20df0802bc00b40d7e004700af8007c00360065000083c441db2028700b0814a400ae065300a0815d40ade0669006981814031a01e9074f83cb201a706d90143819140c960643032b81f3401a6065d069b8076c0312019d032f828c40cb500d383228192c0c86065703e6823bc18fa00a3061780ec40cb603ab0651806240cbd00c5836c80a1c0d7e064503258190c0cae07cd010b80754135a0ad1040f807a40cba00c5032f4015e1db200010788801940036001f00af81afc008e028700b0814a415ee052d0016819140c960643032b81f3413ce0b5f03208015c0cc20507028481944016e00d3006c809e41442065d021480ee40faa03e3030282d6201a70a39052d815bc0cd10057876c800041e220065000d8007c02be06bf002380a1c02c20529057b800b40c8a09e705af8190c0c82018300d48015c0c1a057502b780e540382066901118073c03aa06d903688213c14b602090069821d40ca201f500fb823d412990057800083b641e220065000d8007c02be06bf002380a1c02c2052d0119806a403060529057b800b40c8a09e705af8190c0c82005703a18058c02ea022300e780754109e0a3903fc8402c019a0875032883fb40cd206af047a82f340f81017583228192c0c86065703e6807040396061302b68424c098d016380fa8245200af064f04a6807d4121d002d835f8011c02be001f03228192c0c86065703e68006c00ca0001078883b6400ae0653014d805740cd601610296814a402c606610016810dc0ae6056d04fd819a40c9e06d9036882ea202c7066b032980a6c0d7e064503258190c0cae07cd0283814240ca200b708c4809e41442065d042c82fb41e46064e8016c19ac0ca6029b00af81afc0c8a064b03218195c0f9a001b04f382d7c0c82018300d480704044601cf00ea800fc147207f90066800a4005a065104a681abc10ea09fb047b80f4c1e31016183228279c16be064102328116c08aa0461032f81984035201c100e7800fc1d12003c80aec194c00020f11076c8195c0c960af702328116c08aa0461032f8198414d6066906bd815640ca205310015813cc09f60a5905288073c01ae015780df83da417190057835f8011c02be001f03228192c0c86065703e68006c00ca0001078883b640e8e014105698239c0cb6065d002b80a6c02ae066b057b8027c08b6045503288197c0cc2019703f1800ac02b701cf052c4055e00ae029b03228192c0c86065703e681d1c15a6065b036d8239c0cba0ed9000080504008e0157069b8016408ca0a7b03344055e0c96065703228190c0f9a074704738197403e60057014d8011c000209e7021d818f40c7e09fb077f8253401590057876c800040282074703228192c0c86065703e681fdc0cd2005703358016402ab043b056a4015e0c8a064b03218195c0f9a074705698196c0fee066900ce80a440db608e7032e83b6400020141057b82cd4168a0465022a81ce40c9e06610419834ea008f064503258190c0cae07cd000083c441db2106106ab8015c008e065303a38050415a607f704738196c0cd2065d036d80674052200a9002c819ac15ee0b45022a8193c1a7606608054c015c1aae0154800fc19140c960643032b81f3400020f11076c8403c0116065303a380504003e0d57002b81fdc0cd20147035f802a40ca2009f03358016402ab043b0498840c2028f064503218192c186e064c800fc00041e22008b032981d1c201e064503258190c0cae07cd003283b64003e064d07a2820441cc20e8507568382c1032032d03288193c06420323039b81c6c028a014703358030403ea00ad0296805460a52023502ba82efc035e01b5032e8052e08520b688056c19ac1db2000100a08019408ca045b022a8197c0cc200ad00d4808cc0f2d01478807800041e22008b032981d1c0c8a064b03218195c0f9a064d07a2820441c160819019080cb40e6e071b00a281c8c0c9e09c9073083b6402820563057b82cd40342053101cf8119408b604550180823541292054502a38197c0cc208fd0529838b407ea065d032d8065c1a75014583298195c0c960c6901488066a003f000107888022c0ca6100f076c802a40ca2009f033580a1c1db20001080783c4401160653005481944013e066b005f8198403520183035f805040c8a064b03218195c0f9a006500e08007c0446065f022d814a4151e0575033481b64135a0ad100f481974018b08ef073f831f2017f0507022a814b2003f00010788806241db2100f00458194c01520651004f819ac0d7e014103228192c0c86065703e6801940caa064903cd8088c04ce001f02ba815bc0f3e0669036c806641a6a0afd0568807d403ee01e3032e8193c029a0429015582b3c179e0301017b831cc10ba086f005f819c40cde08670432821b410c60873043881a440d260c96805fc1afc0db20cd7066c8268400e7022503f64007e00ca0ed900008403c1e22008b0329805040f36027d00e98073404460189005481944013e066b00af81afc0e8e064503258190c0cae07cd05488007c0a61) (ReplayFast.packedGroup 2 0x3b903ea400861db200010788801940036001f00af81afc008e0057033580a1c02c2066905e6814a40ade002d024b814b40c8a064b03218195c0f9a0021032f800a4038201a900d7819840cba050701dc810a41906065103ea80f8c0cb60cf308c4400a61db200010788801940036001f00af81afc008e0057033580a1c02c2052902b78194c179a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x64f03028203a016f0653033580a1c0d7e064503258190c0cae07cd0788806240306018d032f819841462050702848196c0ca206db005b846241be60217032e8081c0852) (ReplayFast.packedGroup 0 0xcd879181ce41fe2))))
def a21 : List (Nat × Nat) := [(15,0xf907a03241680910388184072034), (16,0x1f20f407303241780b805a02440f80710308160068029), (20,0x16107e83e41e80c905c02d01220710308160068029), (22,0x3e41e80c905c02d01400910388184068029), (35,0x3e41e80c905c02d012207103080d0060021), (43,0x3fc1f20f406482e01680910388184068029), (57,0xbe03f010007d03d01cc0b8055), (84,0x1f20f106483041700910440184042019), (86,0x7f03e41e80d906483041700b404001c40dc06101f00d0060020), (91,0x7f03e41ee0f007403601920c005a02440e206102c8140068029), (95,0x7c83d01d00d706482e016e078), (98,0x14107803a01c00d806482d012207f03e81c40c205001a00a4040019), (102,0x1fc0f9078034019e0c906002f416c0b4048822010007f03881a00c204902080e006e03401800a4040008), (105,0x1e00e807003601920b404881fc0fa07103081400900340180080032011), (108,0xff07e83e41cc0dc061030414407c), (162,0xf407603981c80b805a02c010e0810388184080034), (163,0x7402e01680a004400d0050010), (165,0x7f03c01cc0de067832418c0ae04882380dc04e), (168,0x7f03e41ee0f407403981b00c906303041700b4057024411c08003f81e00e206e030814007c03701a00c005e026), (170,0x1f20f106483041700a00488220080010), (171,0xb005001fe0fd07a03b01c008003081600aa05002080e0060020), (173,0xb082600aa038010006402c008), (174,0x7f83e41e80c906002e016809804001840a003801a00c0040008), (176,0x1f20d906482d013008003f81840a003801a0080032008), (177,0x3f818008003f81d80e205e02080e005e020), (186,0x7f83f41f20e606103041680a203e01840ba034), (191,0x7c83d01d00c905c02dc16807801a006402e007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xad000d801941e220aaf00238073c018302870586402b60d7e0e608023c19040c86064504f382d7c0ce608750335836c408c2045b032f8019400020f11000d8007c08aa066105578073c154a066901518035c08ca0009001480d940042031d0329836bc053601568014c00041e220065000f800240cd6002903a1811540cc2002b022d8197c0a4a0461028c811940c8a064b03218195c0f9a001b04f382d7c0c82064d00af800fc039e0081006b82a940cd20047033981a5c10ea007901518374c00c608b306d781c940e4e072305c68150c0fba08db032e8238c074a0429040783b040cb5004783268057c0c8a09e705af8190c0c820d4f043b801a400f2069903538011c0ca60057814d82c12008f066903358195c0c96075101be837c41d720e01001ec31e4038d0029822a819840056045b032f8118408ca064503258190c0cae07cd000d8279c16be06410327800840c9a015f0031800fc203a01cf00408024c154a0079034f81a5c1a9e0877037d800a4001b029b01018194c10aa07470006800b6185609b88014c19a40c9a015f001f8073c0cae064b0092805d4037d0021822a819840056045b032f8118408ca064504f382d7c0cae064303258190406ca0653014d82c8c03aa00d703d282abc0086065b043b8409c15750009800f819140c960643032b81f3400360065000083c441db20021032683d1410220e6104e4820640e8a032d03288011c1c160737038d832fc06420009033582bdc08b6045502308197c0cc20aaf00e782a940cd20559057f400260042064d0000819140c960643032b81f3410320f45040881d141c16032103208279c16be064f04dd83984008e0651000f8006c00ca0f110143807d401820029032982c1c173a0db7000483a1c0c2a065d00b0823ba0053064b0321819140cae00210326800041e8a065103e6820440c9e00c100fa80a1c10320745070581bd406420cbf019681c6c1cc20047000f8006c00ca0f1100148116c08aa016100568197c0cc20e87033b80684155e0bd90091840120053064b0321819140cae00210326800041e8a065103e6820440c9e00c100fa80a1c10320745070581bd40642064104f382d7c13760aeb0730801941db2052d057b805420043001f000d8019400020f11076c8191413ce0b5f032081afc02be004700168015c0cd6028700b0814a4092e0021001481d1c0aea00b700c6807a41a5e09ad032f8084404460e9b001e806fc0c420eb900ce811240746065a805bc1b64050e064503258190c0cae07cd0069824f40cb6019d00ed81974085208ef01f1830bc077206fb03308203c03060d3d0327400a6050e06bf03228192c0c86065703e68194c151601d500628207c20ea0efb032f81974106a0e808010c00b41db200010788801940036001f00af81afc008e0057033580a1c02c20529024b814b40c8a064b03218195c0f9a066902b782f340ca600b7001480704035201af0330819740a0e0503021480ee40ca2002103ea8033407c5) (ReplayFast.packedGroup 3 0x6504f382d7c0c8200290327800840c9a015f0031800fc203a01cf00408024c00f2069f034b8353c10ee06fb000680332005304550330800041e22002b022d8197c00120525023081464003e064503258190c0cae07cd00568006c00ca09e705af81904008e0d4f043b803140cd600430552819a4019a029b032980d9406fa0965001480c0405ee04d905cb403360df607a5032d810c4074e006e8021c1bec08b6065f0232819140c960643032b81f34003609e705af81904039e01d500ec82964008609bd0813819341cee0abb038c8194c0cb608c7014d8065c123d00c5822a8198400560461023280a1c02c201a90118819ec1fed0047822a8198408c20465000f800040c8a064b03218195c0f9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb5f03208353c197e00690898803d41b0e0885044782ae40406091a8006c11540cc200010788800ac08b6065f0230811940012001f03228192c0c86065703e6802b40036) (ReplayFast.packedGroup 0 0x43064d00af819140c960643032b81f3413ce))))
def a22 : List (Nat × Nat) := [(4,0xf907a03241700b404881c40c2034), (6,0x3e41e80d906482d012207103080dc068020), (16,0x38019c0c905a02c01500a004881c40c205e02e015c0aa050027813407003701a00c002c004), (22,0x3241680b0048823011004e01a00bc01e007), (30,0x16008003fc1f40f607002f80fc06102e01600a0020), (43,0x14006001c40c204101e00dc060020), (86,0x3e41d00b404401c4068031), (91,0x1e00e807003601920b405802440fe07d03881840a004801a00c0040019), (96,0x16007001fc0e206102c015c0a0020), (102,0x2c00e006482d012208504001c40c205502800d0040019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2250 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2250 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2250 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2250 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 17, outRef (256+i.val) < 2250 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 273) : outRef (i) < 2250 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 273 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 273 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 273 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 273 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 273 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 273 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 273 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 273 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 273 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 273 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 273 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 273 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 273 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 273 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 273 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 273 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 273 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 273 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 273 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 273 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 273 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 273 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 273 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 273 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 273 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 273 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 273 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 273 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 273 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 273 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 273 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 273 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 273 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 273 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 273 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 10, newAt (2240+i.val) < 273 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2250) : newAt (i) < 273 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7457
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7457 < 273 := by omega
    have rr := routeEq (i-7457) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7457+(i-7457) by omega]
    change Replay.Sat f (wantedMask (i-7457))
    rw [ne]
    exact good _
