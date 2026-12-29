import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x58015e057495a0568954055c953149052113a04e713984e1138979a1e242490928616092c25a093c7451d1063f0548150053069a1a58695052c14a05246921a4469005206440244645022408818f808506cc1b806f81d015ec5270dd03fd0dc44040ff03f80fcc3f204ac12a04a0127 else 0x2c088382374cf023388d03270ac21fa8c8d2afc7f02b307eb325cac11e309eb1d8075f1e20787279075e1dfc77e276475c1df57c25ecd79e19ac6a11a8069f1a797c05ec979c0e809340e903c40ec8409258840825817b15e6c27109cc27609f89e92720921257495b247c95f2560163) else (if page < 3 then 0x107c41e1064e743fed7e45f797d05f157b65e843530d9c3540d78e45390cf473d14f443d0cf425f8d7cf5f117a00a842a20ac4f153c0cefd38fce3e39c8e3339cc17705cc17205c4e6f05c0e6b05bce675ea8e4b02ec0b639240b438f40b338ec0b238d97dd5f397c35ed179f20a882d else 0x5fb97ec5efd7b05eb10eb3a4479f1e787ab3c407a51e6cf071e90f061ea47a81e70f0e1e9c7a33c157c75e9067d1ab57e6189c6571975083415d05417b05e63c105c33bf85d51750faf16e0eed17785dd16fcef61748fa95fc57e55edd7a23fe83cf39803d10f903db1090e791068f4a)) else (if page < 6 then (if page < 5 then 0x5eed7a62d04b302cf0b3540f503b474104140f11d240fd1cf47f4af04054add4808aef40511d52828f232824a253c88a222884f1d46e8a24288cf1f47057ba5e948ed23888e643a511844bd80f1f987f940287f44345001440500560387cb3ef87d742507d93ed4fb33ec8fb94224fb0 else 0x3560d56354cd4f35d520544cd13744e5819605d7ff5fa97cb5ef57a834ecd3634d0d414468d1a4a04d1b440928060597f65fa57ca5ef17a7335cce5338ccd93380cdc33e51db32ed0d932a8cb632e8ca94a70cb7435d1c46040bdb427109b42651bd49f180660097fd5fd57e85f4d7c9) else (if page < 7 then 0x51495e8568c8f623c550f556156f542d580543471f1c646bc1ae14491ae95411ad544854f46624fed3f8518c4a313244a4184060f18314f6510944050fd4f253bd43d50f143b4fa8df637e526338151953821198383925d382919a383d25f384526560698185fad7e25f317a94498d5a else (if page < 8 then 0x591ce1a59c4d7f5610d7d58b562f598d62b35f0d7e58c55833601664561562c360962e5988ce833a8ce93420d0155856035808d06598155f580565f31f0c7231d4cbe57d95f35938a8b2a94a8c2a5d4fd53ed4fa5811477267c9b526809a228e8a4129015ea25dc97625c1454514c973 else 0x540101c53fd501406d4fe5b096c15360f7f3e30f853f28f595ba0f555b956e45b4947c3b8cec93b28ecb3b50ece3ce4f355abd48f5b014903cc96a93a1145d51716bf3a1d45b5aed6ba3968e5f503ce595038e5d50356ae397140c5aad6aa564cdc03754dc63708e1359c8e1559cd59e)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x5ce110d447d12455ed12055d96fb44855785cb56f75d2d6f95cad0f655b10f155956db43d15685ca56d75cd96d95c990c542d10c242ed0db5c796c741e506a41cd06b41c16b542856b45c7105c5c6971940ad04b546504d54716ce41296d05bc94ec3fb0fdb3f98fe2406101e540d01d else 0x5e2924b49411f8482920d483d639484163b5c3120c58dd63d58e163e58e970b5dbd1e058251e358216e158196de5b7560758396e05b7d599464517f4625184460d18156a55ab5695712569d74446b15ac46c15a65c4d5a85d151b556a9711450d59044f958b5c25140563573a5c15707) else (if page < 12 then 0x4ef96a05d7575f5d8168f4ea53a44e893a14e813ac5a496964ebd6985d656994d853605d517554bf174f5e0178e4b9d2e24b852df4b752f159d96795de567c5de17904a8966859a966c4a856674a956694aa166d5d017725cf978c5e452864a1d2884a557304a5172f5ccd76a5cc9731 else 0x4c012e84a6528d5e1578347f177346497565d491125d09734431d72541ed0525c410305c00fee5bc4fa63d04ee65ae4e655aa0dd95a40d5f59c0ceb5978c7d5958b535894aaa57f15e6253c8ca553553c1a3d52718c150453b42c060718214ed53b94eed69d4ef169e5d6d69f5d7175e)) else (if page < 15 then (if page < 14 then 0x22c05d016417b030401760e983730acc25305cc0c2fb0be12f44bc42ec0c452e6cb8f2da0a612608c4124386d830dc45730d832537a0ad82b50ad32850a122838a0228009ff27707a01a8c6a2195065017805c916f8599158c54e15305491518545150c54014d84de5e617975e5936e else 0x3f111f03d48f514a08f4e3d34f4c43ec7d334f47d23444d10293c57c2d1457a2724535271cab526e51f43510383350838124b037b24a8a570df8a522494a582930a4a24b80a31a743ff192d103347c7fa1f7038401a83750dcc0670590151053413304bc12d047811b0468118029408e) else (if page < 16 then 0x545951554495fe545162757f54d153a568e53995e453895e059294e55921624538d620577561b586961950295dc501d58953e14f7551554456054f5550957054bd4a9563d58755c556e53813f64fd14dd4fc9458513144a510d44150f943650d143350c93fe4fb93ec4fa53c34f40fc5 else (if page < 17 then 0x2a444af0f943644df94ac2cbd48443354ae5840b3a4800c9b35714c445f82bb4914aa10a10fa259517235e356535c8978b5e256ff5da16fe5e097665bf577c5ded6235bbd77e57dd5fa5b295f85db576b57856b85add5c65dfd76e5c8574e5bb171f5a2d5725a0567f587d6835875650 else 0x3ced1d64d8c9a63b5d15b13f05af45994bc4d2840f265c99412a14853a6d3594ded4ad2498dd44db54ea526837a4608ee121e14172c34dc53f50fa037412d50aa94c3441cd2b29d53583c2d17329fced54058f8349a9303289d4824f2509e4f2125b520436b57350c04e6938256d94ab))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x3438d0d3120c4738910f960cd82e60b582c60ad82a60a5828609d82660942be4a3d15704dcb8e132ccb007fd08b2964fdf26100802c2cfad1b341383b68ee43a94edd3ab0dbd4584db82a4918f2a410be42f09902ce04a515c44f560d522f460125445549b6548d1644908d3834e9403 else 0x2b407003ed90815754a8d29e15c442d935f130d49e52806833af140b01793404d70bc8387ce3c331890324088fe23f0b4e0cfc3410e2038a0e2433403900ec039c0e6039402a008802700b8024008d02f40b8cc22d0cb42438d0e22920a47246c8c947ed1ed070528c1f7c90a00300c8) else (if page < 21 then 0xc506604e7c8d52ca8f9f40a0a8e46dc1ed31d04e95a9cb9d130846f504d11348f4ca00a412492a60ea836f8cd650792362fa4b840d594bf36814b711b0ebf1304ccd12110744ca124e0f4d24c429d614122142129f4a7a0d60ea0262c49d328d5c8119522557255bf57953d15728722 else 0x3f066d2a6918c41fc18c4d048082a70eba26b421f29f14384418cc142e51782c30b124ffc72c36b0dad05195974e011bf1270486372c4cc4b9936a15494161c04a262290c4601cd2ab0da075608593494e6c19630c4556097c4c006a0b0e26c4db70afd44e1c98189064099335382c4)) else (if page < 24 then (if page < 23 then 0x4f9c22d513449747240972b6826309383593a9020a00ed3681100a6f2b6ced14db09a40718ea74b392cf2d0017f28ac0313e84b1452e484a45f116c09f0ed03dbc16d07cd44f1a20eaa53054690538098024963250c48241cf02594c2898f0abd5d00600d3e573d39421395c34b1ca99 else 0x3e604ec458cb224580dbc2ac907e48d4ccf379518645d12bf139473815d87514ac934b4b14b0807b8ab315d45220db116829f81bd4b7028a0a309c4370c94d085c3e633148424d3457921c448c2c853672a14f8600f02531c801cb0b4cf95099c2690bdd167176ceab2cfce9c4fc01aa) else (if page < 25 then 0x3ec4071409c1f250a0ea2038c73a2a043e3457c5104c344250050f904a745700e3c5d70e583852c5cb363d90b281cec841430536f074c0f7040422c52ec330210cfcf2054066204d5af54842ff0c100cc0038f6d0d342ec4d5832936ed39008b891d331d4c5086caa2358c98a15b9172 else (if page < 26 then 0x3d98bc24ba4beb0110d9e0300d7b4f34ac304f931d52883de4df007930b0aec121cad120a02e7476478349842e42a0c23101f41d9409418252c023a4b4049f58c0abd0d98e93519417924f855943dcb131788947462c4f252c83c824e824721c0d231588c82320d14b4cf515e34a5468 else 0x2ea8e9803e0bcb48c0ea3004565d2a8c7743b18b37499c4ed304c957077056d4cf92d827985722978bb936485862c6cec7249136907681bb45281e8115010708e018d39452913f24aca51f51fe2980ecd3880b3b3f954b608e47e90a54f9a24207cc1f88c491391423554085524e499a)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x45a80161c294643dd4fb701dc0d1034801245714d03d014ce2528e63252ce2f0fb468b1a3068e1a2862f18b554c0fa83122c292620dfc6314bf91621a1d40020b88483f4109a211cfb418892ea48ac16e040084c3b2132200d8c3214e547851b4b81451162a2e4c0ff4968c112ef1231 else 0x50829d14c4514163c584303cbf93080c1605a92a9321805709fcfac3ae41f815b0caf26655d733981e43e901c7062122e02e15bd23e4ee25198f84199d4b44855459002c2eb13e0f7a00e8d9950141e311582970c64a3b4144b4f000529f477d29348484cf1c345600cb0f3c1438766) else (if page < 30 then 0x3847390618bf31e9819450608610bc82c9260c19c1638bad2ddc18f2600ae6368cab816248602d94235062c26c03cc0390b493a52e6849107882f93e3cc352f2859101305550fec9d1532058b0560bcd05f4c2126047c62a7c569012cbab070c97d2efd4c702b134250b0be756e8b82 else (if page < 31 then 0x62a189c67999ab67699b467ed8a6651d9156949984685187c611d933665d92e207c32820047c92068bf14fa12b83034159298850a30f08074de8bbd09c8bf72dec3492da463932b0b0f306c187442118a3dec29114dc53a071011f1458c00064cc2236445da09ac19f10e0bcc0fb83ec else 0x662595961c997765ad8d162618a5666d9a062c1a08628985b614988d620593a65499906595964683998661198f5646999d62e99fa6809a3263d186c625592d67499d467459eb67fd8d061b988c63a58616389a0763a9913662d8fa67659e765399356951932661d95366f99e0652586f))) else (if page < 34 then (if page < 33 then 0x70adcb47329ce96fedc69712dc4a71a1d0971d9c6a72d5c0971c9ceb7391c78738dcb87411c4073edcb672e5c387341c1770b1b5d6c79bad6f45b636e1db0f6c49bbf6bfdaaf6c09b896cedadd6969b8a69bdb8f6f41be06e4da5c6afdb0b6c1dbcd6e99b2566a9a30686d9b967a58f9 else 0x74d1dc8753dd6275cdd697849de675c9dbe770ddb376c9e1c75c5dba7711d8b7631d2d7635d7674fdddf75add527541dda7509db176f5d6a74e9d6e74e5de77669ddd7691de27565de47741d5374c1d637581e0a6fe5c1a7385c107135c137275c0b71ddbff7169c1670b9c217161c04) else (if page < 35 then 0x7fd206e801de577b95f077c81e3e7c45f3279e5ea17d61ec87bc1f6c7aadea97985e427a21e5d7c6de917c69e8579c9edb7cd9f037a75f177bd9e517b1df1879b9e5f7ccdecb798de7d79a5e3a7ce5e827c3de977bd1e6d7c39f2d7cd5efd7989eb57b45f127a7df2c7919f107995dd3 else (if page < 36 then 0x7f35fcf7f4602b7fbdfda81e60367fe2041812df947f79f957e09ff680ddfa581bdff27fd5ffb81c204e7e45fdf7f61fb57de20178125f967f71f7e7f75fe77f95fdb7eae0607fc5faa7f9a07a7fce01e7e4a07c7e19f878115fbb7f05fa47e89f9a801a02981a606a81f5f777e3a039 else 0x8239f847f1e0357f8208580820327ef601d7fc203c806a023808a052801603d809e0287f860098109fbc8086044803dfb68001ffc80e1ff97f16026804600e7f39fe280aa0557e62015800e0257df5fca7f49fd47f2dfcc))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0xbc37c9d090330274980e519c104ce0601a2288258c337623c4c82c0ee0687e0690447e8189b720c098880660fc10c978d72a64704006c2c61700d837316244cf18909e33c2381707e044628b91f032ccc8241580f8d9013 else 0x1de25c351b5268464298651e268c2303917803c0902017e1002103b10c02c4201c0aa1e8470be11009c859151708fca40de35201c3a8010120ac14832032380150051fa6904180e2280500b2410b2ac0358570042803a076) else (if page < 3 then 0x500404a146154714341161a45ac311792041fca390d2982bc448bb0ce0180f82e1f22348b852090490718502524109b02f0e6214069cf2705480510103c0000180801840cca8560f8060558ad38c084710e12262c84d83d else 0x970cc104174e38ba06a1c02203826616c2f84c0681bc508c61521680201505a3547b0e418e3fc199a614a0f05b04906c430118810dc0943904e0fa184ac0fe214480841a2342358288792005726c97b))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xb0280da6cfa74f014d7f3ebdd5425fa9ca8e32c565155bf6222d204d5278670a993fa68152a538a0c49e44a00710abe724c998f6a9557905aaa50e591435892 else 0xb21fcf8bfa66c4fa2b4059419bd1faf2ead3fa18457d28b9ab2078fafab5ce34ed3ff616eee647fa448c67fa79a4c5a00fd0faec31fad8a30d75faf11e6d366e) else (if page < 3 then 0x6f64fa73acf4085ffad9fafafa82fafaaefa880389bbe7fafafadbfafa32e942fafa3afa81fa2dfa7efafabdfafa123c2e65a6fafafaad63fa6b9a694df7d419 else 0xdecc4f29fafaa707fae1fafafafa77fa7ffafafafafafafafafa38e0a18584523e5cfafafafafafa1cc6e2fafab733fa0e37faf806fafafadfe809fa30fafafa)) else (if page < 6 then (if page < 5 then 0xfafafafafa3dfa97fa9dfa7beffafa391df9fafafafa9ffafafafaa2fafafacafafafa1afafa7afaa5b8604b83fafa21fafab0d661cbfac9fa23fa9e8eb394c3 else 0xfafafafac0fab4fafafafafafafafafafafafafab6fafafafafafafa17fafafafafafac2fafafacdfafafafa1b96fafafafafaaffafafa5db1bcfafafafafafa) else (if page < 7 then 0xfafafafa2ffafafa24fa7cfafa01fafafafafafafafa5bfafadcfa4e76c8c7fafa11fa35fafa053bfafa8dfafafafafafafafafa13fa10fafafafafafafafafa else (if page < 8 then 0xfafafafafa26fafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa98fafafafafafafaf587bafafafafafa else 0x5efafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa48fa else 0xfafafafafafafafafafafafafafafa46fafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa) else (if page < 12 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa)) else (if page < 15 then (if page < 14 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa) else (if page < 16 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else (if page < 17 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafac1fafafafafafafafafafafafafafafafafafafafafafafafafa) else (if page < 21 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa)) else (if page < 24 then (if page < 23 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa) else (if page < 25 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else (if page < 26 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa) else (if page < 30 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else (if page < 31 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa))) else (if page < 34 then (if page < 33 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa) else (if page < 35 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else (if page < 36 then 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa else 0xfafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa))))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x29c05e027003ee02f013801e9c052027003d380dc052027dc052027003e701780a404f780a404e007dc05e029013d08104042011c2041010804684042019008e1010806402304042019008c201d00c8046100f806402319088f902c80e40331804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580291804c016007001900b00500111804c016007002000c80580111804c016007002000c8050011320390108066c80e4042019e404201900acb815c02e0079701b805c00fb807c02e0079702b806402f2e03700c805eb80dc0320179700c805c00f5c032017003ee01900b801e5c03e01900bd700f806402fb807c032017f806402e007b205500c8056540aa015002ca81540320159500c805400b54032015002d500e806402bd00c805400b1002800c004001100700300111004800c0040011007003001110048014006001100700300111004801400600200088030011220510188046440a2021008c8808402200d91028804401f0804401e00d9e02f00f803e3c09e011007cf017804401f3c03e011007de01f008803e3c02200f003cf008803c00f7804401e007f804401e007,0xd860d570d2a0cfb0ccc0c9f0c710c440c170be80bba0b8b0b5d0b2f0b020ad50abf0a910a2d09c909650901089d0839080a07dc07af07800751072406f506c606980669063b060e05df05b105840558052a04fb04cc049d046f0441041503b1034d02e902850256022701f801c9019c016e013f011100e300b600870059002c0000) else (0xa0030010004101f00f0070030a0030010004101e00e0060020c104081040438208102080e704082039010e0810407a021bf03f80fc06ffc07e037017fe037017807ff80fc076037fc076037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc05f7207901c8066e40f2039014dc80e4052019f20390148066e408203900cf902080e4033e4082039014c101c80a40337203901b8067c80e406e019f203901b80a7901b80a40330407203700ccdc2533708ccdc2233605b01d807c03801b809802d6e037013805fb80dc04e017fc06e02700bee033013805e5e1299784665e1119701b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00efc05e027007d780bc056027bc056027007fe02f015809e521199484465006801c00c00520260120022500a801c00c00520260120022500a803400c00520260120022500a803400e00600290120022a40d2039014d481a4062029d20390148096a40d2029013e901c80a404fa4052027012d4829c052027e406e029013d380dc04e007,0xd500cec0c880c590c2a0bfb0bcc0b9d0b6f0b420b140ae70ab90a8b0a5d0a2f0a0109d209a309740946091708e908bb088d085e0830080207d507a70791077b0765070106d206a40677064a0634061e060805a4054004dc0478041403e703b8038b035e0348033202ce026a020601a201730144011600e700b9008b005c002f0000)) else (if page < 3 then (0x1bc09e04b007df027812c01f3c096047007df027812c08f9e06f028813e9a141a684de9a12fa684a69a119a68446980cc036014009a04a0220032980cc03601700a004d0250032980cc036017009a04a0220032980cc03601700a004d02200333409a04b022dd026812c08b9605b027812f2c0b604d025e5813c09a04bd604f026812ed813c09a04ba485069212fa484a692111a401a00b00500248118088008a403200b00500248118088008a403200d0058028012408c008c90348164093920690288127240b2051024e48164092045d20590248117240d2049023e4812408e045c9063812408f8e057023801eb813c08e007c7024811c00f9c092047003e3815c092047ae049023801f1c09e049023cf024811c00f5c09e049023d1422b9a0c50268117140aa045002d5026811400b940aa04d022e5024811400b8a0550248116a812408a005ca05502481166812408a005aa04d024811682137a084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020,0xbf90bcb0b9d0b6f0b410b120afc0ae60ad00aba0aa40a8e0a2a09c6096208fe08cf08a108720843081407e607b807a2078c0776076006fc06980634060505d605a70578054a051b04ec04bd048e04600431040303d403a603770349031b030502d602a70279024b021d01ee01c00192016401360120010a00f400de00c800640000) else (0x2b2147ac8516b2127ac845eb2115e106c81840b35806c01e00c005902b0150091b20590248067c8164092019f206102c8067c81840b2049f205902a8066c8154092019f205902a8127081640aa019c205902a8127640b205700cf902c815c033640ae04900cf902c815c093840b205700cd902b8154033640ae055024d5c25357088d581ac07602f01600ae04600b7702b811c02f550a0d501a807402e01600aa04400a7502a811402bd40ba05500aea81740b2055d3039815c0a76c0ae055029e881c40a2011e20610288047440e2051024f10288124023c40c2051024f10288134023840a204d008f1030814409b4409a049008f10288134093c40a204f008e1028813c0234409e049008f1028813c0934409e04d008f1028813c09b4f0a4d3c2834f08cd3c223c40de051027d380dc05e028013c09404600753819c06e02f014009e04a02353819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc09e00fcf037813c08f7c09e047007e781bc09e04b,0xc1a0c040bee0bd80bc20bac0b7d0b190aea0abc0a8e0a600a320a0409d609a8097a094b091d08ef08c10893086508370821080b07a70779076306ff06d106a306740645061705e805ba058b055d052f050104d304a504770449041b03ed03bf039103630335031f030902f302dd02af024b01e70183011f00bb008c005d002f0000))) else (if page < 6 then (if page < 5 then (0x5c423371088dc01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500184081c40d2051e206d0348146040e206d034c081c40de051e206f0348146040e206f034f103781b40a3c40de06d034c081fc0e206fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09f0207903881a7c81a4092029e903881a4093c40d2049014f903881a4053e40e2069024f90348194053c40d2065014f10348194093e40e2069032f9034819c053c40d2067014f1034819c093e40e2069033d8423361088f082040c2021e10308144043c206102c80878410206102cf082040c205de104081840bf5f0acd781bc07e030017c0b405600f6f81fc0be01fdf03f817c09ffc0be04f00fef81fc0be057fe05f02b813f7c0fe05f02dff02f816c09f5d0acd701b807c03001740b405400e6e81f40ba04dfa05d0268077740fa05d02afd02e815403bba05d02a8137e81740aa04dc205d02a8137e81740b604dfa05d02d8156e816c0aa04d,0xc4b0c350c1f0bbb0b570af30a8f0a600a320a0309d409a609770949091b08ec08bd088e08600831080307d507a607780749071b06ed06bf069106630635060705d905ab057d054f0539052304f404c5049604670438040903f3038f03600331030302d402a602770249023301cf01a001720143011500e600b8008a005c002e0000) else (0x17e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807dfe07f03780fffc0fe077037ff03d81bc0bf0207f03b817e040fe07b02fdf42f37d0b8df429b7d0a0df42537d08cdf42237c07e02000fa07a03a01b00797c07e02000fa07a03601700797c07e02000fa07403601700790207d02e80f7e81ec0ea05dfb03d81cc077f607f03d81cff81f40f603bfe07d03d816ff81f40f6073bc85c6f2149bc8506f2129bc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f207703a80e7c81dc0ea069f703f81dc06fee07f03b815ff81dc0ae037fe07703980dfdc0f207701bf903b815c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067ba8576e80f403e01e00ea06402a00d3d40fa07502afa81e40ea055fa07903a8157e81e40ea065fa07903a81cee2155b8853ee214db88526e2141b884bee2129,0xc890c250bc10b5d0af90aca0a9b0a6d0a3e0a0f09f909e309cd09b709a1098b0975091108ad0849081a07ec07bd078e07600732070406ee06d806c206ac06960680061c05b8055404f0048c042803fa03cc039d036e0340031202e302b502860258022a01fc01e601820153012400f600c8009a0084006e00580042002c00160000)) else (if page < 7 then (0xaf054829c10f6e0af054829e020e10608287841820a1010f08284122021e10608284123c20c10508267841820a104ef0828413a091e1060828413fc20a104f8247601700a004c8258110018d805c028013209404400635c16e09700beb825c10e017d704f825c10f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09f04c825e7412a08500aea827412a0859d04c825410ba00b0050024411c08c0446802c012208e0460220021a00b0050024411c08c0086802c014009104602200216209104780468412208f008c8823c11a011cf057827c11f9e0af047821f3c13e08f043d7827c11e087cf057824411f9e09f048823f3c12208f043d7824411e0879f048823c10f520910448216040e2061020c081e40c20418082040f20718103c81c4083020790388186040fa071020c081f40e20618103e81e40830207d03c81c6040fe071020c081fc0e20618103f81e40830207f03c81c6040fe07d020c081fc0fa071bf85e6fe171bf8506fe137bf84a6fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03e,0xc800c510c220bf20bc30b940b650b360b070ad80aa90a7a0a2409ce099f09700941091208e308b408850856082707f807c90773071d06c706710642061305e405b505860557052804f904ca049b046c043d040e03df03b003800351032202f302c4029502660237020801d901aa017b014c01360120010a00f400de00c800640000) else (if page < 8 then (0x1820bf05c82c70417e0bd020e082fc17a0b9ff05f82bc07ffe0bf057827efc16e0af01fff82fc16e0afff05f82ec15ffe0bf05d82defc1760b7057e082fc13e03fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057e082fc17603fc105f82ec15f820bf05d82df001720b605a02a0130038f806002e416c0b404c00e3e01720b605a02a0130038f906082e4073820b904c80e7e41820b904cfc83041720a9f905c82dc153820b905b80e7e41820b905be082e416e099c105c82dc153820bf05c82dfd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b805b829812c036bf05b825c06fee0bf05b829ee416e0b3053f982ec16e0b3be05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef05f82bc11fde0af053823efc15e0a7047fc83a41720a9e805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a404400a2e4152089014f482a414e029b9054829c053720b7054829f9c16e0a7013db82bc14e027a9053821c04fce0a9053821edc1520a7043d782a414e027,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09d80982092c08fd08ce089f08700841081207e307b407850756070006aa0654062505f605c70598054204ec04960440041103e203b30384032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x3bc19e0c7047ef833c18e04fdf067831c11fbe0cf065823f3c1960c7027e7832c18e08fef067832c18fbe0cf065831fb01b80d0066832818808cec06803341940c40460133b01b80d0066832811804cec06e034019a0c40460133341960c5026f5833c19604beb06d833c1979e0cd065812fac19e0cd065ed833c19a0cbe106c8344193d00d8068032418c0c40447403601a00c90630310091b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024748344192049e90648314093d20d90648317441920c5044f483641920c7d1064831c113920c70628127a41920c7062e4831c10e047e7064831c10fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fce0cf064831f5c19e0c9063e6831410a045d5066831408baa0cd06282172418a085022f2832418a085d5064831408baa0c90628217941aa0c9062e6832418a045cd064831410bca0cd06483175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02c01400408003041780b80580280081820b10508106020c105e82e70417e0a1020c041820bf05ce082fc1720a1,0xe360e070dd80da90d7a0d4b0d1c0ced0cbe0c680c120bbc0b660b370b080ad90aaa0a7b0a4c0a1d09c70971091b08c5086f081907c3079407650736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f024801f2019b014400ed00be008e005f002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xe106f836c1aff80dd06d035019809c02e70837413a05dfd07083740bbfa0e106e8277841ba0cd02ef0837419a09dfd070837419bc20dd06a8177841ba0d504efe83841ba0d5e106e835419bfa0e106e836f841ba0db066f083741b60d5f907083640b3f20e106c8267841b20c902cf08364192099f90708364193c20d906a8167841b20d504cfc83841b20d5e106c8354193f20e106c835f841b20d7064f083641ae0d5f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81bc0d806b831812c056f706b834c0afee0df06b834f7c1ae0d3063fa03701b00d506903100a9b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9ea0dd06a8317541a609502afa83541a60c5f506e83541a7ae0d5069814fcc1ae0d5069ed835c1aa0d3f006883381980c80480143841a20c9028f08344192091e106883340a3c20d10668247841a20cd064e8833c192051e1068833c193c20d10678337b81bc0d0067832818c08eee06f034019e0ca063013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04edf067823c09fde0df067813fbc1be0cf047f7833c18e04f,0xe300e010dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09d009a109720943091408be0868081207bc078d075e072f06d90683062d05d705810552052304f404c504960467043803e203b303840355032602f702c80299026a021401be0168011200bc008d005e002f0000) else (0xfd07c83d41e7e20ee07603a01a00b00384001e20ee0760340160070f007783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bffc1de0e7037ff83bc1ce0afff077839c19fde0eb05781bfbc1d60cf057ff83bc1d60aff1077833c15ffe0f107782bfc41de0e7057f883bc1ce0cfff07883bc1cfd20c905481a7e41d20c9054f883a4192069f10748324153f20f10748327a41ca0c9054fc83a41ca0c9f10748394193d20e706482a7e41d20e7054fc83a41ce0c9f1074839c1930007083781b80d80680282000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1010708364143010708374143c20dd0688286020e106e8347841ba0d9050c041c20dd06cf0837c1420618083841be0a1e106f83440c3c20df0688286020e106f8347841be0d9050c041c20df06cf0837c1ba061e106f8374143c20df06e8347fc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067f0837c1b60cf,0xd540d250ccf0c780c220bf30bc40b950b660b370b080ad90aaa0a7b0a4c0a1d09ee09bf099009610932090308d408a508760847081807e907ba078b075c072d06d6067f062905d2057b052404cd049d046d043e040e03df03af03800350032102f202c2029302630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x10107f83841030107f83841830107f83c41c30107f83e41c30107f83f41c30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f837c17e07fff077837c17ffe0f707782fffc1f60bf03fff83ec1ee0bfff07d83dc1bf0107f83dc17f0007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83d41da0ddfd07d83d41bbfc0fb07903a81b40ba03d7f83ec1d60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83d4172079f907a8364173f20f507482e6020f907a83a7e41ee0f505cfc83dc1ea0e98083e41ee0f5ff07b82dc0effe0f706b82dffc1ee0e705bff83dc1e60b7f907b82dc0eff20f706b82dfe41ee0e703bfc83dc1ce0b7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc1affe0f907b83ce020fd07c83d7e01ea0f20720350168074fc07a83c81c80d405a01d3f01f00f50720350168074fd07a83540ebfa0f50728357e41ea0d503afc83d41ca0d5fd07c83d41abfa0f907a8397f41ea0f306afc83d41e60d5,0xe6d0e3d0e0d0ddd0dad0d7d0d260ccf0c780c210bca0b730b440b150ae60ab70a880a590a2909d2097b094c091d08c708980869083a07e3078c073506de06870658062905fa05ca059b056c053c050d04de04af04800451042203f303c4039503660337030802d902aa027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x7ec0f5f903c7dc0edf503a7c41e1ef0777bc0dde90747840c1df06f7741b9dd02e7641b1d706b75c0add506a7540a9d30297441a1d102873c19dcf027734199cd02672c095c902471c18dc7023714189c10206fc17dbf01f6e4171b901c6dc16db701b6d4169b30196bc15daf0176a4151a705369c04da10106641319704b65c02d9504a6540299104863c11d890044001fe0fe07e83f01f60f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681ae0d406983401980cb065032018e0c44041fc0fc07c03c01800808083841820818083c41c20818083c41c20c18083e41c20818083e41c20c18083e41e20e18083f41c20c18083f41e20e18083f41f20e1,0xa6f0a590a430a2d0a170a0109eb09d509bf09a90993097d09670951093b0925090f08f908e308cd08b708a1088b0875085f08490833081d080707f107db07c507af07990783076d07570741072b071506ff06e906d306bd06a70691067b0665064f06390623060d05f703ff020701b001800150012000f000c00090006000300000))) else (if page < 15 then (if page < 14 then (0x9402a0058a009002e802400b0e00785002f002f02377ec4358ff02d00fc034fc05a01f0069f00b403c00d3c016807001a6b02d00ac034d405a01500699c0b402700d33016804c01a6402d0090034c305a00d2d0086034c005a01000696c0b401b00d2d015c0340175a02a0068028b405180d2d0068023b404c00d00316809301a5a0240068010b404580d2d006800be106783040c204f020e7833415e04f02680bf841820af030810405f9e0c1057813c08202f80832c15208102580a7841960a9030812c053ea0c905481d4092029cf06482a409e049014e6832415204d02480a72c1920a90258124053820b7054810406e029e106482640c204900ce782a412e04f014805f2415209702480a402fc20c104a8184082015c9054825409202900af0833c12206102780478419209103081240239a0c90488134092011c905f824409203f008e782bc12204f0178047e415209103c80a4023ea0a904881d4052011e105482440c2029008ea82a412205501480473c15209102780a4023920a90488124052011c5054824408a029008d982a412203301480472412e091024805c023008403fe0fefe83f3fa07c,0xd600d400d1f0d010cec0cd70cc70caf0c970c680c390c0a0bdb0bac0b7d0b4e0b1f0af00ace0aac0a7d0a4e0a1f09f009ce09ac097d095b092c090a08e8089f0856080d07c4077a073106e8069f0656060d05c4057b053204e904a00457040e03c5037c033302ea02a10258020f01c6017d013400eb00a200590042002c00160000) else (0x710368137e81c40dbec0d604bde06b025f981cfd816c0977c0b604bba05b025df02e816fe80f403bf408203d8203d00efd01e80ee080f4077f80ec057c4062011e2041018c10188047880c4053880a40230406202982031017e202f014f681b6f407bb401bb407be8037680965006fa025da02bac01be80aeb012d580af580bc057d80bc0574a025a404a005be01f00bfc02e00fba01d00aed816eec0773e01f9d00ec680366803400b3402200de804401b100680163809c00f1c02e0079c02e0078e00f003ce00f003dc01e0078e009003ce009003dc012007f004801e2809400b1402a005,0x72b070a06e906c806a7069206710650062f060e05ed05cc05ab058a056905490528050704e604c504a5048404630443042e0419040503f103de03ca03b703a40390037d036a035703420321030102ec02cc02ab028c026b02560241022c0217020201e101c001a1018201610140012000ff00df00c0009f007f0060004200210000)) else (if page < 16 then (0x1e20b1048e082c4123620a9048e082c4153620af048e082c415f620af054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ed058d88236f4163da0abab046de82aeac14b620abeb05782aeec15e0abe50528217941520a5a905282177c17e09fdf04f823efc13e08fdf04f825efc13e097df050827e8413e08fa104f825f7414209da104e82576817409e04e0248115b609fbb04fdd82767c13b9a09d046e6823410b3a08d042e6824411b2208d042e3829c10f8e097043d3825c10f8e08f043d3823c10f2e08f043e3822410f4e089043cb822410f1e089043e2825410b8a089042ca822410b1a089042e1028812408a04302121c10bf40da04d,0x7fd07db07b90797077507530731070f06c606b1069c06870672065d06480633061e060905f405df05ca05b505a0057e055c053a051804f604d404b20490046e044c042a040803e603c403a203590344032f031a030502e302c1029f027d025b0239021701f501d301b1018f016d014b0129010700e500c300a1007f003600210000) else (if page < 17 then (0x7702f815e0a604700bb4014009104702200214e077831c0dc05e02b814009e00ea603a01b00c906302200d805c02a814009a0480064001fe0eb06f02f815e09e04e024811407eff07d83ac13c09c049022a220f003881b80d806802800c3241840a204c8248114089bf03f810007f03d01e40dc05e02bff83f41f609e04e0248115f40be05e02ec1640aab803c010007f03881ac0a0030be05802bc1540a603f81c40df0006082f015e0a003f80fc06f7e07f03841be0cf04001fc0f406e01f7e83841ba0ba04f024811500070836c1b00d00500182900c803c81a00ae05002781240110007883a01c20cd05801c3b81b40be05802bc14c09e04e024805d2805401a00700290130023701a00cd0650310099ee0f3059fb83cc1a7f60f7079fa83cc167ea0f3069fd83d41e7ee0f5079fe83b419bfa0ed072f883b419bfa0f1076f883b41cbda0eb066fe83b41d7e20ed075fd83ac157de0eb065fd83bc1d7ce0c7053fb839c14fde0e7063f4839c14fee0e9073f783a41cfca0c5052fa839418bda0e5062f903a81cc0e4061028bcc1d7d60e7fb06d834fec1be0dbdf06d832f741b60d3fd06082f70417a09dfd05e82ef0417a0bbfb05d82afec17e0bbbf05d82aefc1760b3,0xe2f0de60d9d0d2c0c870bfc0ba60b420aec0a7b0a2509dc0978091508b1083307dd0786071506be064105ea05a1057f055d053b051904f704d504b30491046f044d042b040903e703c503a30381035f033d031b02f902d702b502930271024f022d020b01c201ad0198017601540132011000ee00cc00aa00880066004400220000) else (0xec07503701b40cd062030811808a026012ae01520a604401e40e2069fd07d03d01d80e105e01f3a01700a90530220051e20e806c035419a0c90440122000ff07083701ae0a004c8182900c803c81a00ae04f02480640234c06601b00b804d02481100230007e83841b00cd06482800c1fe0e106f82e81380920454001fa0f707982ac0f9fe0cf05f02bc14c02e007f403081700af054828812408a04400a3a01700b0054829010e028d006782bc12208c0440043241840a90510248114089e806c033c19a0c904402140910007e83e81c20cd05e01f2000ff07b03981c80de06102f815e0a204f027012408a03f7f83ec1e609e04e02481157007801c40dc06802800c004bc20c105f02f01700b00204001fa0fa07a03700f9bc0be050027c12c08eff07e83ec1c20a10490244115400600200082038018008001bfa0e106f03601a00a00306c03401920c606202a409140060020008203e01c00831814c096047022010ff00f004001e40ec07403881b00d005001c00c3f41f20c105c02c0140040ee06f033c194089043813b7c1b80cf066831016204c8003fc1820bc05c02bc0810007f83e41ce0d806482e00f14806401a00ae0500248110011c20dd06a82e813c0920455f01f808003e81e80e805cbe03f010007d03d01b00aa03cee05f02bc11c08904380ba000fd07a038419a0bc03e7203501900c506102100aa0498003841bc0d806682800c1dc0c705f02bc10e02ef507283401920c60440123f81e00ef076839819c071027f6037019e0cd0620230099ef03f81c7fc1f60da04f027012408a03dec03401920c604401c40d2029c9061028812409104502273c1840af051024811e08a0427740fa055cf061028812409104782281090007883b81d00d00386102a414409204882281134c064831410a06c02e01540a004d0067e83e41ea0ea0730308145ec0de06c035c19e0c904b015a000ff07d03d819e0be03f4001fe0eb06f033c17c09e04e024811407ef207883bc1c80c2057828bf41f60eb04f027012408a,0x173816ae1658160215b9155614f21481141d13b91363131912c3124611f0119a114410e1108a0fcb0f750f110ebb0e710e280dc50d610d0b0cb50c5e0c150b7e0b280ad20a7c0a2509c1095d090708b0084c07f6079f073c06e5069c064605e3058d056a050704a4044e03eb03c80365031b02c5024701f1018e013700ac00560000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0xcc463905d00eb3018dc17403ac7060f05a00d31b1834168034d1065f061010b771b141b405acbc637c1c5d3c185d193445f93045d8143e38103e1f88777f00ee7ba1c9e1c2d3b481100088003e41d00e106a82e00f0075e106e035c19e0cd05002640c11804c01600700370100064022007bd04e8100069a00cf057828012208c0085f81fc08003f81e80dc05e01bc6013003801b807c0320140088022f80fc04001fc0fa07402d81570417e0b401b00d005dfe0ee070833c19a0c6047013be01d00c005a02c01520a404c0220070028a403200d005802a8140092011002fc03c010007903a01c40d806802c0140070030e5813c09b3a09502a00d00311804c01600ae0380100064022007f9074035c1a00cf0648220091d00d806b833c19a0c90620123a01ae0d506483101100870247c83a019e0cd06483081440990490228091d00d806803241880870244001fe0c105e02bc140040f907083701a00c906082800c1f20e106082f01520a00207703b415e0a604700bbfc1f20e106e03601a00cf0307f83b816e0af053023805dfe0f907083601ae0c604b015bfc1f20de06c035c18c09602b7402bc1520a4044021c0517007802000fa0710340140061e20c905002441180880085c01e008003881b00d00490180046800c0040010407803800c8047581a27c41dc0ec0680324152070ff07083701b00d00500182000f1074034017a070f907883841b80d805002440c1d00b805b82bc1520a40147083341780a004e8252000ef07083601a00cf06382800c10007c83c419a0c905801c2f80f907a835410007d03601700797107e02000fa07a03a01b0079c20d505e028013a085,0x131412e212b0127e124c121a11e811d011b811a011881170115811401129111210fb10e410c0105c0ff90f880f590f030e9f0e2e0dca0d810d1e0c940c230b8c0b690b2d0abc0a5909f60993090908b3085c07f907a3075a06f706a1063e05db0585052104cb045a03f603de0388033202e80285022f01e60175011e00ad00490000) else (0xc105e02e01600a003f80fc05fb00c105b82801320880438063d41a80cc0628308108055026f4c0ae055f407603a01ca0c40527f82c015e0aa053023805dfe0b705802bc15408e04380bbf41ea0ea07303541840a2ff06c035c1a40c604b015bfc1fa0f4076037017807ced06802801220880087e83ec1e20e9064830814409e04e0248115fa0fb07303901840a204f027012408a9b83580ec05e02c015c0a4016d7068033c1920c404c8220091d80c505e02c0154085aa03500e805c02c01540120058003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f3841be0b402b01380699841b40c202d010b701a00cd05881540920458003e01820bc05a02c01500a004c01000715d03901a80cc064021008ab207203501980c80420115140e406a03301900840229381c80d406603201080451107901e80ec07403981480651103600f006002a01200328206c01e00c005402400644413c05e01f008003e01600750413c05e01f008003e0160074a413c05e01f008003e0160075c413805c01e008003a01400644410c046013005801c008003d3c10c046013005801c008003cbc10c046013005801c008003ca410c046013005801c008003c6410c046013005801c008003d5c1080440120050018008002c441080440120050018008002d041080440120050018008002dfc1080440120050018008002ca41080440120050018008002c641080440120050018008002c3420583400a10c88120d002877038d05e02e0078038e486d20b001871836305800c22f10d41b00588b843306c01636819f82a8055b10ce415402acf862a0a401267030f05000824d83b80dd3089320ec0366280960470230110016007003001130c1e8074ba45a7051027804401eba05a7051008aaa022810800a0025540450218014006,0x14cc1469140613a31380133712e1127e122811d2117c113310a9102c0fc80f650f1c0eb80e2d0dd60d8d0d4e0cf80c6d0c160bbf0b680b110aad0a5609ff099b093708d3086f080b07a7074306df067b061705b3054f04eb0487042303f103bf03740343031202e002ae027d024c021b01ea01c50193012100fc00b0007e003f0000)) else (if page < 21 then (0x2aa02a414e08a017809c015aa0c9052023011008500aff83f41ec0ee06f02f80fd820be05b82ac132040010dc01e007d03881a00c20500186e033c19a0c40558132e00f004001c40dc0680285d82dc1600af053023805dc0c0e406a033019220090028008002200e0047982f81700b7053025806d0007083781b00d0010806402398c185920c505a013408a034f1066828012208800874036019a0c906102881400920488228090010e2832410b7e07f02000fe07d03b01d40dc05e02eff83e41e20e806802bc0e17e07f02000fe06e02f015c0820379402a00d003d01c00a4011fa0f107403841a00b00387702f81760b0057823805de20e806c033c1920880438123fc1fa0c105782800817807c02000f2074034015c071ae0c905b829811c088043ff83c41d80e106802c015e070f606c034818c0b404b0158069fc0b4057010407e034a603300d805c027813408800cff06d030417e09c049022a000da06082f01600af050027012408a0206d030417e0af04e0248115d00d806683241840b0051024812208a0440120021aa0d0066832418c09904401234017a0a004882200217807c02000fe07903a015c0aa038d0058024411c0880428043d01b80db06c035c1aa09402a7f83f41f20f407602f013c09c04902280f9fa0f907883a01a00b003853819c06e02f013c09a0460077f83c41d80e806802c00e1fc0f807303781b00d706302d812c07602b7d03b81d80eb06502ab4019e0af048822010a010cf064829812c091044021fb817c0b7057824410e02eee05f02dc15e08e04380ba980cc03601840aa0500268110019d00d806783241220880438122e01600a9053022010a028cf06483081600a2050024812208a0440042fc10007f03e41e80e806c02000fe06e02f010406ffe0fd07d83981c80c20517403601a00c905002441100870240042000f107603a01920910387f83e41ee0ea0720308145f20f207503a41920c20517b03b81d00e7063029b10148094046022010bfe0f207883bc1c80c20516b83241700b70500264110018,0x177a172116cb1675161f15bb1572151b14c51486142f13d91375135d131412cb123412111193113d10cc1075101f0fc90f660f1d0eb90e630e000d9d0d540cf00c9a0c0f0bb90b150ab20a6909f809a2093f08b5085f07fb07a5071b06d2067c062605d0057a050904a6045003c6032102cb024e01f701a1014b010200b900630000) else (0x2500a801c00c0052024007802000f3605b01fc0ec04101c00dc04c016ee05f02f415e08e0177f83f41c20de06c034019a060bc03e010007f03c81d00d005702ad5408802b813c090047822806002f01000440140088003f41f40f907303701840bc05101f2800c004001fc0820370148083b81da0be057823805dd00d806a83341920910440123a01840a9053029014409204882280511004801340920300100044011dc0be05802bc15209104380bb3c19a0c20548288140092048822810f4d07e02000fa07a03a0173f01f008003e81e80f207603a01b00b003c01c7b03781ae0d506302580ad0007083701b00cf0500183e01e008003c81d80e206c03401600a00380187f03c010007f03b01c40d806102780f8061c20dc05e0274132085d706a82e016e0a004c8250031820bc05b82c015e0a004c8103f41f20c105802801320408c02600b003801000640280078003e41c20dc06b834019e0a0ff07e83b81c20cf05b827813809204501fb8181f40f2075035019b401840af05102801240910450220021a00b005002441100850084001820be05c0280081c20cf057828012208c0087f83f41f20f607403601aa078fd07c83d01d80dc06081f25c0ae038813c07c03001780a8023a00af0500244118088043fc832416e0a004c822010e018d8068032418808803881a40536004001fc0c205c02b81540a0020afe0b401a44012005002480c0040011002c001fa0f907a03701b00c205e02e01520a203e01e2980cc03e81b00b605002781340193605b01fc0ae03e01c00dc04c019f00600240100071034014008203801800800220088003f41f20e106a82ac0f90007f83e81f20e106b82f80fd5502900c804501a00b0050027813409201100500239816c0b4057029c10c034ee06882c015e0aa053021809e02e008db02a00ec03e01c00dc060029013009002c008e106682c01400910440042aa04a015008a03400e005e0290050023e01e008003c81d00e206e03601a00b00380187c83241840bd05c02a414409204500a3fc1f20c105c02c014009f0206402a013009004480237817c0a7050027c10fb00c205c029c1440a004c825812408a00c5540880240114061028013c0600190088028011550220090045014009e0300100044014008b805802a414808f04380a3f81f808003f81f40f407403701780b803eaa808a0148064014009,0x1b1a1aa91a3819ef198c191b187417f61792174916e61669160515a2152514ce143713e1138a12f31269122011bd115a110410a0103c0fb20f660ee90e930e490df30d900d3a0cc90c730c100bad0b3c0b170ab30a0e099d092c0888083107cd072606d0065305bc056604e6044f03d2036f032602dd025301b9012c00d6004c0000))) else (if page < 24 then (if page < 23 then (0x74030416e0a9053022010b1004801c409a0200088023681820bf057827010fc20cd05802801220870087b83c01d20e406402a00d11804c01840ae03801b8080032005fe07803981bc0d0067833418c0ae04701c409c02fc005401f40e204902080e005202401000223009802b80e004001900a0022980cc03e81c40aa0500268110019b00cf06683241880880438123c018009003c81c40a004101c00c00520200088022220c50420154048019006002000bfa0f907603701aa0c103e7403601a00c905802a412208804381200500108003f41f20e106a82f81600af05302380f802eb803c0100071036014009e02fe806c03341920c60440122000fd07d03e41c20d503e5e82e01600a905302200515c071028013c07c03001780980400110060023a01c20d806783241100870244001f20f4074036016e078fd07c83a01b00d506082e00f17007802000fa0710370140061550220090045013c0600200088030014008d5068032418c08803c81a40535008403401100700300148050018008002f0835419a0c90588132e00f003c81c409a04902080c3841be0cf05d027012408aa003000fa06102080e0060020fd07c83841aa0d00500183f41f20e106c033c19a0a00304a015006801b80c00520240046c035419e0cd0648318110048eb067833419208c0428132900c803401600a0049022001e200e106082840a001100700238419e0c105b828013e087b604c025c12408f043005ba01c20d706803241100870247083741b40cd05d027812408ae106682c014009104702225c0ae03700f806002f00b801e3009802a812407002000c80163009802c00e004001900b0017fc1f40ec075832815fd00b805782a4148088043d000fe07d02080e006e03001050018007d03c810406002000cc6013005501c00800320160044001fe0fd07d03cc19e0be05e02ec0fc07cb805782a414808804380a2900c803401540a00490230023f41e40ed07303081455502200ee06f034019e0c60480238114030010004401800a0044001fa0fa076037008203dfd07a83c81da0e6061028a000ff07d03d81bc0af03f50018007d03c81040700300107c83d41d40e606a8308145fe0f907403841b00b805b81e3fc1dc0bb05802bc11c02e,0x19a3194d18f618ad18571801179016ec166215fe158d152a1486141513bf13281290122c11d6117f11291092102f0fd80f750f110e840e210d970d4e0cea0c940c300bda0b770b130ab00a5a09f60992093c08e60883082007ca07660702069e065505ff059b053704d3044803f2038e03450277022001ca0173010f00b900560000) else (0x3b01c20d5066832412204c8c8300150080034010407002900c8047f41c20d806a83401820a00305c01e008003881b80d004d0187e83841b00cd0648304140060ff07083041780af0500103e01e008003f81f40f2071034015c0aa030017dc41f008003f81e40e806802b8157fc1e20e807083401600af0385e01f008003f81f40f205702a80e2f80fc03e81e40aa04d020ff83f41c20de06c0354140060fd07883841b00cd0500183fc1f20e8070836016e0a903c5c02200f004802000e206e02480c0040019008d0018008002080dc05e02000cdc01e008003881b809a030008ca015007102480e00600290120067fc1f20e807082dc1320788003f41f20e106a82c40f9fe0f907403601820b805b81e2800c003e81c408203e01c00c2e20ae04801b80a003e01800bc02200e0045c01e007f03c81c40d806801800bee00f004001c40d004d01800476017009904a0220082021008d301980c503e81c40aa0500268032000ff070836019e0c90500183b819e0be057829810e02ef004801c40dc06c03401400600110070030011fe0f907a03a01b00b803c7c03c015008003c81d00e206802c01400700300148022f20a803681a00700300148022e00f003c81c40d806102800c0053fa0e106082e01600a00206382d815c0a7051009b3012006c02e014009a0440180080022008ce05f829c11e08a043003af00f804001fc0f206f034016007e038f006001f40e206803081400820380180082000fd07a037016207cb803c00fa0710340184060011f806002000fe07903401600820370106802bc12208c044021c0217007802000e20680308134061fa0f907a037019a0c103e7702dc15e08e04680bbf41c20d0066831011804ca804201a00aa04d01c00c0052019006002000b1804c01e40ae03801b8064028008e1064830417009904b02200311006802c014008c044014006002000880300115502820a804501a00a0038014808002200c0057603841aa0cd0620244099e00c005402000e2068028010407003001480800117106002a010006802080e00600290100022aa04a015008a03401040600290120064015fa0f907083341920a00305c01d20c905482000e204d008f403601920c4047821c09170074832415208003881b00a0030e8070836019a0c904402140919a0c906102a4144094049022810b5502500a804501a007003701800a4014008,0x1b3a1ae41a661a03199f193c18e6184f17de177b170a16b3165015fa159714ff149b143713c61370131912b6125211c7115610f2108f101e0fba0f640ecd0e770dc60d620cf10c9b0c520bc80b720af40a6a0a2009bc093f08e90885082f07e6079006f906880625058d04f3049d03f9036e02e1028b022701d1016000fd008d0000)) else (if page < 25 then (0xff07c83841b00d006781800ba055026e402400d005802a8140092030010004400b1107802000e206e03401422009003681400600110070023c419e0cd0500244110087f207883a81c80d806803241840a2044021c0919008603401600a0049023009802c00e004001fe018007d03c81d00d004902080c0040019da05b82c015e0aa053027012408e04500ba9c0ce03f81b80ae050027812401d0007083781b80d004c8183c015c09004001c40a004f01780980400118003fc1fa0f207303901b80bc04281f33c1920b7053026412408a043803eaa022810c0840027603841b60cf0668230099ee0b703c81dff81e008003f81d80e206e02f013407c030008e002b810007f0388104070030017809804000ea6032418a08503881700aa04d008f8030015c08003f81c40d004101800bc04000ee906482a41200800388134060020008803ae00f003e81c40d005002080c2e00f003e81e40e206802800c2000ec07083701b00d0067833411e08c0300133e01e008003e81e40ec07103401600aa0500187c030010007d03c81a00aa0410180080033f00f006002000f207403881a00b005002080e0060020ff07b03601ae0cf06482580adfb03f81f6200cf047821c060020008803001111043015c08c02600c8038010007a082180ae0460178098032011004001fc012008003881a009a0200088023841be0d705d027012408aa082700fa05501e008003a01400678030010007d03c81c40d005002080e0060020fe07803981bc0d0067831815c08e037013bc018008003f81c40d005002080e005e020a603300fa07102a814009a00c002f8030010007f03e81c40d004101800bc041e40ea07483241840a905157e2aa824b901a80cc06402d010807402200f0070015fc0fa07b033019008402200f00700151604b015806c01e00b801a2809402a00d00380150027603701a00cd04482140997c0a603f019808003e81b00b605002680f00195502500a804501a007003701800a402200a8003f41f20d506682f00f97103600f006002f013809001e00cff07c83041700af0500102000ff07e83d81dc0e6072030817c0a203f46412007102680800220089b82b80dc03e01800bc04c0258003e01e20e906483041780b4058028013004001c6d030417a09e049022b2012006802c015409a0490180080022008ee07083741b40cd05f02c015e0a604f024805ddc0b705802bc1540a603f810407f840b805802a41480a2049023c1140840147c03c010007d03c81c40d005502480e00600118003841bc0db0680334140060,0x1d241ca71c1d1bc61b621b0c1a7519de195418ca18591802177816fa168a164b15f515c6152f149814271390130612a2123e11a6110f10850fd40f710f4e0edd0e6c0dee0d7e0d280cb70c200b960b0c0a9b0a1109bb0996090d0891083a07e3078d06f50668061105a0054a04bf04680404035f0316028c01f5018500fb00640000) else (if page < 26 then (0x3841b80d8068033c19a0c706202800c004cec06e03401880b404601300690007e83e01b80d405e02d01520a503e01e6dc16809904b8158069710420110048014008802000bd80ea07083041780b8058029c14808c0450102980dd06601b00aa0500268016fc16c0ae03f80ff9c1520a705102481140848003fc1820bc05c02c007e037017f803a41920a904802000e204d010004400ffa0f907603981b80c2060828813c09c04902280f9fa0fb07c83d41cc0c2051027813809204553819c07f03881840a004f023003a000ff07c83981c80de06102f815e0a204f027012408a03f5201900b403401600aa05001a004400b6808604200d2e00f003f81e40e206c03400bfc41c20a0048822010a0108003041780b805801fc07e02f88820008203e01e00e0060020aa8171064024011406802a81400920300100044015d20a903881a6f00f804001e40d005701b8067041780b80580280102079038d540880240114050024811c060020008802bb81b40c105d82c015e09c049023811402ea483c012008003881a00a00200088023c019008003881a00b004d024804400be009004001c40d805002780bc02200c0047c83c01c20dc06603201820a004c82400c0050aa814d045021008802400a00300140088003681820bc05c02bc14009c049022ae20ae04801c40a004f01f00bc022008ff07c83a01b00d706082e00f1e20cf06102881400920488228110010fa075833c1940bd057f8030010007d038814009e04101c00dc05f4c06601f40aa0500268124019f00f007303601a00c906302a011007903881234019e0af0500244118088a4032018a06802c01540a0049003ff03c015c08003f81d80e205e02800f806002f0135c025c0f005702000e204f01f00c005e011d8a0da03901a80cc06402d7f03c010007f03d01d80e206e036014007c030ce04f024011e0860278047fc1f20e807083601700ae05382180f0026ff07c83841b80d806783340c140060010407c03c01b8064023fe0fa070837c17c0bc05902a81380920455241e00ae03881b80d005001b80c005e00ef006002b810007103701b00a004101f00e006002f01378032010007903881a00aa04d0248044011f00c004001fc0f206802a810406e020be05501a808003e81d00d805b02c015408803cb803c0100071036013c05e011f807802000fe07903881a00b005002780e006f7807c02000f206802b8154070037e106e03601a00cf05d02801380920450183fc1fa0e6072038419a0c205e02880f9fe0fd07083701a00cf04c8182920fc04001f40f406c02a80f38419a0a9050024411c088,0x1db61d2c1cc91c3e1bf51b911afa1a961a5a1a0419931909186517db176a16ab162d15fe159a154414e0147c13d513a6134212df125211c8114a10cd10430fac0f2c0eae0e300dcd0d500d070c7d0c190b820b2c0abb0a17098c0933089c084607bc075906f5066b05e0052f04a504280390032c02950224019a011d00ba00560000) else (0x3c41c20d806a82d01520880430120069e20e106c03541920a9044021409111043011806e02900c8038010007e106f82d00fe07903b8138069fe0f107603841920a90387883841b00d706482a41100870245a021c068004fe07b83c81cc0d605b7f83b816e0b005782a814c02ef807802000f207403881a009a04901c00c0033e20e106c03241880a90440122e00f9070833415208003e81c40d00500187f030010207d038f80300120080038812408202900c8046000e106a82d013c09c04902280fc07c03c00d2d816809204300d00520278802bc11e08702800c002200c00478030010007d03c81c40d006102080e00600118003f41f40e606e03541840bc05101f3f41f20e807083601aa0b803c5b02d0082039014dc01e008003f81c409e04d0180046f81680b0055029811c03401776037019a0c405a023009c04c01a7f83841b00d506082e01600a004902280c0040d806a832416808804381c40a204801a0046e00f004001c40d004d02480c3c41c20d806483181520880245a021c052025fd07c83b01c20d506081f220090028013c05e0110060022b812006e02800f805e02600880380180088003841b00d006682fc1740a004e0248114060880240060025010004401c008f107082d014008804300d00214806401a00b004f0248044010007ae04802000e206c034014009e03e0178044011550220090045014005e0200088028011d00d806a832418c08802c81175016807d03c81d7901a80cc062828813c09c043821009b7e07f02000fe07a03b01c407c02fe806c035419e0cd0648318111600af055029811c07f03881bffc1680b0055029811c03401774036019e0c906202200918d41b40c205d01fc0fa07b03301900854d07802000e206e0360140061dc0e106b833c19208e0276b83541a60c105f82bc1380920457802b812007103601a00a004f01f00bc022008bf03f810007f03b01b809e02100ff8032010007d03881a00b00500248110060008e106a833c19a0c40528132e8028813c09c0115a604e0072e8028813c02200f63405a00d2aa044012008a02800c005e02000c80471815e0a904b0244110087d5066830413a099afc110048021c0a00490180082e012e07802b810007f038814006e030017809ae01600a90530234110028,0x1a121995192518b4185117fb178b175c171316b0161915b6152b14ef147213da13841313127c11fe119b115f10ee108b101b0f840efa0e960e330e040dae0d4a0cc00c280bc40b610af00a5909d90976093a08bd084c07e90786072306cd064d05e905930523048c041b0384032e02ef02ca028b026601e60190015400ee00560000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x1c20d706a833c19a0a00306a83341520940440214009f20e1060826412808700c7883841400910470230111d80cf06683281920850267203501980c5042015409b2805401a005202600880164c0a603300d805c02700351818c06602b012008e006a203100c80540240114009f20e106e03401820990307e838414009d04a0233a81b40ce0658308095b80bc050027412808ce605702a014e0860137303581900c7043011b9816c0a8053821804dc80d40660314108044ce057027811e0860076b02d8130097043005b5816c09e04b821802dac0b604f026012e016d604f026012e08600b6a02d013809804a80535016809804a8210029f00c005c82d0150098ce04f024011e0860075501fc0fa07b03501980c804201700ac04400af807801f40f207103401600aa05001c00c3f41c20d8066832414008103c81c6e00f003881b80d00500180036ac0d603b01600ae055023011402c015fe07d83c81de0da05d01ebfc1c20d806b83341820a003070837c19e0c105f827012e08500b7e838413a099042f80300100071034013409204101e00e0060020f8078030010007903a01c40dc06802c01040700300107f838419e0cd06302380de04efc05a01e40ea055f806001f40f206802c01540820380180082000e106c034014005d02a8137f01a808003e81d00d805c02c015408803c00a4001fa0f806e03501680a905281f00f30007b83c81e20e806803081600a20387403601920c4044013c090047003c4410c057027809802c011004001fc018008003e81e40e206e03401040700300107283601a00cd06482a4110048ff07e83d01c20ba04f027012408a03e5e418a08402a80a402800c0040017981ac0ce063830816808601a44019c0cc05a02b812409002800d0052011e805c02dc15e0a905202233c19a0af0500244111fc0ec070833416e0b40548278138071037813008203f01a4001fe0fd07c83981c20dc06c03081440a004902280f8060fd07d02f81760b2057df01f80b403c815409a04101a44410c04f024809802c011004001ffc1e20e8070833c0e1fc0f606f036018c0b404b01e40ee034f107082d01520780380130069fa0f10708324152070,0x18e91893183d17e71791173b16e5168e163715e01589153314ea14a11458140f13c6137d133412eb12a21259121011c7117e113510ec10a3100c0f820f120eae0e300dda0d770d070ccb0c340b830b200ae40a5a09f6095f08e1086307f3078206eb0688060b059a053704ac0456040d034f0290024701e30172012900ac00490000) else (0x28012e06002d015c08002080e006e034018004400ff00c804001e40d0057028012408803801b80225c0b405701fc09e03701a0098023d20e106483001680a9050024411008704001c408203801b80d0040011ce05a01c40a2034008ec032416808804381c40a805102400d0023ea0b403c81d4069c20dc06c03401680a003f0180069fe0e106e02d014a09e04e01f0069f20e807383601a80b805a029c0f0034f6070836016e0b404c812408e034003c001fe0fd07c83a41cc0e407083601840b8057828813809204501f80f8078bc03e00fe07903881a00aa03801bd7e08802400a004f017802000b28057829c10e03801800a4048008da06703301960c20278137e41d00e106483181220880247802b815007103701b00d005001800bc0520260070023f81e008003f81e80e206e02f013406e030008dc41fc08003f81e80dc05e01bfc83a01840b705802a412408a04400a3d01d80e807283541920a48003e41e80e806c03001720b405402600f00389402a0070030014809801a008e106d834019e0cd0620132200ee06f034019e0c60438138060020008803001155025208a042015408802900c80440140088003c41d80cf06482a40e1d00d8067832411004d0228017fc1fa0fb07303541920c5061028b280fe07d03d81980c804e0258108045c20d706783241880a902470833c15e0a00488230111fa0d5068033418808c0265341e00d605b02000fe07603881b00b00570280118070037018009802dfe0da05f82e815e09c049022a000f907883a01b00d006102e01600a203c01c3fc1f20e706482bc10f5501d00e106c033419208a0440120014004aa8128070826411406801c00dc060029008802a800c003e81e4082019008f6038419e0cd05782ac13c09c049022809929042015409a02400c80300100058003f41f20cd06082e01600a7052027813808503e0103b019a0bc05802a81480859401a0070030014809801a008cf06682d01600a004400d0021e00c804001c40d006102a8134092030004554078032010a08003f81c40d0055028013c0920290057082d0152099014f903681ac0d30297902e81680b30195540050018009fc0f703c81dfc01d2079034fc83d40fa075f107781bebf0240021ae0d506102e01440a004c824811408800c7703781a00cf06502b813c09002700bc023e009004001c40d8049014808002200cec075037019a0c4061027409804a8802400d20500148094040011bc03e010007903a0124052019,0x1c4e1ba91b121aa119bc197318e918ad183d17cd175016d315e0156f15091498144213df132e1297123311b6116010c81064100e0f690edc0e850e220db20d350cdf0c890c330b4d0aea0a520a09097c08e2088b0801079006de0688062405c1053704830447040b03cf039d036e033f031002ee02c9023f01b5013800c800640000)) else (if page < 30 then (0x13008602c0118070026010006402c00e004001ff01800b403c815409a034018008003355023009802c0154070037010006402200a0046e82d00c205d01a6a02d013809804a81540335502e20a804801a00a00380148044014008d7064829812c08e044021e300d506482d0152098046022010c05801c00d00415500ae05500c805c02a00ab401a0044013f20e8064831c1820b401a00a2aa04441500980340160070030014808003200a0047c83a01820b40308144068011f107403601aa0cf06482d011004801a7c832416807901c80d2aa044019c0b404802280a0034018008002200a0047c83241820b40578220068028b803c00fe07903881a00a002f80037c1b40c105c02c01400920450102500b405401e409203801a00be000f906482d016005102480d00231807e83841920b404c024409804901c00d0041fa0f906082d0160071037810006c03494030417e0b405401a007003401480440115502e20a804801a00a004901800a40400110050023c01800b404802000d005001c00d0040008b8821808c02f014805801c008003c64108055022009003200c0040016d0092034004c001fe0fd07b03ac1bc0cf03f6f835c1680810388104069a00a9048823811808700857e088033c11e0870388140018008aa814806402280ae05002481180880190057583701a00cf0668230099a80b404e025410e034de068033c18c0b404381fc0e206f02700d2e00f006b833c16809804202000fe06801a0046200d806b835418c0c105f82dc16809c04b02400ac04901b00d0022008002f7033817c0af053027812008602780b8023680ae02780d002200f8003c41c20bd05a01e40d2034014ff83841be0c105e82481150007c83c41680b0028813c068011ff07702dc16808e01a00a404e007c906382d010e04e01a55405402280d005002080a4048019008803801800a0044001fe0e106682f016809e04e01f0069320340145a02780b403a01a0078039dc0da05f02c015e0a604e025c12402e8802d015e08f0420124068030008d7e088024009e0490178044010005f1070836018c0b40548220090034d006002c014008c04401f40f205002080c00320110060023e41700b605a02c015c08804300d0051fa0e106482d010a04c01a7f83f41c20dd05f82bc12408aa603741a80cc05a01b00a0034002ff83f41f20e606e03081780a203e67832415e0a904b022010f920c705a021c0ac034ff07b83a81cc0e406102dc1456c0b403f810407e034,0x1c491bb21b351a9b1a5f1a09197c19261881182817f9179616ef168c160f15c6151f14bc145813da13761305126d11f0116510be10340fc30f520f230ebf0e690e130da00d130cbd0c740bea0b520a5f09d5098c091b08c5085407e4079b06e70669064705f10574050304900420036202e5028f022c01bb014b00f500ac00490000) else (if page < 31 then (0x5c415c06e03400f807003001780a404c008b882d015c090038814009e03e01a00440117008083c01820b404001c40d006002c81300697007803241680a004001fc0fa07903881a00c00590270130068030b804001e00c105a02000e2068030016409804801a5c01e008003e81c40d004f0185a02b80fe07103780d2500b405401a007003401800900110006682f016807c02c8124068019b803c01820b405482000f807103401800b204c02400d0023fa0f906082f81520a0b605a024411e03701a00a404f0007c830416e0af0500102aa044410a04f02300dc052019008802801111042015409a02400c8030010005f9074032416803400c7803001680ae04001c40a004f01c00dc068029f907403241680340100062200b4048014009e0340180082200b402800d006002000880380194006002d816809e04001680680300148082d013c07f02d010407e03a01a0072800c005a027810005a01c00dc06803001078832416809103e81840ba034e806c033c19a0c9063022010bfa0f907403601aa0c104c81e3681ac0d305a01cc069680ae01a00a404e007c105a02c406802ea603e41d00d0067832416809e04c82140e204801d00d003c011f907403841920b605a0284132034a003000fe07102080dc0520208003fc1f20e4070835c1920c706102f815e0a204f027012408a03f70832416808503e01300691105400e00600290130090011fe0f907303841b80d805a02800f806001a7f83e41cc0dc05a010407a034b605a024010c057028013c0680300148033c01ae0c906002d013209003f814009e04d01c00dc069b00b80510280132088043806002bac0b604f025c10c05701bca41f80f004001fc0fa071034015407e03c0187c832416807901a554094835016808a042011006802900c8044014008be03f01a80b404001f40f407902e4001c20db06c034019e0cd03070833c19a0c105e82781380920450132f812807e02a010007d03a01b00d005c01c00a4011e00d806483041680a8050024010007103401800a003801a00a40232906703301680ae04902400a00340148046200b404f02400b403a01a00c005e02000e0044018008b405702a012006e01c00d0052020008803000f4105a02a012006801c00d0040011b803c01b40c105f82d013807903601a00695501e00a804802000fa071034014007002900880280110007a03981c80cd05a02780f80348003841b00d006082e01600a004902280c0040b803c00f207103701340231807083341920b404c02440f207103681300700340100022aa046013008a04201e40aa038010006401400894034016808e046022010e07901c00d0032010ff07e83b81c20b705a027813809204501f809c034df06382b811e0860076b832418e0ae04f023c10c00e,0x1f931f081e7d1de51d0c1c671c031bba1b491ad81a1919d0196d19161889181817cf173816e2167e160d158215121487142413c1135e131512cc129011c4115410f010170fc10f5d0ed30e700de60d350cc50c6f0bd70b9b0af40a830a1f09a208fd0825079a06e8065105e0055504a1043003980341028201e8015000ac00630000) else (0x1d00c105b82d01100340145001800b404000f00700340180082500b405401a007003401800a4048007b404801e40e206101a00833016809003881700a004401a00832418a0b401a004401b5f825011005b02d0124090034014009203801a00c00520200088022500b605a024810c06801c00d00600290120022000ee05c02d01600a902000d806802e8003b81820be05c02dc1600af054810005d4806402d00d00580280110068008ff07b030416e0a9053025806d40094030010006802080e006002901300800115501680a804c02400d005802800e00680300148080032011005002000f680a804801a00a003801a00c0040005b405402400d005001c00d00600240100044018008aa817105402400d005001800a40400110050023c01700b705a02c012007903881a00a004001a00bc040019f807803a01920c005a02a412008003881600a003801a00b8050020e8061030416e0a90490228110028f006402d013009004001e40e205802800e0068020a003f417a08002080e0060020bc03f41ea0d504001e40d005801c7c03c41aa0d0067830016804801c00d00511102a8124048019006002000b4007e82f416808001c00d00320118003f41e00e106e83601a00b405002000d006101a0046000da06082f01700b4050027012408a01a00baaa03c01c20dd05a02a011408003881a00c203801b80d0060029008802b841ba0b403881b4069c20dd06682d00f80348003c41c20cf05782801220880385002000e1068033c1800b405801e40e004101c00d00320118c03581a80b404c00e006802000c804400f00070833c16809103801a008203401480400117807c035816808003c81a00b004701c00d002fc20c105a0244082034e106c82d009a0490238114069c20c105a02440f004101a4001c20d806802d014006002e81340690007e83b01b80bc05a01f00f207501a5302000e106c03541a00cc05001f409e04d0220032d816803400c805c00f5502e20c805401a00b005002480e00600290050023841b40cf06082d012208903f81c40de0340084a410c057024809803200e004001ee20e106402d01500a004881e40e205801c00d0060010e105a02a4132034e8070830416809104401c0068010e106082d012206802080d00230007883241840b00548288140092048822810e0700145c41680a803401400700340180080023920b405001e40c005902a013809804801a5c02000f006483041680a004001a00c005902600d2d013c05a01a00bc05601e00e70835416e0a004c822010a018fd070830417c0b80580282f00f806a03041680a004402000fe07d03400e00680188c83e01c20cd05a02440820340145001a00c005a024411808703e81e40820340140082f00f807a82d01000790340160070034f9070835c1a00b4054822010e04801a4001c20de068033416805902480d0033ac0b401a006402e007,0x20cd207720061f881f321ec21e791d9e1d061c881bfd1b8c1b291a9119a9192c188817ee1730165815e8154414e0146f13e513811310125e11c610de1095104c0fdb0f1c0e910df90d610d180cb50c5f0be10b630abe0a7509ce093708c6081407d807680705065305d5054b04a6044303e0038a02d8026701c2014400c700490000)))) else (if page < 34 then (if page < 33 then (0x3f81800b405702a010006801e00e00680300148022980e106803301680b0038013c09a04402080f4069c20b40580280122088028813c092034e105a026412207101a78032010007f03881a00aa04f024802000f7007083601680a003f81c40d00600278104068030008cb81fc0b405701c4082034018009801d2e03700f806002f013009401d7007801c40d806802780c005e011ff07c83841b00cf06482800c1fe0fd07083601a00b405702a014009104781a00c003801a00c0052019e807083601680880388144090034008f082d013209103881000695502500a804501e40d003701800a4014008f807083241700b705a028013208804001f40e20680280100068018e106f833c16807e01a7f02d010207903880d3c01c20b405402440e206803081400820340148067e41d80e106482d012207001a7c83841780b805a028012204001a5c01e007f03881a00c204faa812805402280f206801780a403200ae8070836019a0c906102c01440a004902441140880247083041700b405802800f804001a4001be0da05c02d01600a002000d2900e106c83201680990340140068008e106803341880b404601f00980349403c419e0c905a02bc12208703801a007003401800a40220089402d015008703400e00680300148022d00c204101a0086d00e206901a0063e41d00e106082f01680a904880d3e41e60d706a831812c056e8070830416809103800d00517807b835c16e0b403881a00b003801a5201680a905202200e206802c014409203400c805c02b6809504280d00320158003041760b805b82c00811106402d015009804401a00b005502801240680300100046920a803400c005202601200225011807c82e416809803881600ae04901a0080023f20b905a00e40694006002d00fa06101c00d0060020a004b81f20b905a02b815206e01a00c004000eaa811106402a00d005802801240600290120028010004bf05a010407e034aa8011006802800dfe0fd05a02bc14004001a7f83601ae0cf06302dc12c0568003fc1dc0e106b82f816e07ee8070836019e0cd05a0220090034aa8057024811c014004c005b02d015007f03e81c40d00340148022e00e106c02d014008003f81c40d006002780d0060011b883841820b405401e40d005002080d0052011ee06f034019e089043813bfc1c20df05a0158069f20d506102dc1440a004c824811408800c6082fc16803f01a00bff41e20e106a83401840bc05802880f8070d8068033c1960c9062023c110048bc03e016808003f81a00b003801b80d3c41c20d506482d012204c01a5041680a8034014007003401800a4040011,0x1dfa1d561cb11c341beb1b611aaf1a3119cd195c18f918141797174116b415dc1593154a14a6144313d3137c12fc124b11db116a10ec107c0fb00f320ef60eba0e4a0df40d910d130c610c180bc10b020a9e09f909bd094c08b4080007c40785072f06cc066805f805ac0522047003d80382033902af026601dc016c00ee008b0000) else (0x6002d0150098040015407003401800bc04001900b001fa01b00cf066832416809102400d2aa04d82300b604c01d80b003e01c00dc04001900b0028013f20e8070832416807f0388144068010f907a032416807102880d00236c07f03e81d808203801b80c004c01900b0047fc1f20f407503a01c80e106c0308144078f907a03a41920b401a7c83981c80d806783241820b403f01c40a2034008f803001680a8034018409e03801a4001fa0fa07b03c01c20dd06482d015009803f01a009e04101a5c01e007d03881a009e0410184401c20c105a02840a004f01a00c2000ff07c83981c80de067830817c0a204f027012408a03f7803001680a80340184070034008ff83e41ee0b401b00d3f01f20e906482e016e0b404802000fe05002080d2e882d00fe07d03d80d003c01cc1a0b403f81f40f603400f0073c015c0a803881b80d806802800c005e029007002000f8dc16807f03e81ec06801e00e4a01f20d805a02a014008804381a006803000c7802b815007f03881b00d005001800bc0520260070022000f907a03a41920b403f80d3041680a101a00840235502980dd06601b00aa05002680bc02200f0055a00d00520098003d01c20c105a01f00e206d01a5c02000f907483841920c105c02d014008003f818009803801a00440117106803001680a8048822010006801c00d0061e00b405402400fe06802680e0069800b4054024010007d03400e006803000c8046bf15501e00a804801fc0e206802680e005200a0045c01e007f03881b00d005002680c00235501e00a804501fc0fa07103400e005e0290050023fc17e0bb05c82d015009801c7803241680a004881e40e206c03081600a203801a0083fc1fa0e106682f016809e04e01f0069fe0fd07a03b01780a104f027013009204501f00416809904880d3c01800b405702000fe0710340104068030010003b2016809904880d3f41aa0c905a0244098034b882d012208f04381c40d805a01a00c004801e00e00380192e05701fc0e203e01800bc05200e003e082d013209102880d0021a00b4057824411808802700d00210007c83c41b00d006483081700b005101e00e14c06601f40c204f026811000b71094030010006802080e0060029013008001168091047821c0e206f01a6002a010004101c00c00520260100034011800b605a02b815008603881840680290076002d81680ae05401c40c2034014809804000e0045a02c015e0aa05302380e206f01a00baaa05201ac0d406402d00d006102c01400920340050022d816803901a00a4033920b4058028012208801a003c00f6809104780d001f2805a02a00d003801a00c005200f0044a01680a7051021c0d004101800a401128054029c14408703400c00520240046802d0122088043013c06800fe806c0340168088027811c068007,0x20131f621ef21e311db41d511cba1c301be71b431ad31a0719a319321873180317ba171616b0164a15991533149b13ea1386133d12a312741203111d108510150f7e0ed70e590db20d4f0c9e0c210b7d0b4e0aaa0a6e0a18095908db08850815077d07190681062b05a10517047303f6034202f90289024d01cf015100d300700000)) else (if page < 35 then (0xf1064830416808803c80e40680198003841b00d006082f414009e04902280c1f00e806002d01600a404c02200700340145a02a013006802c0140070034018008002c011003d001fc0f907403001680ae04882000680208003e41c20b404881fc07e034017d381f20e806803381920b404882140dc05e02800d2aa033011408403601700aa050026809003200a0040017a01c80d0066032416808f044021c090034f907883b01920b404881c00695502300d506482a413009104502200b0038010006402c00a8c032418e0b404c016007003701a0080023840b805782a414409204502200f2071034dc01d20c905b82d015207903881840680300170082d014c0a504881c40de03401700a35c19e0b70548244110087b405702800e206102480d0023680ae05001c40c204902000d00235501e009004502000e206e034014005e02000880280114c06602d00fa06c030814009203400600169012e08c04401680ae04881b80d00580280124068030010004401d55025c11005702400dc05001800bc05201100700280116c0b40388184092034cf05a023c068011007db02d011c07103081240692808803041680b104801a00a004901b80d00600290067c02d013008003f81a00b003701a008002c008f005b02d015209003881840920340107f83e41d80e607203541840bc05a02880f8034ff06082d015208e04381bc06802ecd06482d0160091044021c0e206f01a0042d00e20690308124069d00b8054823c10e02898048023c0b005001c00dc040019008802000fe00c005a02c015e0aa0530238100071036014007003401800b8041820b403881a40c204901a5801f80f004801fc0fa07403881840b005002680c0040011004554048022810c0500278124060026010005802200a0047f83f01d00e706082e016807801a78039c1700b4058024010007f03881b00d205002480d0060020afc0e806102e01600a9051024812008a04201540a004901800a00400190050022bf15502320d604802280ec05e02c015c0a0049018008003200aaa814806401a00b0055028013c09200a004554027812408e00a0026362e882d0069f607f03d81980c8042011007803800afd07c838416e0b40580280080034ef06802d01600a704882301100340170043e41d00b705a02c012203401453415c0a801f00e005e0290130038011fc0e805c02dc1680b0054824408203f01a7c830416807903080d2000f407303901b80b404f02700f8034f905a01e40c2034014d540a4044019009003401600a004d02480c002200a0046c02e014009904b02140317106402d013006802c014009203801a0083a01b00d5068033c1920b40488120069d00d806803241840b005102801240910450120021f20f4070832416809103881840696809c04c0254108019002f403601a00c905a02200aa04d02280d2aa046013005702a80e00400190050023e41e80c905a01c40a2034,0x213820c8203d1fb31f0f1e841e131d6e1cba1c301bcd1b0c1a8119f7195218e2188c182917b91705167a15a114ed14a4145b1405135312bc123f11a8113810ae1065101c0f850ead0e570d8b0cd70c670b9c0a9a09cc093f08f308c1084407d4074a06e7066905df0596051804cf041b03c5033a02bd021901a9015300d600560000) else (if page < 36 then (0x1fc0e8070832416807103480d0052010e807083601920c505a02bc0fe07102801200700340180043a01c20d806482d00fe0710378120068010f907403841920b403f81c40a204d01a5001c20c105a01fc0fa04101c00dc06803000cc44168086027812406e03401480640230007c83d81d40e807303841aa0c205101e3c416807101a5f01f80b404f02000fa07a03a01b00aa03400f0073f81f008003f81e80f207603a01b80b003e01c4001fe0e106f83601aa0c10580280138092045018008155023009803c8154070037010006402200a0047c03841b20c905a026010007f03401600700340100046aa05e413007902c015c0aa038010006402200a00446013007902a80e00400190040016d012007903881840680198003b01cc0e406e030416809e04e01f0069f00e106e83341680a804001b00d003400c8022000e106f03541a00c905d027812408a0305e01f00d405a02000fa06801c00d00330006082ec1680b003c80e4068019ec07083401900bc05a028013a09003401600aa05002480d00600208003e41c20de06a83401820ba04902280c10007f83e41cc0e407083781840c105c02bc14409c04902280fc0408c035816809802c00e006802000c804400f2e05a02b80dc04f01a00c0054026008c001820bc05c02c0042019008df81fc08003f81f40ec06e033019009e04201f008803800a8883a01700b4058013c09204601b80d00500190088012500f906082e416807102480d00610007083041780b8058027808003faa8111064831c11408502780dc05201900880280111107c83a019a0c906283041680b001a00640231106282d010e08402a80a403200c0040016220e806c034016809802a812007003701a00a4040011a603f41c20dd05a01c4092034008d302000ff07603841820bc05a02840f807102480d00231108003e41d80e106082f01680b005401f00e205002480e4068019008d201900b805a02c014807102c015c0a004401a0023781ba0d006783341920c5047022409d1005a02b8120071028013c09203e01b80d0033900c105f82d0150098038815c0a003801b80d0060008a603f41c20dd06602d00e204901a0047f41f20e80708354170078f106482d008203901a00665010007c83041680a805002180e206802481000700348003e41d00d806b82d015207801a006402e0078003fc1dc0de05f02ec0fc07ba604001c20dd06c03401980b405001b00a004401a0017c41c20b4048812408a034002de02000fd07603701aa0bc04001f00f206802c00e3841ba0d50660300168071028011008203801a0080019fc0c005a02b80e206e034014008203801a00bc04000ea083e01e20e1068032416808804382000fe06802400e006803001200640111806a02d013003801a0080032016004554054022810806802a81340700300148064014008f807883241800b4058026011008501c00d0051fa0e1068031016809102600d3fc1fa0f107603841aa0c9049024411407c0304001fe0fd07d03b01c20dc06c034013809204501f00c10007f83f41e80e106c828412409104501f3841a00ce05a02c015c09104400d0020004a004a0180080034010407003001780a4040008003c001de0ec07303901c20d505e02d00f8034,0x24d52458239a2310229321fb217d20f220c3201e1f871ed51e3b1d8a1ce31c721c1c1b911afa1a6f19f1198018a8181d174416b9163b15d71518146613f5138412dd124511ba110810970fe50eff0e5a0ddd0d450c940c160bc00b6a0ab80a2009bc090a08a70802075106a005ad052f048803f1038e02f7024501ba0130008b0000) else (0x7083241840b40580288140092048822811007101a00a4020008b883841920b404882100e204d01a00a4032008002f083241720b405002440e20340140043841920c105a028012207101a4a02000e106c03401820b805a028012206801c00d0052011e1067833415e0a00488223f41c20c105b82d01600a004c0100070034f0074832416806901a5301c20d806803301820b405001c40aa050026811006800cbf04001c20df06d035c1820b405782800f207101b80d2e20f807083601a00c105a02800e2068030017409a03801b80d0033f20e106483041680a90500244069a00b4050024411007101a00c7841920b405002440e203901a6482d012204101c80d3fc1c20c105c02dc140040e106c03541a00c105e02e016e0b405702a414009104401e40e203401800a3841b20c905a0280122034e1068031016809103e0130069d80e106d83401880b404601300690007083241680b0054824411e08703800d00520118003241680b0050024410e07001a00a2000f807883241820b4050026012208d0380100071fa0e106482d0122084038015409a03801a00c00197807c030416808804001d00e205802b8154070034bc03e00fa07903b01c40ae05501c5c41c20d506482d012208403880d00531005a01840a0034018006402200e0065c41c20cd05a024411007d03881a00820340148092800c003e81c40820380180083e41cc0e4070835416809e04e01f00694007083541800b605a0278138078038816806802901064831c1800b405802a811c08703881b00a003801a00c0040011007ff02d010207102080d2fc0fe06082fc1680b0055029811c08003c81c40bc03e01a00bae0128070832416809104381e40e206802680d0053a00b405802bc14c09104702200e206f01a00b80217007083241680a9048821c0f20710340134068030008f083241680b1050024410e0710280134069c20dc06c034014008103881800835501e00a803881b80d806802800e00600290100044014008e106482d012208703881bc06802fff070832418a0b405882841220710280134068027e106a82d013c09c049022810207803881040693008402b8154088038012008003200c0040017a01c20d806703301920b405882b811e07102801340900340148043a01c20d806703241680b005702300900340087403841b00c905a02bc0e205102680d0021fc0e807083601920b403881200680290087f03401920c005a02b80e206e03400d0052010,0x1c271b5c1ab71a3a19d7191818c2183817ef1730167e15a5153514d2146f142613d012de1288122511b5111010920fed0f490ea40e330db50d370c920c2e0bb10aff0a2709de0912086d07c90717068d061d055c04ec044803b1031a024201ab012100970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2354 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (8335+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8335 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8335 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8335 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8335 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8335 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8335 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8335 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8335 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8335 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8335 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8335 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8335 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8335 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8335 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8335 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8335 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8335 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8335 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8335 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8335 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8335 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8335 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8335 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8335 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8335 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8335 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8335 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8335 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8335 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8335 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8335 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8335 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8335 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8335 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8335 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8335 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 50, refAt (2304+i.val) < 8335 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2354) : refAt (i) < 8335 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
    · by_cases hp27_32 : i < 2048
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
          · by_cases hp30_31 : i < 1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8335, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2354) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8335, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2354
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49f00d8806d4034e06e1074781b8c083206ed071f811540ed60323036a810cc085a09190039830fc0dcd034781a480d1c2116039f066f802cc216206cd092e81b6400ce0eed024f81b2c0da206c7036e82264249611f109208008c04fa006100b58232c24aa024d012782ad420a606eb020f810940dc206e505b6831640dda09b38300836b2119706c5036381b2c15620c2b01cf8260419be10b10366849740db2034900338127c0da206dd044c8492c249211f109208314c0dda0e8f05e780cb4064e031b046581bac0dde0505059f83ef2073f00b3085881b3424ba06d901a48019c1dda049f036581b440d8e06dd044c8492c249211f1092082ac4185606c506b98351c0e32039f084581e6c066a0333084d8226c0dc606d500d38465c1d460023034a809f412260fc5083740e7e06920d73038c802cc1a8e0783085881b3424ba06d9003383bb4093e06cb036881b1c0dba089909258492423e2124101cf826cc0dd6011f0372848bc142a10e3059f81bb418a60b7106a64285601660783092084924093e06cb036881b1c0dba08990925849740db203490776842c40d9a006706b981c64073e011f0372848bc136606eb08f884954049e089b055a841a414320aed021c81e84084206e3037084664242e077f01a781f6c24460f59008282854065a1214850ac1b6400ce11f1013b8231c12320c8f084983cdc1489011f86a3835cc0f0611f1085881b340d9606d1036381b741132049f04da84954049e0ab505968047c241606e684dac35cc0d9a002906a381e0c0d960ab1061581b1c0d8a0b8f05a480274023e011505b783a1408a909b386b9842c40d9a06d9003383bb423e206cb036881b1c0dba0899012680c9c17260bfd00da835340ab311e3037240e7e1ae60783005980d241dda049f036581b440d8e06dd044c8492c216206cd064081b84073e06eb0126849842431039f81a481b2c0da206c7036e82264190206e100d881dfc093e07fb01a781f9c0fb600b3034781a541ae6071906a381e0c216206cd092e81b6400ce0eed09258492424820557072f83e14089a122303d081b9c0d1a0f5901ce8482c020a03c7037281b5c23320f410738402ce216206cd092e81b640692006707768127c0d9606d1036381b741132124b0924847c4248206d303fd802cc1652034f037081c840fce07a303bf806c40f0a039f02ab8395c15d60921036b80e1c0f4206d500708397c24220b5708a98325c0dc6106d091040e7e0d8a06cb0558830ac0d8e06d303fd8127c0da206dd044c802cc069e07a304c181e1406920b290370806c40efe07e703ed81c84216206cd092e81b6400ce0eed0925849240dd60947019382e2c1cf2027d013f81b5c0046038309118292c118a06e7002280774164500b3836981fec216206cd092e81b640692006707768127c0d9606d1036381b741132124b0924847c42116034302ac802cc1ae6033501998426c0e3206e3036a8069c1732027d0030802c4020a1029037580c9c1e1a12010647402ce211606d303fd84974249211f1036581b440d8e06dd044c842c419be07cb005981bac128e0e1304da402ce0da60cdf03e581b140d8e06cb0558830ac1302055901a480d0c211610b10366849740db2006707768127c0da206dd044c8492c2492124101cf80f1c15d606d7001d80204141e00b30083826cc210206e3071f839fc20e6032d08364283e216206cd036581b440d8e06dd044c8017416320a7d0372426d60d8a06c7036582ac418560981066f842c40d9a125d036c80d2400ce0eed024f81b440dba0899092584924141d0559884581b4c0ff610b10366849740db20349003383bb4093e06cb036881b1c0dba089909258492415620c2b0362826d419be098103e580e540ab205570507c1bac064e0a0f013e80a1412320b1b03a481bb4004601b107474283e24ba06d9037580c9c0da610b1036680d2400ce0eed024f81b2c0da206c7036e822642496124908f882f3c0dc20e8f05c183e2c0dda10370785843a418960d5d05678246c1f2d09b581a181b4c0ff610b103668019c1dda06cb036881b1c0dba08990925847c41ae60335084d844fc0e3206e302ac8155c034e06eb05cc80c9c18f50349836581b440d8e06dd044c8127c10fa0a6104da81b4c0ff60349056281f9c180909b585308127c0d9606d1036381b741132087d084582b1c24ba11f109208498c0ff609b5092a80934049e089b08ff81bac141e0f0302fc82c0c212e053684dac498c0ff610cb036581b740da206c7044c8127c158e06d504da81b8c04ba087d092e81b642496124908f884904216206cd0558830ac0d8a10ec84dac29840d9606dd036881b1c1132049f056381b5410fa108b092e81b642496124908f884904216206cd0558830ac0d8a0a15019a81fec19be09810369801cc21961095054b82d040502009d005a80b140dd610730193841741226106b07e2847740dda02750370847640352041f022a810cc085a0f8104da4417624ba06d9019381b4c2196049f036581b440d8e06dd044c8492c249211f1085881b34208a105d00f682e9c216e1201878581b82212b06d3086581b6423e212550126847fc0dd6106d05818411421290a61836581b740da206c7044c8127c158e06d5043e8422c24ba06d909258492423e21241085881b3415620c2b03628497c24c607fb06e682984066a0cdf04c0801cc168212550127847fc221a093b083681b940dce10450196843fe007a10fe85a0c432c0daa06d908f881b2c15620c2b036381b14152e0281005a8042420e6106d082280cb4174e0b41079e4298624be126303fd8432c0d9606dd036881b1c1132049f056381b5410fa125d036c8492c249211f10920842c40d9a0ab1061581b140dc6025d0530843b624020a97087680a0420d610e903764298624ba10b1092f8498c0ff60dcd024f81b2c0da206c7036e8226410fa108b0563847c42482125501278226c23fe0a0f053083c0c0bf206e10904806b40a6d1263886581b2c0dba06d103638226424c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcdf04c081e8c142a0a6101a380d3c0fee07fb036a801cc00060023013e80184013600b100828232c012e073b03a1802ac04d209188530c47c40d9606d1036381b741132049f03a281c741fea06e1074782ad40dda122b062942856073e0cdf03d181b140d8e06cb0558830ac130200b301a483bb424ba06d9092484904216206cd036881b741132) (ReplayFast.packedGroup 0 0xab861581b142492124b092e81b6406920eed0033802cc073e))))
def a0 : List (Nat × Nat) := [(85,0xafc0e106c03401920b4050024812208a04401c4068019), (143,0xe106c03241680a8048821c0e205502080e00680300148080018008), (684,0x4601a80b404c01e40700340100064010005), (1241,0xfd07c83841b00d005001740aa04d), (1242,0x1b00d006482d0150098044021c0d005502080e00680300148080018008), (1287,0x8c03241680a4048823010a03801a008002c008), (2175,0x1800b4054026010005702a80e00680300178080032007), (2304,0x2300e106482d013009103c81c40da04c01c00d0040008)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeed000b8006c0032001507db8491c014206eb00d28180c0dda0e2f008380424034606e301a4811b40dc20efd00d581b94089e0455023483f440aaa041f036a841240f09046d88588005c003200150923802840dd606cd07db802ac0dd201a5030181bb41c5e010700d181b8c06920109077681ffc248206cb036881b1c0dba08990558830ac0d8a0c7706c98337c0daa118f07a7811a40d1e03f480d1c0054216206cd07db802840dd600ab0374806940c0606ed071780b1c0c1e1247000b81ffc248206cb036881b1c0dba089900cf8068c0dc2100308298155423b101a5805081bac002a124707db8005c0032001b005581ba40ffe1241085881b3408da06e300cf806940dc2100305f38216c0dca06ed02aa811fe03d20dae8236c02840dd60015092383edc002e0019005581ba40ffe10b1036681b2c0da206c7036e82264093e0fc107df81b54020e010901a4811a403560ed90370821041c910469800a8491c1dda00ab0374849040d9606d1036381b741132049f0558830ac0d8a0d49022781b4c07eb0555054b40d260d9a06cb0558830ac0d8e06c50216810c40dce033184c0806be03ba093c8050c005c015606e903ff849040d9606d1036381b741132049f02a88416c0c0e0ed7075482244089e07ef0371811fc1bf10015800b802ac0dd207ff092081b2c0da206c7036e82264093e06d90306800540aa20ed7075483b9c1122044f048481b8a002b00ab037481b640c1a0017000a84904216206cd036581b440d8e06dd044c8127c0dd6117f091b837e401420cdf0198806bc0d4201a5037081b8c108204190803811b2066300ab037481b2c0da206c7036e82264216206d9030681b340dd6117f091b837e40ffe1241024f814dc10be07c706068274c081a0553006bc120c112100a1805581ba40d9606d1036381b74113210b1036c818340d9a06eb08bf848dc1bf2001703ff84904093e1239019a80cc4247606e304e98069422f900178776802ac0dd207ff0920842c40d9a06cb036881b1c0dba0899024f82ac4185606c5000b81e1413060719005081b640c1a1239046581d641a8e00d70375848dc1bf2108b0198848ec13a60ead060683dc410be009b09164035e093e06cb036881b1c0dba0899085881b34248200ab037481ffc002e0785005081b640c1a1239046581b1415620c2b04c183bb41e56055109268416c120e0e37048881d440fde083d01e1810341bf20ab908b781b5c1ed2069d084581b54233a06a1088e8467c121d00a1836281b2c15620c2b03638005c13060719036e81b440f0a0eed005581ba40ffe1241085881b341132049f003381d7401420551082d8181c145a075103f782104107a06ed06fc82e640dc2116f00b584564233a0fb10478402860dba06c7036581b44002e0785006b8351c0eba0fb7036282ac418560983038c83bb4015606e903ff842c40d9a0899024f81bac069200a106fc83a4c211606ed07518155414a900a181a481bac01ae075d085881b3400ce124707db81b140d960ab1061581b1c002e0983038c81b740da207850776802ac0dd207ff092082264093e07eb005081554136a1001037282c1c068710090376402860f4a06e101a181f6c0fde0d4703ae842c40d9a0067092383edc0e320eed037481ffc0d9606d1036381b741132049f0558830ac0db606cf036282954141a0a2902be81bb41dfa060f03778383c0ed60b1b03c081b94020e0109018580414172e09c505a58025c1eb202490120810c4086e07a1005081b8c0dce06d505b780a7c075a0025081284722069306eb036e81b1c0d9606d1000b81e1401ae0d4703ae842c40d9a0067092383edc0d8a0ab106158260c0e320eed005581ba40ffe1241044c8127c0db606cf02a9836040d1e06ed074a835ac1aea0a51074982c6c063e079b03d081a340dce06e303f781f6c0fce030b0082826b4073a0d77048a83d64004a03d303778383c001a1195014f81b540492024108e480d1e07ea03ac806bc1d74248e0fb7036281b2c15620c2b03638005c13060719036e81b440f0a0eed005581ba40ffe10b1036682264093e06d307cd8154c1b020607037681bac128e07e707494005e015606e903ff84904216206cd036581b440d8e06dd044c8127c15620c2b036281bdc0f0607a3070b837e4211a001703698154c0f96103d057580e540db2038d006b81d7407a60347079581c741b05001783d181b2c0da206c7036e822641dda095d04af802ac0dd207ff0920842c40d9a049f03ac80d240e9a073f03a48005c0e3a0ff504c881b8420060e8f0420811a409e606e508b683bdc0dd60b8305028036403d20db103f281f5c0f9e059104ca82624133a098d04b5826641346096704b1826841b9a0fb701cfc183413a50349805581ba40ffe06cb036881b1c0dba0899036282ac4185606f7070b842340f460df903c184904216206cd024f80e7c0db2060d046580d240aaa08910488810340f8a048301d28376c0a6e047f03508113a119706e9036e81b4422fe00db085081baa069300ab037480e7c0db2060d03ff81b2c0da206c7036e822640d8a0ab1061581bdc1c2e108d03d1837e40f061241085881b34093e03490034829a410be07c70606810340906089102a88303a090707c7024181586074a0dda81a4c02ac0dd2039f036c818340eb206c5036582ac4185606f7070b81e8c1dda07ff0920842c40d9a06d1036381b741132049f05cc801840136125b01a482834122207e902068283c077a0faa81a4c1b640d8a06cb0558830ac0dee0e1703d181ffc2162055102a98274c10ae07e501a440e7e0eb200ab037481ffc0d9606d1036381b74113206c50558830ac0dee0e17084681e8c1bf20783077684904216206cd024f83edc01a2006705cc801840136034702aa8154c1d460857039980d260e260a0e81a3c3bb400ce0b99008281ba414aa06ed074981dac205606eb048c8181c06260537044881bbc0f8e050b0059c15841bb500ab8920842c40d9a06cb036881b1c0dba0899024f82ac40155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab1061581b1c0d8a06d3082a805bc1f5a060d036c841f4002d001b836581b440d8e06dd044c802ac0dd20015053181b84093e087d069d81e6c0d8a0ab106158336c1306124105328467408a90019837481b740da20342800bc1b640daa06d303a98432c0dc2031f07d6817ec20fd0015805581ba4248210b1036681b2c0da206c7036e82264093e) (ReplayFast.packedGroup 1 0xff83b5803fc061602c700a9805d4056a014b0521805a4014302d700bc80bf2002f06e1036a81ba40d96))))
def a1 : List (Nat × Nat) := [(10,0x3841920b40500244068011), (11,0x7083601aa0d006602d01600ae05402800fa07903801a009e04401c00d003200c), (12,0xe106a83401780b405801f00e0034), (13,0x3841920b4050024408a034), (80,0xbf03f810007f03e81d40dc05d027812c08e03e), (85,0x3841920b405002440e2034), (89,0x7f83c41de0ce04f023c10c00e), (107,0x2000f1074037c1a00bf04782180e000e), (127,0x3f81f00cc06002000fe07d03c81b80d806802c014009e04d024811008203e01c00c0018008), (215,0x11804c01e40ae0380100064022007), (408,0x2aa046013008a04301e40ae038010006402200a), (419,0x5b82c015e0aa053023807e02e), (420,0x46019e0c906382d013007901c00d0040011), (463,0x7c03c41c20c105e02d01600a80500260080038), (506,0x2aa04a01e20e906482a011403801780a4014008), (575,0x3e018007d03c81a00aa04101c00c0040019), (577,0x1de0df05f823c10c00e), (688,0x3bc19c0bf04f023c10c00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e904208251c0dc2068f038e83bf40dca04d105a5835fc1dca044d03d081b8c0d1a039d00cf80f4c02d20f5900bf80034044209f3036a40a3e011e001501ba81b64216206cd000b8127c0dd207ff02aa829540dda0e2f0173805d4020a030b008380c7c0ed6075d077683cac06d606cf036880dbc1a26096f04bc8491c06ee06cb036381b7411320ab1061581b14141a0a2902be814cc0dde0e0f01108251c231e073303c28260c0e3211e303728400c0f0209c501208050c03de119d034f8307c02c60f5908b5808440e5a0e9d086b81d8c04a702df0124c0ac406010241880181e041c1e06ef000a80dd40db210b10366838bc03320175018580c7c06d606cf036880dbc1a26096f04bc81b2c0d8e06dd044c8127c1a92044d052882cb411ee0421037181b9c1486019f010e821ec053e021100058435c06050221800a80dd40db210b1036681bb41c5e02e7008383bb4248e0377036581b440d8e06dd044c82ac4185606c5034780882011f001501ba81b64216206cd000b8127c0dd207ff02aa829540dda0e2f01738041c1dda124701bb81b2c0da206c7036e8226415620c2b036281b4c04a6008f0506828a40afa0533070780886044206e505f58478c1c6606e08110c42c4002a037701ba81b64248e06cd07178041c0d9606d1036381b741132049f022780d240dc6044d07fa81bbc02ea0105018581dac0eba036b036780dbc1a26096f04bc8400c11ee0421020f81e04033e0a4303c282aac02d20f5901088351c165a017d0005827140dce0e9d086b80a7c02f30763017c4023e0da6024101248094c002a0375036c842c40d9a06ed0717805d4020a01090083815540eba0eed092380ddc0d9606d1036381b741132049f036d81b3c0ea20841041e820dc0dc2071d077e81b9409a20b4b0772811340dc60a65020f8067c0f0a016907ac81be41a8e0b2d063a81e8402ae000d004b81b9c0eee09cb00ee845a41be10017837481ffc002a0375036c80ddc216206cd036581b440d8e06dd044c8127c002e075103f481fbc1082083f041e80d340dc2017902aa8023c0da6025303ab845bc1dfa0cdf037280816083e01a5826881132011f0555037083cac0ffe001501ba81b64248e0377085881b340d9606d1036381b741132049f04a38023c04a60efd08b781b9409a20d7e80bcc005406ea06d9037680c7c0ed606e103ff8127c0d9606d1036381b741132034d079581b6c06d606cf01b78344c12de097904b9825dc122e06f1092380ddc216206cd0558830ac0d8a00ff02a98251c21960757058383bf4020e01090163805d40dca04d1009d81bd40e62071f04c080264138a0ba908b780cd40daa01ef08ce838040dc60075039b81cd422d600530521839cc051e0291056481a94004a02050109830a40de6003704ba828c40dcd0017879581ba40ffe001501ba81b64248e0377085881b340d9606d1036381b741132049f0558830ac0d8a001700bc81bb414aa0d8102a581b4c1b9a10cb03ab802ac034a078504c18351c0126009d08f181b940032074f03f583f5402020ba901958462c148901a5836c81ba40dda060303698432c1f76075703ff815ec216206cd036582ac4185606dd036881b140dee07a3070b84614069a0a49044180e8c074a06ef018b82bc41faa00fd036b829ac00320a57001f81b940347009d058c402ae0da610cb036582ac4185606c70362802aa02f30017079581ba40ffe001501ba81b64248e0377085881b340d9606d1036381b741132049f018f803fc0aa60d770506814cc0a62052500bc8251c231e07e703c280d341f120b63089f81e6c0f2e02c700f780f4c056e0c5f06c2405e60dde001501bb80dd401fe06d9018f83cac248e10b1036681b2c0da206c7036e82264093e0ab1061581b142196075705838312c020e02c70372804ec0dea073104c08465403de0c7108b582eac00a602b7073981aa40dae06a5062f812cc087e0d84809dc005406ea06d9092380ddc216206cd036581b440d8e06dd044c82ac4185606c504c1835cc0f460d7d00f783bc201ff06d9092381b2c15620c2b036381b140da610cb03ab82c1c0157010700848024c10ae073303988385c1306071303d18283a002f0f2b037481ffc002a0375036c8491c06ee10b1036681b2c0da206c7036e82264093e0ab1061581b140aaa0a550506828a40afa06ed0307814cc0dde0e0f000b81b4c04a60757051d8113c089a0b07037082994061602c700ba81e041dfa06e507728107c0dc6078504c1810dc01550017837781bb40aaa0f2b03ff8005406ea06d9092380dac06ee10b1036681b2c0da206c7036e82264093e001700478094c160e0a3b06a481134061602c700ba80b9c0dc20a6506c581e040dca0d7f0772835cc086e06e30055c1c7c0dce0a4300ee80a7c043a001b852e80aea002f06ef02aa83cac0ffe06d90923842c40d9a06cb036881b1c0dba08990558830ac0d8a094708c781f9c0f0a098301a682ea41f120b63084580cd40daa0a4500838042c03320ec700a1807bc027606e303aa8014c0152018d00c4800940e6a0773011083a72002b10b1036681b2c0da206c7036e82264093e00ab03748005413d6116d03758005c234e117f036c4005e015606e9036581b440d8e06dd044c8127c002a09eb08b681bac123a07e703ff849042162001b000b815541f3e110b0129845ea003706cb036881b1c0dba0899005581ba4002a0a630370824740e42049f056381b54146e0cdb03ff81bb400320d81037281b4c0ea61234800bc006c015606e9036581b440d8e06dd044c8127c002a09eb08b681bac197206e3053181b84123a0721056381b540d8a0ab106158336c130607ff0920842c40d9a00ff03698005c2196075305cf81b9201ff06cb036881b1c0dba0899005581ba4002a0a63037081e040036049f04f5845b40dd60cb90371824740fce0721043e834ec0f32079b056381b540ffe1241085881b340aa60e9506bb8245415d60f9f050683b1c03de107b03778383c0ea606d903078039c01fd) (ReplayFast.packedGroup 2 0x67e0dda031f062581b9409a20e2f0083804ec0dea0981080181c74020a0553077681ffc248e06d1036e82264093e068f039883b94232a06e303778067c17de0eaf07ac4023e002a0375036c8005c0eba0345079581ba40ffe124701bb842c40d9a06cb036881b1c0dba0899024f8155414aa06ed07178041402ea008f014781d440fba))
def a2 : List (Nat × Nat) := [(10,0x1c20c905a0280122034), (11,0x70832416809103c81c0068010), (13,0x2fc17807f03e010007f03e81e40ec06e02f01740b0038), (71,0x70832416809103c81c00d2034), (85,0x2820c905a02a012206801c00d0060020), (127,0x1920c005a02a012207d03c81a0068020), (157,0x8c03c41c20d806a83241680a904881e4068004), (188,0x17e07f01fc0f4076037017807602b), (207,0x15501f80f807883841920c005a02a412409104501e40e006802080d0060029010006402200a), (209,0x9482600aa038010006402c008), (210,0x7403841aa0d00648310110048), (258,0x7403841aa0d0064822010a048), (288,0x1fc0f107783a01c20d806a83241680a9048821c0fa07902400d002200c), (292,0x2fc0fe04001fc0f407903a81b80d203e), (297,0x2fc17c07f03f010007f03e81e80f206e03601a407c03c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cb036382184063606ef01b781d7c01c2010103a783a840dc20d63037281b440dba0899088281d240e7a074b0467847c4216206cd036a8043407de013b02e28172c0be603d50445809840ff60ec503718290c033a028900b6805c404f200ad055d840a401161185084182c9416c5013b800a80dac0d9606c7043080fbc0dae0803027c8139c0dc2049f036881b74113204d908828233c06ea06d9092380ddc216206cd0558830ac0d8a059f02cc8168c0bca0a0b037382c44144a01d50020804ec0dc6046500b2805b402e610fb058c404ee0dc2049f036581b440d8e06dd044c81364220a001501ba81b64248e0377085881b3414860e6100b6811dc16320ec7072f404360dc206ef036681b2c15620c2b036e81b1c0da206c50551817bc21ca06e702d1816840dc601d5036b8290c0082016d00b9802fc1646007d803e8385a01c30015036580ddc06ea06d9092380044002e06ed03638023c063606ef046780cb40dd60601026c80dac06de049f036e81b44204a010d009d814fc0bde086102ce81684101606d700cc8038419c606d4809dc1bac002a037701ba81b64248e0011000b8023c065a031b081280434216206cd036580dac06de06ed030081b1c1ac606e503778233c154606e700ea813640da206dd044c8127c15620c2b03628145c0a1608ed02898234c231206e30405816140fba07e30422820e415e606e100d5820ac0ada056f00ce811641bea06f708b98385c230a0197049e40436002a06cb037681b1c0dde08cf03008136406de049f036e81b4421e2054502db815fc0bde0b0b028b84622011f06eb000a80ddc06ea06d9092380044002e06ed0300813640ebe11f101b580dbc0d9606d1036381b741132049f007e8231c1faa074b03a48023c24aa05570878815340a8a10c503698161c13ce0af3013d809d4219606e5046e8145c0326011f0370804ec0dc60cdf05e78288a011f001501ba81b64248e03770463840940022075f000b81bb41faa06eb03008136423e2036b01b780664021a019f03ee81f8c108a08390370806ac0dde117700478039c23f203a7036980d14219611ff05c9406ae06ea06d9081281bac0c02036f036e81b2c0d8e06d104678282c0b8a05f502f8823b401c600e7043581b5c0daa03b106034067e002a0375036c8491c06ee08c70812800440ebe0017037683f540c0206cb03638067c119e05db028b817b40bea00e308704067e002a0375036c8491c06ee08c70812800440ebe00fd03b481d94002e06ed07ea8136423e2036b01b781b2c0da206c7036e82264093e06ef08bb8038c01ce00e903fb81b5c1d3a008f088f8287c0e5210cb066f81ed41d1e07d108fc82784156a0b9280ccc1bb40dd606cb03638210c0b0a0a2f05a983a040ddd010d800a80dd40db2124701bb800440ebe00fd03a481d2c002e06ed07ea8231c0dd60601026c847c40d9606d1036381b741132049f0086820641072083108c082bcc11ba06e5028b813e40dc21105009d8159c0ad206e300ce834841485013b836c84094216206cd036a8291422ea0be10870817ba021b001501ba81b64248e03770463840940022075f007e81d2c002e06ed07ea81bac0c0204d908f880dac06de10b1036681b2c0da206c7036e82264093e010d036a8291422ea0be10467843cc14160ea1036b8222c110e06e105f2820ac0dc606d3044d8067421960b928086c1bac0c0204d9000a80dd40db2001103af847c4248e0377036581b440d8e06dd044c8127c0fee003903778038c04b606d7088f82d4c011e10cb0445820ac11360b91013d4023e0dde00e3036b80f1c2235003982b68222c21e5001783af848a20023001501ba81b64248e036b01b780ddc0d9606d1036381b741132049f037481ffc002e06eb026c8154420b60607051681f740fd207ed03f7820f4106e0891037680044011e075703ae81d540da611210575400460dd20017037581544093e060704488383c0ffe0a2d03768416c0fd206d1036e813641c6e001501ba81b64248e10b1036681b2c15620c2b036381b140616010d00ba804ec0dde0313000882d4c0b9606d701ea8369c01c60a1302cd81b9c043a0aa903718158c0daa0a7f003882baa0023001501ba81b640dd200170375815440ffe049f051681bb402ea013b037780c4c05ce0199018581dac0c0e089107078241c0dc2105b041b81d440da206dd026c838dc06d606cf01b78344c12de097901bb842c40d9a06cb0363822640b720e11016d80b7c1ea2020901088084c21ae06e5029f803a4044a0b05017d8157c1056055d036a811640dc600110256828ac138201cb001c8291a027706e903ff8005c0dd60607048381b840aa2049f051681bb41122105b041b820f40ea204d9036581b440d8e06dd044c8361c14b6055b087981b8c160a06e50104844141486071d038f84612011f06d903b581bac0c0e06dd036581b1c0da200fd008080c4c204a06ef0501843cc141608d904268326c0bdd0017837481ffc002a0375036c8491c06d6036f01bb842c40d9a049f036582ac4185606dd036381b440d8a0f2b000b83bb40eba008f009d81b4c1b9a00ff005581bb414aa083f0301827a40a96054302bd8383c033e06e500f4806ac062e06ef05248280c0daa1055004e802d423c60b1908f48385c1ae6003f038982c9c0dae0de30812829aa035706ed036981b640eba0eed048c83f5414ae08fb016283e1a033f06e9000a80ddc06ea008f009d803fc0dda083f036c8491c002e075d005581ffc093e06cb0363800641faa032b018b8462c0ddd013b80478005406ea06d9000b81d741dda0f2b037481ffc248e0377085881b340d9606d1036381b741132049f0558830ac0d8a055306c081bb41c5e031f06258041c058e01530372813442006013b038e81bd41302019f04a381fa4141a0a2902be814940dde024100f7806ac233a116b05d580adc02960689036b8317c08760d8480cfc1b140d8e06cb0558830ac0dd210b103668005406ea06d907958023c002e075d01bb83604033d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x861040c81674117210f302f7817cc217205d70401820ac0ff6045904f0837d2021b084302c2842ca015b0011000a80dd40db2008f019681bac06ee1247000b81bb40c02049f026c814fc063606ef01b580dbc0dba06cb036381b44015a0e8d0671402b6002a037701ba81b64248e0011000b81bb4011e032d037581804093e04d9029f813e406d6) (ReplayFast.packedGroup 0 0x56c14fc015a))))
def a3 : List (Nat × Nat) := [(8,0x1c20c905a02440e0034), (11,0x50018007d0388104070020), (28,0xff07e83e41de0ea07403901c20d806102bc144078), (62,0xaa8037017809c014004), (71,0xa003841920b404882000f0034), (86,0xa004001fe0fd07d03e41d00e407083781b00d406803301920c205e02d014409e04c024812208a04401f80f006002a8134070034), (112,0xa003841920b404881e007e034), (134,0xff07e83e41ca0bc050827813809804902280f8020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143066f826040f960165058c83b1c02810165837581d7c0e1a003b038981b5c17ca03c706ca841ca028306cb036881b1c0dba089903758005406ee0375036c8491c002211f103af800e4011e0e5f00a18337c2162011f037280dbc0d9a0ef703d1802b40f960a05021181b1415620c2b04c0805040dc207fb026c80dac093e0eed054081c240e0a034d088f82bac1772033905da820bc240a11fd06cc81bbc0bf20f3e80a1c05040dc2011f0372802b4002a037701ba81b64248e001108f881d7c0dd6003900478041c09b2036b01b7842c40d9a06cb036881b1c0dba0899024f82ac4185606c503c1835cc164a0029072f811341f0a07a1069781b9c10460b6f054082baa028310b1008f81b94002a036f036683bdc015a07fb01bb80dd40db212470008847c40ebe06eb001c8023c020e04d9036581b440d8e06dd044c8127c15620c2b036282e0c0f0a09830592800a414760f85077680382023f00ad03fd8005406ee0375036c8491c002211f103af81bac0072008f00838136406d6036f085881b340d9606d1036381b741132049f0558830ac0d8a011f088f81b5c02860141037081e94082a0bff0576811640fd20ec7057581e8419be098100a9c00ec141d0143836581b1c24190141800881dfc002a037701ba81b64248e11f103af81bac0072008f01428136406d6036f024f81b2c0d8e0141013a82f3c02a61101087c81bb40b2e0d6280a0c00440efe011f005681fec002a037701ba81b64248e11f103af81bac0072008f008380a1409b206cb036881b1c0dba0899024f805940282121105ef809dc02860b6280a0c47c40daa0141049080ccc17be07e70760405960d9606d1036381b74113210b1066f81e8c083e0ef100a281132028306d5049080dfc22c5011f805681fec002a037701ba81b64248e001108f881d7c0dd60039004780a1409b2036b01b781b2c0da206c7036e82264093e0ab1061581b14023e06ef02fc82f941ac606d703be80c8c0ed60141020a8107c0dc2078504c181c7c1a8e09c5039c8054c1136079b021881e840dc6019d065a827d41ebd0153836c81dac0646075f08f88491c21d20db7088681b8a02830011000a80dd40db206cb01b580dbc023e06c7037581bbc0bf20d6301918432c015a03770923847c40ebe003900478054c020e0285026c842c40d9a06d1036e82264093e0ab1061581b14156a044d0629843a41a960141037181b8422d60053068a840e2023f00ad000a80ddc06ea06d909238004423e2075f0375800e4011e0285026c81b2c0da206c7036e82264093e031b008f82ad4089a0d4b034781b84215610f906b481bb2023f001501ba81b640022031b01bb8491c23e2075f0375800e4011e0285026c81b2c0da206c7036e82264093e0415020f81b840f0a077f08fc809dc04ea025707528226a015b001501bb80dd40db212470008847c40ebe06eb001c8023c050a04d9036581b440d8e06dd044c8127c0da600ab055a8093c015a06ef08ff80c6c023e06e50886810540dc60d5503704047e002a0375036c800440ebe03770923800e40156049f0375813640d9606d1036381b74113206d3055a847c4011e00ad08ff83fd4020a024f083483d6421960107085881b3415620c2b036282c64023e013b838682602015b013b03698432c00720107037581364002a0375036c8491c06ee10b103668127c0d960ab1061581b140bf200ad029f814140dce0b6f00b281b941dde0b1880b2c1bac093e04d9009d802b4125206e3036581b440d8e06dd044c81b4c0022001501bb80dd40db2124703af800e40156089b055a8432c0212028508f880dac06de0ab1061581b14083a0415020f81b840f0a098303bf81c7c033a079b06a3810e40f420097079b8489c241e09c5019181ce416be0d26809dc1b4c0022001501bb80dd40db2124703af800e40156024f024f81bac09b206cb036881b1c0dba0899055a847c4011e0175085882ac4185606c50884804ec0dca0587088681084082a041f037681b8c0dc2109f04c1404ee0db2032d03698432c02ea0109008381d7c0d9a06cb0558830ac0d8e06c5058c8078c00a60029070b8260c0e26041902128025c213206e103a3806b4143500ad8375817e40da60011000a80ddc06ea06d9092381d7c007200ab0127813640d9606d1036381b741132049f044d82ad4219611f10047805d402120107085881b341f8a00ad02cf816840dce06d701ea801040b860b19025881b92015b06d3086581bac0d9a05c502e580f54096206e5058c802b41ae6079b03d08292c020300290070c2dbc0dcd00ad83698432c0d960ab1061581b1c0d8a0cdf04c081064084a003d038981b840dce00970105824ec0e8a0a4303714023e24aa05570055400e60dd6001501ba81b640022075f08f88491c06ee10b1036e81b2c0d8e06d1000b81bb40c02008f018d81bbc119e00e10080800e424aa05570878815140b6e088b079b843ac0a2e0ec50371400e60d8e06cb08588005406ee036f01b581bac06ea06d9092380044002e06ed004780c6c0dde075f0070804040e9e010d030083a840dc20749039e81d0c1ac606e50467813640d9a06d1036e82264093e00ad028b8142c1d860513073783cdc161a06e30373820640b3a08b903ee81f8c0fde019d00ea804ec0be200390415815bc08b20df5037b81e0c22e611850841806541eb1013b82ce81b9c0a1606e303638005406de06cb04768136406ea06d9000881d7c248e036b085881b340da206dd044c8127c07de05e701f8842e40dae06d50020809741baa098f04b68266c134a096904b282584133e099704c9804ec0872082f084183c0c15d610cb04c5404ee002a0375036c8491c06ee10b1036681b2c0da206c7036e82264093e0ab1061581b141cbe0a07076380494070a0a7f04c08420c1dfd00ad836381b2c2162001501bb80dbc06d606eb01ba81b64248e0011000b81bb4011e031b037781d7c01c2010103a7804340c020ea103708358c0dca08cf0196813640da206dd044c8127c0159) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x109c8047c1b140d8e06cb0558830ac130210b10366800f40dce070d000881dfc19be07a3000a80dd40db20039019381d7c23e2036b036881b741132049f05a282f3c04ea044f01a6848141e010039800a80dd40db2001103af847c4248e0377085881b340d9606d1036381b7411320ab1061581b140dd604d9001c8041c0216008f00568047c0dca) (ReplayFast.packedGroup 0 0x8f819381d7c248e037703898023c0502))))
def a4 : List (Nat × Nat) := [(28,0x1c20c905a02440f0034), (71,0x7403841b00c906002d01600a104882180f20710340134082034014805c010007), (112,0x2300d605a02600700340100064028008), (128,0x4601ac0b404c01540700340100064010005), (157,0xaa808a043005c01e00a), (169,0x2300c905a029012208c04280e006e0340100064010007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8480bac1b2c0d8e001501b78023c15620c2b085881b340d8a0a8103698153c06d606dd03688152406ea06d9001c83cac002211f1092a81d7c06ee0327062581bb413ce01e903fd83bb4248e0899024f803f4118e0fd503a58409402ea08fb073982a5418920193090881b8c0daa05770573405d60db21025036981fec0ebe11f1085881b740da207e903f7820e41622034d05d48422c21360335054281b54148a057901e98315c0bee05ad02f84047e0d8a06c7036582ac4185606f504c0842c40d9a001501ba81b6400720f2b0008847c4011e125503af80ddc064e0c4b0376807a40a92054f092380dac06de06d1036e82264020e02c700ba82c8c056a02b70645801141ce6029f036b81bbc070605f705108445c1e2206e307e2813e4148606e08047c0044002a0375036c800e4064e0f2b03af8491c06d6036f01bb842c40d9a06cb036881b1c0dba0899024f82ac4185606c500478134409ba04cd0295814cc0dca0ef703738047c0dc207a500cc83bb4150206d307c581fec1706094701a681e14130607330199800a40df606fd059181b54006e019f06d481df40ed600170149830e4138a01c9017381cd419220e9c80cfc1b940db2032703af81bb41b62077d03b58005c18720dab04e28080c1f250199808f81b842162008f026881b94002a036f036683bdc00720f2b01ba81b64248e0377036582ac4185606dd036381b440d8a0199036983e2c17060f0880ccc047c0dc2008f026681b9c09a206e500088005406ea06d9001c80c9c1e56075f092380ddc216206cd024f81b2c15620c2b036e81b1c0da206c501268312c0dda0e8f08c681e141306041b06a38478c032f120b00a0c041c1199011f8047813340dce04d10372800540a66052b026e8004406ea06d9001c80c9c1e56075f08f88491c06ee10b1036681b2c0da206c7036e822640efe0efd008f81b8c033a014100cb8093418960adb04a180a7c1ce6118703774065e0dca06d9085881b340d960ab1061581b1c0d8a06d303fd8065a028306d903af81b94216206cd077e81b2c15620c2b036381b14150206d303fd8251c0f960da904c18005c0412029300e48277a023f008f026681b9c09a206e5001c83cac0022001501ba81b64248e0377085881b340d9606d1036381b741132049f0558830ac0d8a014103fd8047c1dda0a8104a381f9c0f96089301a64047e093e06cb036881b1c0dba0899000a80ddc06ea06d90923800440072008f026881b94099a06e700a081fec0ebe10b1036683bf40a66052b079582ac4185606c5008f8065e128e07cb06d48260c002e017380838478a023f049f036581b440d8e06dd044c8005406ee0375036c8491c002200390047813440dca04cd0373805040ebe10b1036683bf40a66052b026e80c9c1e5611f10558830ac0d8a024d0625836a4023e0e1700b9824f404fe0bce808fc023c09a206e5001c8005406ea06d9092380ddc216206cd036582ac4185606c7036281bd423c6011f04c0405ce0db210b1036681b2c15620c2b036381b141c2e0983001e81e8c163208e3004e8041c230606d480a0c1b64064e075f08f8842c40d9a06cb0558830ac0d8e06c503698432c049a0b9108c882f3c0dee07a304718385c21fe06d48047c0044002a0375036c800e4064e075f08f88491c06ee06cb03638023c0da610cb012682e44015600ff05c9803f4118e06ed03a58409404f60193037180504179e0b4508fd8480c02db05f70467805960ae601438285817b20283008f00088005406ea06d9001c80c9c0da610cb03af847c406ee1247012682e4c172200ab007e81d2c04f6019303718295c013a00ff0376842c40dc20ed5087e4023e0022001501ba81b6400720327079581d7c248e0377085881b34093e008f03c1835cc0282073300b282c6c01fa06ed03a4805b40dc201430855846341f1606e5020d8432c1d91016d800a80dd40db212470008800e4064e037703af8059401fa074b085881b34163606ed0463805040fce07e503f48023c0ff60f2b08f880dac06de06cb036881b1c0dba0899024f805b417520ec1052280cd4216612070739805c604960d6c80b6c1bb40e6607d703f281fa41ae6078303fd80dac06de037501bb842c40d9a06cb0558830ac0d8e06c5077680d140362016d085a817dc119e0e6f04ed813e422e206e480b6c1b640ebe11f103778291401ce037f089d40596028207d703f38023c1ae607fb001c8005406ea06d9000881d7c23e2124701bb842c40d9a06cb036881b1c0dba0899024f80a14020e010900828050c0efe0b45038f8113c1432079b037183c1c033a122307ac4050e028207e90047835cc0ff60039000a80dd40db2124701bb842c40d9a06cb036881b1c0dba0899037082ffc0dca11e3059283bb4147501418047835cc0f0607fb00088005406ea06d9001c80c9c1e56075f08f88491c06ee10b1036681b2c0da206c7036e82264128e10cb01268047c23c606e50917805040212121d037083c2c15da027b03478450a0283001103fd81b2c0da206c7036e822642162003907958005406ea06d909238251c011e078303668432c06ee0d73008f8478c0dca122f012680c9c0ebe11f1058d803f40dda074b0855809ec04ea12190908848140da9011f8008800e40ff606cb036881b1c0dba0899085883cac002a0375036c8491c128e024d086580c9c0ebe11f101b580dbc06ee06cd013f80274020e121d084382c6c01fa08c7037080e740dda074f03a58211407a610b506c8809ea011f07fb001c83cac002a0375036c800440ebe11f1092380ddc216206cd036581b440d8e06dd044c8127c19be07a303e58251c011e06e5020f8113403de0ef1013f8041c168a0b1b0056c42ac0dd9008f8008800e4049a10cb036281b1c0d960ab106158260419be001501ba81b64064e0f2b03af847c4248e0377085881b34189606ed074781dfc011e0b19013f80274020e0bcf013a83f9c240a0f488047c00440072024d086581b140d8e06cb0558830ac1302001501ba8023c0db1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d0502812bc1ded011f836581b1c002a036f004782ac4185610b1036681b14150206d302a780dac0dba06d102a480dd40db2003907958004423e2125503af80ddc064e0c4b03768279c03d21247044c81bd40df606fd04c0805d4050a010701638047c164602b5015b81b9c1ce604cd021b80d8c1a1206d50908809ec1f8a08d302fb814941c2a) (ReplayFast.packedGroup 0 0xccc14940a2e09d90469806741ce6094280bac13140986))))
def a5 : List (Nat × Nat) := [(71,0x1d00e106482d0122034), (86,0x3541920b404881f0098034), (143,0x70832416809102a80d0012005), (160,0x8c830010004101c00c004000d), (161,0x8003fc1f40ee070833c17c07e), (178,0x8003fc1f40e106782f80fc06f), (182,0x3fc1fa0e106782f814209204882280fc06f), (184,0x3e01e008003c81d00e204d02480e0060019), (185,0x14104c01e40aa0380100064010005), (186,0xf607483781b00d706482d014809c04c025811808804281580aa019), (203,0x8c8300130084040015c0aa04402080e00600240100064010005), (204,0x7e83e81f00f0070837c1680a104001f00f207103601a00b005602680e0068030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80b00e4406760bee06cb03638367411da0e7302f78039e18be02bc8072c023c0a92054f03fd8047c0022001501ba81b6400720327079581d7c23e2124701b580dbc06ee10b1036681b740d9606c7036882c6c01fa08c7037681d3c0eca07690812817dc119e00e700ce81b5417c200e5036b83a740e5207b500e4c072416220203847d8276c1ce6059480e4c206c0b5a0b17060a8070e04c2057880cec005406de036b01ba81b64023e07fb00478153c0a920011001c80c9c248e0377046381d7c216206cd058d81bb401fa076503b481b2c0d8e08cf0073817dc204a074f036e81b440386019d036b83d4c0e5207b506c68213410a608d3028b8236a038705f702a4830b41622087700d5c145c0bb5019d82fb816b411b608ed00ccc0ebc1b1900e7881281b740d9606c703688039c01c600e9036a81b5c1d3a037d039481ed410b20d8d02b2805d6075e081c808fc0164002211f1004784954002a0375036c800e4064e0f2b03af8491c06d6036f01bb842c40d9a06dd036581b1c0da206ef008f81b9403d20c4b064981bb40dae019d02a78152413ce017504638291406fa01aa80bac1b2c0d8e001501b78023c06ee03750008800e423e21255002c81bbc216206cd008f81b9403d2019d02a780dac0dba06d1036c83cac0ebe0327062581bb40a9209e7077b8491c11320ab1061581b14020e02c708f182c64056e0e1704c183854053e003f03d181f2c1d1e0a05037380664088e017480d5c1fdc0dda06ef036c80c9c0ebe11f1036581b1c01fa08c707ea81d940ed210250073803a41d3a072903da8216414e2025b019c836d40dc608a30739823ea033b06d9019383cac0ebe11f1092381b4c172200ab007e8231c0e960a57013d80b141765011f837780164002211f1004784954002a0375036c800e4064e075f092380dac06de0377036581b440d8e06dd044c8127c023e019d00e1806ac039207f7036982e44015600ff007e83d040dda074b036b842ac04f60bcf012d82e8c069901c9800a80ddc06ea0011036c800e4064e11f10047849540386049f01b780dac0dde011f07958491c216206cd036581b440d8e06dd044c81fec039206d701e982eac01c601dd00f78231c0dce0285008483904083e041503c283ad40dc2037f05d4848741a0101c9800a80ddc06ea0011036c800e4064e11f10047849540386037d03fd8005406ee0375000881b640072032708f88023c24aa06ef00d58070c093e036f01b58047c033a075f092381b2c0d8e0a7103da81ca403920285007e8231c0eca076907aa407260d8e06cb000a80dbc093e037701ba80dac0022003908f88023c24aa06ef008f81b64064e019d00e181fec03560a7105a183cac0ebe06d1036e8226422ca11db0309842ac0efe0bcf090d809ea035706d903af847c4248e0c2f0073806aa038b028505fc4070e0dde06d903af847c4248e06d50522830bc03570259046381bb4050a0bf90855406760db2075f08f88422c067210ae808fc1b64064e075f08f88491c0d9606d1036381b74113206e3012b836840dda10ab03bf8067404f60c33014280a2c218a06d5007e8231c0ff601c2802cc004423e2008f092a8005406ea06d9001c80c9c0ebe124701b580dbc06ee10b1036681b2c15620c2b036381b14150206d303fd801640dca011f0377806ac0dc6025706d081bb42156077f00ce809ec18660285014581b5401fa08c700e1c1d940ed200e3007483a740dae072900aa8086406fa07b500c58422c14e101ab808f81bbc00b206e502688023c0d8e06cb0558830ac216206cd036282a040da6054903fd83bb41d8e001108f884954002a0375036c800e4064e0f2b092380ddc0da206dd044c8127c035606e7028183904085a041f03c280cd422c20ec1036b80f4c0fce02a101cd806b60f3a0a2680d5c1bbc0d8e06cb0558830ac216206cd036282a040da60f2b036c8491c0da206dd044c80774053e02b7016180b1c22d608c7038380114148a019f874382602023f0059037281b1c0d960ab10615842c40d9a06c5054081b4c002211f1004784954002a0375036c800e4064e0f2b03af8491c06ee06d1036e82264023e06ed000b83684186e010701638064c0dc6019f03738077419a2116b036b81c1c008a098101c182882033f001501ba800e406ee06d90008847c40ebe032709238023c24aa011f037683684186e01930371815cc00b206e5036381b2c15620c2b085881b340d8a0a81036983b1c0dba06d107208347c083e109b03c24047e00b206e502688023c0d8e06cb0558830ac216206cd036282a040da6054902a78004423e21255000a80dd40db20039019383cac0ebe124701b580dbc06ee049f036e81b4413ce10ab0275817dc0efe011f029f8142c0a0a06e303738067403ba0943061b839cc11a5011f819381d7c03da0ba700d680b2c1762010b87e98234a00b3008f036381b2c15620c2b085881b340d8a0a810369815240a9e001108f884954002a0375036c800e4064e0f2b03af8491c06d6036f01bb8127c0dba06d100f48312c0dda09e7008f8385c13060709038581c140f460e8f03bf8042c0bee0059014280b1c170e027b015b8067405ea06e30285815cc159605f3015381b5a00b310b103668005406ea06d9001c83cac002211f10047849540ebe037701938312c0dda049f01b581b140d960ab106158047c1c2e0709038581c140d8e098303d183a3c021605f7038380dbc150206d302a781b740da2054904f383bb4248e0899007e8231c1faa07490812842d400b206e304718142c0daa0be1062d81b5c110a0e830443401660efe01e900ce82e1c1286027f014480164038601c505214042e0efe06c7036582ac4185610b1036681b14150206d3077681b640ebe1247036881b74113206ef0085803f4118e076503b48291401d208e3074e81b8c0432019d012b828ac05160b868085c1dfc0d8e06cb0558830ac216206cd036282a040da60eed03af81b440dba089901428042c170e107300ce8428a0333077f0376847c40331) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1108f88023c24aa001501ba81b640072032703af8491c06d6036f01bb81b2c0d8e019d06d0843a404c20f0480cec00540d96011f03638233c0bee00e501638023c0a92054f0008847c424aa0375036c800e4064e0f2b092380dac06de10b103668127c033a03ef06ce823b410c20e73015a8137403da053e80cec17dc0daa11f1036e81b44033a) (ReplayFast.packedGroup 1 0x72623b20da10874848440dc60cdf04c081e8c0f96041f0507800f41de206e700f783902033b06d5007280a14023e))))
def a6 : List (Nat × Nat) := [(44,0x1c20c905a0244068009), (114,0x5001c20c905a02a4122034), (115,0x17807c03dc16e08003c81d00d0038), (133,0xbc04001fa0fa06e035410007c03c81a00b0038), (143,0x1fc0e106482d0122034), (186,0x7503981c80c205d82dc1660a2), (204,0x3f41f40f305f02ec16e0af), (206,0x1fa0e106482dc1680ae05482440fc034), (207,0xaa80cf06482bc1520960450220014006), (213,0x10007e83e81d80e106f82f014207c), (214,0x7f03e01cc0de06c035c18c0b6053821c0ec056), (225,0x7803bc1d40e606702b80e202f), (226,0xa083c010007103701a009a030), (228,0x5540bc05c02300f807803841920c005a02a4130091045022010007d03c81c40d004101c00d006002f0100064014008), (257,0x10007e83e81f00f207603901c20bc05a01f00f2034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10501088093c23e212550821805ac01360eed0365830ac0dba06c7036881b140b3a05a1036b808840f0a098306a38229c1cc60719043f81e3c1712089b05ae82d9c0a420515029181b840dca0f39020e82aac14160f5703e980592030b06ef036a8041404220eed036582ac4185606c502f5817b40b3e05a1037381b5c030a0221837b83d9402660e1680c2c16840daa01050108805ac01360eed036582ac4185606dd036381b440d8a078504c18351c114e0e63038c821fc0f1e033b05c482d7416ce06e1037282994083a0169050580554106a017787ab805960fea03aa801cc1bbc0da60ab1000a838340ec20eed0365830ac0dba06c7036881b140a160573001c805dc030a025d07ad81b540136010500b28410c049a02690375817e4042205eb02d081b5c1eca078506a38398c178d021181f380fe4118e06d880b2c2ac4002a0e0d03b0800e402ee0f5b004d809f404ba06d50377815cc0a1606d308f881b2c185606c703628064c183a0275036b817fc02ca022101f981bac21e205b702f5400e60dde0573028581b740d9606c70368800e40dd604d902fc8084404d2026d0110843c40a9a054502db817ac0be608490508828240dda05d1019180c840db2106d0133c0dc414810221837781bac0bf204d902858125415620015070681d841eba0221013380a44027e0f8300f3808bc1fee06e50158c13bc12510291836281b2c15620c2b07f18385c0da60e0d077683f9204cf06eb026c81ab404ce106c8110c1b140d960ab1061581b1c002a0e0d03b083f8c130604d90377808842036026181488349204430f5d036281b2c15620c2b0363800541c1a076107f18260c1c2e06ef02fc813640a160495036983bb40dba06d1043881e2c08ae042d0373800f422f201d500eb81b94125204eb027481bb40dc2032305be81b6401360ed1060e843840bd50211801c81bac09b206ef02b98142c092a06d308f882ac4002a0e0d0365830ac0dba06c7036881b1404221043092a8093c04d60225003080884051e0cdf04c080a44156a04570438810b404c206e7049480a9e03ae093c8148c1b8409b20495000a8107c084a06e507fb8081c18fd028f824a8404416a90267837582f6c1e8502618170805ac00c2024f08f884954208604d9024a82ac4002a0e0d07768048c0dca0b1908dd800f4007e06d70373809060b620c468091c1b140d960ab1061581b1c0dea0983000a838340dc2071d013580994047e02470127847c424aa1043026c812540ec20eed036d81b3c09d6041f0271813bc0dda0ab5022b82edc02ce0789021681de40dce003d05b782c641bda012304e68308c1e96076d0482812d2044304d902858125415620015070683bb40d960c2b036e81b1c0da206c5049a8406c20220cdf04c081064127206e7001e80882044b06d30127847c424aa1043026c8125415620015070681d841dda06cb061581b740d8e06d103628007416fa0a6d070183fd40e3206e1049c8385c126a06e7038681c3c012e009d0110c24f4163201d703728086609d209288108c1bbc0bf204d902b98142c092a06d30558800541c1a076108f883bb40d9606c7008f830f40dc20193013a844040372106d049482be41e4a07b9027a81bb41c22019d005580b9405b608b303b581b6406da01ed852080726234207b48055c1b4c15620e0d0776802aa033b009b017083c8203270ab1070681d841dda0192801cc1bbc0ae606d30558800541c1a0761077680934023e0165001c8064e0e8e074d013383f8202cb06d3012681bbc0ae60ab1000a838340ec20eed0365830ac0d8e06c5019380c7404da06d9037683f8c1c2e0983074782df401360c1d042b82a5c0dae0ea7036a8293c0682015381b882b2a023f06d30558838341dda027d0140802ae01261089069e400e623e20ab1000a838341dda06d30126830f40dc20f1707fc83cac0dde050b024a81d840dba06cb036381b4412360039002c81b3423ba00ab0376817dc1d1e0845057c83f340f0a05db04f6813440862101102e6839cc01ff08a502ca402ae0d9a06d301268142c092a0ab1000a838340ec210c102fe8005415620e0d03b081b4c049a06cd0860847c412360eed061e81b841ff20f770055401660dba06cb036381b4410e204db080d400e60da6024d0558800541c1a076108f88246c1dda0c3d037083fe40dde050b024a800e40dda0059036c817f41eee00ab026d8039606e608a88055c3cac15620015070683bb40d960c2b036281b3423ba053f0268813340dca11d908f281b9a011f11e3070b401660dda11f10558800541c1a0eed036980934187a06e1078b83fe41e5606ef028581254002e005902fe822a40a7204db08ee81b3200b306ed03b581b841e5606ef02858125415620015070683bb40d9606c701bd80dcc06e2036d020281b340bda11dd029f81344088e11d906988393c05da089d016f400e60dc2050b024a81b4c15620015070683bb40d960c2b036e81b1c0da206c502fb83a3c09e20af903c28260c18d604dd022181c640d9a0ee90726400560d9606c7000a80ddc06ea06d909238004423e2075f001c80c9c011e1255002c8047c01ca06d305c8802ac01fe0b93007e8231c0dda074b0812817dc119e027b00c980bdc02ca06e28072c047c002211f1004784954002a0375036c800e4064e075f092380ddc093e07fb007280a14020e019d013d82e1c032606e30285807240daa025900a9407260dc606cb036881b1c0dba08990858815d406720489021880d2414660cde80cec016400720011000a80dd40db2124701bb842c40efe120080a9c0394020e0285002c8004423e2008f092a8005406ea06d9001c80c9c0ebe124701bb842c40d9a06d500e481bb4033a06d700a9835cc242211e3013d81b940efe10aa80a9c42c40d9a06cb0558830ac0d8e06c5066f826040f4607cb00a94072601ca02c7008380a1400b2001108f88023c24aa001501ba81b6400720327079581d7c248e0377085881b340d9606d1036381b7411320ab1061581b140391) (ReplayFast.packedGroup 2 0x2c702e5821240a0a06e7028881b5415620015070681d84034e0f5b008280844049e104300b58026c1dda06cb061581b740d8e06d1036281b5c0442078504c18351c114e0e35073181c6410fe078f05c48226c16ba08210290814540a4606e1040e83ce4106a0aab00bb40b1e0a0a06e70288809340dd604d9036a82ac4002a0e0d03b08069c1eb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x26503758084409b205f900c281444058e05cb02e2817c402ee03c3036c8005c01fa06ed03a781d0c0baa0e89004b838d407160eb080bbc09340dd611f1092a813640bf2) (ReplayFast.packedGroup 0 0xbbc1b4c23e20eed036e81b442086125501268093c04d2))))
def a7 : List (Nat × Nat) := [(10,0xe106482d0122034), (28,0x38419e0c905a02a00fc07103780e0068020), (44,0xe8070833c19a0c905a0264090034), (71,0x155023009803c815407002000c8028010006), (85,0x25011005a02a012006801c00d0060020), (114,0x8003841bc0d80668304132060), (127,0x3e01ea0f206a03401920c605a02200e8048), (143,0x17105a02a012006801c00d0060020), (145,0x17c0a604601f20e106e835419e0cc06482d013008003881bc0d203801a00a4040007), (169,0x7f83f41dc0e1067830416e0a104f024811407e), (178,0x3b81820be05782a814c02e), (187,0xa004a02220ff077038419c0c905a02bc15009003f01c40de069028013c07003401800b8040011), (201,0x1680a804801c40de06d03400e0068020), (206,0x8883f015008003e81d00d806802e00e0052008), (228,0x8003fc1dc0de06d02f813c09c04902280fc07b), (246,0x8003fc1dc0de06d030413c09c04902280fc07b), (264,0x14007f82fc1680af04000e0068020), (268,0xff07c83841b00d5068033c19a060), (272,0x155022208502b813c06e02900c8044014008), (274,0x2200ff07c838419e0c905a02a00e206902800e0068020), (288,0x7f83601ae0cf06482dc12c056), (304,0x7f83e41d00e106c033c1980c905a022010a0710280120068020), (307,0x7f83841b40c105f828412408a), (327,0x1dc0e807083781b00cf064821c09c048), (328,0x5a02a013009003401600a003801a00c0040019), (339,0x11804c01840ae0380100064022007), (344,0xff07c83841b00d5068033c0c005d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ed0812821fc1d1e0896801cc1b641f4206cd08f88005415620e0d06b2812540dba06cb036881b1c11c207610776830ac0d8a0ecd092a809340dd604d9049d8349416aa06e707fa8337c1302003d000e8107c00c211928019c2ac4002a0e0d03b0847c41dda06cb061581b140da6003901318096404b602570371800cc2086125501268093c04d60109036c803a4204a08c700828007401fb01230811403a60db206eb026c812540daa06d30558800541c1a0761077681b2c185606c703628078c19be09810091801840136010500b58005c01fa0f41046381bb40e860765036b803a40c02009705a980e240e260587043f81b9406820f45058c4048e003a0a6d038784262021306d30019809340dd604d901358093c23e212550821800e404ae06e3012c81b5404b60ab1000a838340ec20eed0365830ac0d8e06c501858078c02460981008480414062f0a6d0189c380c15fd030b826c81b8c092a06d5036982ac4002a0e0d077681b740d9606c7036880f6407ba03e904a580f9402ee0d73014782d540e3209d905a1821c4003a03710030846ec16ea06e5045a824ba02ef06d30558838341dda06cb061581b1c0d8a0cdf04c083584007601770373810b4127602f383c58115a02ef02ab055482a6c01820e028091c1b4c0066024d03758182409b2026b0127847c424aa1043001c8095c0dc60495012c81b5404b602630558800541c1a076107768078c19be0123020c8237c02ee0e4f079282df400c202f28091c1b140d8e06cb0558830ac00720259012d81b5404ae06e308f8800cc24aa06d30127809340dd604d900f18260419be060903fa809ac208604950131800541c1a0eed036e81b440dc20b7d0030805ac05c202f5017b821c40f160457021681b9c007a0b1903728048c125e053f01b882d0c08f60a52817bc2ac4002a0e0d077681b8416fa016b003081c740d8a06c70365830ac13020cdf012681bac09b2024f08f88495420860495049d82ad40dce041f0212800f40dca125301b982c6205eb0ab1070683bb40dc20b7d00308337c049e11f1092a8410c05e60ab5020f810940dca020707fb40bce0d8a06c7036582ac418560981066f81b740da2087103c58115c085a02c7815381b9a03c7033f045782d5202ef0609036a81fd409b206e3024a81b740d9606c70368801642036017700f180b1c06e2080d0485810340f1206a703c28373c05af0415049940b1e09b206e3080d801640c1206d503fa82ac4002a0e0d077681b2c185606c7036280b1c0a1a09d905a18149c181a085900eb81f440826079301d380f0c1302113d036b40b1e0dc6101b002c81b540fea04950558800541c1a0eed0365830ac0d8e06c508088150419be098101b68106410b207b5022b824e400f607d1021981b9c074e01d7001e845441dfd01e383718406c00b204950558800541c1a06cb061581b1c0d8a0ef90274814640dca101100f18337c13020419049c81b9c15660239811c824f202ef0609036a81fd409b206e3024a81b2c0d8e004b00bb813c4058e0537028683034081a041301e181b5c163a06ec8163c1b8c203606d503fa8125415620015070683bb40d960c2b036381b140a2e036d0808821640f6a0cdf04c081f440832007b01d38115c12721151021981b9c18820a6c80bbc1254009604d9080d818240daa07f5036581b1c125e053f03df82d0c10b207d103c980e9c19be047b0062c106408ad004b827980dc4125d0033801c8095c0dc60495012c81b5404b60263036982ac4002a0e0d03b0847c40d9606c7086183c5c023e01930370809d403720177004d80b14030a07f5016383a3c083206ed0727800cc00960867043f81f4414ea034105954012e0daa06cb03638252c147a0b1d02798255406e20ad704978240423b206cc8019c00e404ae06e308f880054218606e1024a81b4c04b2025b0558838340ec2011f01318064c04ea01b900bb83c5c013601850163810641c9e0e8f037681b140d960c2b037b8385c058a00c5036a81b1c00f6003301ee8252c147a03a1058e825541a3e02d70373400ce007202570371847c4002a10c30370812540da60259012d82ac41c1a0761008f8098c0326027500dc805dc1e2e009b00c280b1c08320e4f036281b2c185606f7070b81ea41d1e07830172802740daa0eed03638012c22a203410010830340e92071b01738215408f2003303728040e09a20047829e80dec0a7d00338376809640daa07f501728098c23e208b1079680bcc059e02d1008183a7411aa09bf0023800cc0dae03c1036640b9e0dda04e9027a81b9405b602970698844040dd5004b8369801ec0dc606e1024a8393c0daa07f50558800541c1a0eed036581b1c1a3e0aef01d381b9c114207d10279813a40f6a0b43037280db4091208d102178012c1bbe0357058c81b32058f06d503fa80b14018a06e10371812540dba06cb036381b440f0a043106a380cfc0912048d02868140413b20461022f8303404d206d70163801e405ae0aef01d3838b409e603710702824bc082a06eb073381b9205af06d7036581b1c01e60a3d0554813cc06e2090b0497824fc1cce06ea8163c2ac4002a0e0d036281b2c185606c704c181c640dc206d5077681b7410fe092b051e813cc1c0a0371020a8106c121606e50017826a204d303dd050e406160daa0ab1000a838340ec20eed036e81b2c0d8e06d1036c8005c01fa0f41046381bb40e9206d7081283a3c0042078508a88287202ef06e10558800541c1a0f17024a81b540da60eed0365830ac0d8e06c5060e8024c14ae0857036b81cc407120983020c8393c1ffa06e1036a81b4c1dda06cb076881fd410fe03ab01a08302414e90039836982ac4002a0e0d03b0847c41dda06cb061581b1c0d8a06ef001c81b8c04ba025f00d381b541eb6027d004d805dc03260fe3060e8215c04ea0e1706b981b5c0bfe0ea701f98328c0f7a07c702f5816840dd60c510193840840dd901778558800541c1a0761001c81b8c034e0f5b00828026c04ba06d5012f805dc0ddd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11f10558800541c1a0eed061581b140db20d65001c809ac036206e1007480614050a0107008481e1413060eb5074381b9c008a0b23058c8077c1ce9010987d081b3415620015070683bb40dba06cb036381b4417060419081b8390401c100e98558800541c1a003900d881b640daa0761077681b740d9606c703688026c020a0fe7000b8231c010a) (ReplayFast.packedGroup 1 0xe981bf80cfc1d0e0eb7068f809a410fe07c104ec81b5c00820dd4801cc095c0dc60259036a8096c04c6003307d081b340dba06cb036881b1c11c2))))
def a8 : List (Nat × Nat) := [(25,0xe106482d015007103780e0068020), (28,0x3841920c005a01fc0e206f01c00d0052020), (35,0x3841bc0dc06c0340182060), (37,0x7c83841a00cd064830413a060), (98,0x7403601a00cd064831810a048), (116,0x7703841a00cf06483181820b405782a413008804381fc0e206f02700d005c019), (126,0x2aa04401800a804802000a004101c00c00520200088034014008), (129,0x7083781b80d50680324182060), (132,0x8c038419e0cd06482d015208502400e0068020), (145,0x2200c0054024010005002080e00600290100044010007), (187,0x1f20e806c034019e0c905b02d015009004301fc0d205002400f807003701a00c0040019), (241,0x3b81d00e106c033c1920be057821c09002e), (284,0x16104c01600ae0380100064022007), (308,0x3b81820b7057823810e02e), (355,0x4601ac0b404c01840700340100064022007), (363,0x7403601aa0d0066832410e048), (371,0x17c07e03841ba0cd06482d01000710360144078034), (377,0x7403601a00c9063022410a048), (378,0x6c034019e0cc06482d012008603881a40c205001c00d0052020), (379,0x38419e0cc064830416808804301c40d205001c00d0052020), (393,0x25011005402400d205001c00c0052020008803c010007), (395,0x12808802a012006902800e00600290100044010007)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xade819ac2ac4002a0e0d03b081b8c034e0f5b0082801840daa06ef07d081b341dda0b6f002e8014c0dce050500f880cd40dae037d01f9816c406ca0a7b07f481bb4067b0017036c40cd60dce0505013e82ac4002a0e0d03718069c1f4206cd036e81b2c0da206c7047081d8423e20eed061581b140076004304c08385c0f060d4703cd81c64135e092304f7804fc1a660421037581294094e1255046483144185a04990376820e40dc205cf073082c8203e306d5036e81b2c0da206c7047082ac4185606c500ef81b5c0076004304c080dfc1de501df81be8249a030f0039037781b740d9606d10363800cc11c20fa10558800541c1a0eed061581b14092a057302858077c030e0335019e80d0c00c20b7d037082d1c082a04e90727829d4068a0431066f8260403e20b83000180d4c0daa036b81d382c041c710345824481ad4167103438019800e40dde057300ef8061c067a0fa1028580cd4092a06cd036e81b2c0da206c7047082ac4002a0e0d077682dbc00ba06e7068f810b40d6a025d0355823240daa041f074381e12067b0fa1028580cd40d9a0ab1000a838341dda06e5019e82c6416de00530373807a41a3e042d037581aac1245033d8285812541f4206cd036e81b2c0da206c7047082ac4002a0e0d03b083bb400c2009d05be81b84067a06eb02ab8406c17ca024f00da83fca067b0ab1000a838341dda006105be81b8405860f2b07fc8093415f20261037640cd6092a06cd0558800541c1a0761077681b2c185606dd036381b440d8a04d90268813740dd6005301268018405860b7d013081bb41d1e078504c1810c40e320b0e8130c1bac063a11d880c3c00cc1f4206cd0558800541c1a0eed0365830ac0dba06c7036881b14030e04d10372800a4005a0e1704c182e0c06de0c1303704061e03be003903778142c0ae60495001983e840d9a06dd036581b440d8e08e10558830ac0d8a026103c28260c086200290244812440dca06b500c382ce4068a06e08130c3e840d9a06dd036581b440d8e08e10558800541c1a0eed061581b140dee1037070b82e0c0dc2033d00d882df406d6042d003081c340dce0349002a8076c0dd6055701304077e007206ef001983e840d9a0ab1000a838341dda06cb061581b740d8e06d103628454406860b7d003080cd40dee0e1700ef840dc06de0b8301b540dbe0d9a0ab1000a8383409ba04cd08e740dae0d8a06cb0558830ac0dee0e1703c1800541c1a0eed05be801841f4206cd019e810cc06920d7b037581b5c069b055705f240cf60d8a06cb0558830ac0dee0e17000a838341dda0b7d00b5801840efe050b024a83e840d9a06dd036881b1c11c211f1044d830f40bfe033d049e8255c00aa06e7036b800fc203d033d87d081b34156200150706800c4045e06e5029f8107c09de08c9009f823c203bf06c5036582ac418560335037b8385c0f060015070683bb406860b7d003084544007206ef001983e840d9a01df05b78017400a606e7001f81374048103358558800541c1a0eed01a182df400c2071d08a8800e40dde050b02b98125400660fa1036681b2c185606dd036381b440d8a078504c1810c41a8e033f019e81b5404ba0e09019a80d14135e005305328044409ba08c881a2c2ac4002a0e0d077682df402d6071d00d881dfc092a0fa1036681b740d9606d10363823840ec20029038081b941fee01690268813bc0d6206b905aa814fc0d760c54819ac1b740d8e06cb036881e141a8e0431036282ac418560983000a838340e3a049507d081b3411c20eed035980cd408ce08c90014813440dc903438558800541c1a1151001c81bbc0a160573024a800cc1f4206cd036e81b2c0da206c7047081d841dda0c2b036281b8403e2078504c1810c41a8e033f019e81c640daa0021012e8382408be03350014800ac0dca04d1020a813a41a5604b902598212c185903358030826bc00a6041b009f8137416d501f18370800e40dde0573001983e840d9a0ab1000a838340ec20eed0365830ac0dba06c7036881b140dee0783074782e0c08320e170376840dc0efa01df00f880184013a02e305368008404da074503a480b9c14ea0335019cc09ac013103358042801cc0daa07f306b7407c61f4206cd036581b440dba06c705c1840dc0d8a0ab1061581bdc1c2e0015070683bb416de005d00848014c0dce003f00f88090203bf06cd0558838340ec20eed036581b5c1ac2003b002e80184013a0a6d0010809ac1c490039801983e840d9a06dd036581b440d8e08e108f882ac4002a0e0d0776830ac0d8a0263012d8095c0dc60495001c803a419be0981019981b5c03be003b037382764099a0d1f021682cbc113604c30263830f410a206e103d482cdc185a0f4e8199c1b140d8e06cb0558830ac01d20981066f809640daa07f3012b81b8c04b60263036e81b4411c211f1000a8383406fa03dd05bf821fc10ce0341067580c7e0fba06cb036381b8408320e2d017bc13cc14e901df80198095c0dc6003900748337c0d8a06c7036582ac418560981017b83e840d9a003d012d81b5c1ac20aa900798077c1bb20b2f068f40bde1f4206cd0558800541c1a0eed006180304127a0b7d00ed804240dc101df836281b1c0d960ab10615800cc007200e904c083e840d9a003d066f809640daa07f3012b81b8c04b60263036e81b4411c211f1000a838341dda01df01c78021406fa06d7015580c7c11aa07ed03f58203c15f606ed01a081df4181a032b00d881c7416fa0c3d017b8381c00c201088195c31840dc101df836281b1c0d960ab10615800cc007200e904c083e840d9a003d066f809640daa07f3013181b740da208e1000a838341dda086703ec81f4c03be06d706b080aac063e08d501e481bac049a01dd08a540c7e0dae0ab1000a838340ec20eed057e843d40182030b837682df41d1d01df81df82dfc11aa0c2d0357829aa030b07f306e9837640f6607ad01f280df41d3500e9812b81b8c092a0259036a8096c1f4206cd036e81b2c0da206c70470810c401d1) (ReplayFast.packedGroup 2 0xab1061581b1406fa03f301d581f740fb607d703e9829f40f0a098303cd81e5c06a6036501c580104164601dd01a681baa07170ab1070681d8423e20eed01db83fa4078e06d905b481baa06ef024d055340d960dba06cb036881b1c11c205a102d6816cc0b5e06eb061682074049a01dd020e827dc057206b7022840d4e0dce0345828280d0e0b62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3650126831440dda05f70275827c411a60e45025940e3e0a920a0681b2c1b740da206eb02ab817e41c6a11f281a9c1b540fe60fa1036681b740d9606d1036382384002a) (ReplayFast.packedGroup 0 0x7470c9d019383cdc0dd503a18558800541c1a076108f881b740da2))))
def a9 : List (Nat × Nat) := [(28,0x1c20c905a01fc0e206f01c00d0052020), (116,0x1c20c906082d015208703f81c40de034), (194,0x3b81ac0c105782a4130097049021805c016), (195,0x1c20cf06482d00e206f01c00d0052020), (239,0x3fc1dc0b705782a411c02e), (248,0x3fc1dc0d706482d015208e01a00b8032017), (304,0x2f00f806a02d00fa07103400e0068019), (379,0x38419e0cd06202ac13a04c), (389,0x8803841920b404802140f807101a0080022008), (399,0x1c20cf06482d015e0ab04f0214098034), (405,0x7603841b60cf05a0230098034), (409,0x3841920c105b82d015207f03881bc068020), (410,0x7703841b00d506703241680a903f01c407003401700a4040014), (412,0x25007103781440700300148098048008), (414,0xa0030016807d03880e0068020), (417,0x7f83781ae0d506302dc12c056), (418,0x7f83841ae0d506302dc12c056), (422,0x7f83e41c20d806482dc152078), (425,0xbc04601fe0ee07083601aa0c905b82d015208f038814007003401700a4040015), (434,0x7f83d81d40e106a83241680af054821c0f0034), (437,0x3fc1dc0da05802bc15409c049023811402e), (439,0x2300e106c832416809801c00d0040007), (443,0x1e00c004802000f207102801040700300148080022008), (453,0x7f83d817c0b705a02a414c09604801c40a003801b00d0052020), (455,0x3d81dc0e706483181520a6), (464,0x5c01fe0f607503981c20d806a83241680af054825010e07102a0140068029), (465,0x2800ff07303701800b404081c408203e01b80d0032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x125500c3813441f4206cd036e81b2c0da206c7047082ac41c1a0eed061581b140dee041f070b802040dc6049500c082df40dc20e8f027482e0c0dda0855081b81df4063a026b008482ce4020e0cff0238814fc06f6033c8135c1d8403de091b012fc09fc159d018180c3847c40062125500198153c0a9205570375802040dc60495036281b2c15620c2b037b8385c083e04d107d081b34002a0e0d077680184058203490464807bc00aa0957049e800fc0dae06e704ec840ec15bd00818558800541c1a076108f883bb40dba06d1012b8069c1eb606ef013e831440dda0e8f0275817dc14220c3d046980c9c0b0606d904078319a006301870268800c400660fa1036681b740d9606d103638238415620015070681d841dda0c2b0362806040dee078303e58107c1c2e0081013581b8c04ba01a7000283d6c0daa07f3047380e5c128e03bf01c081b5c0076025e8135c02040dd6018700c08107c09a206dd036581b440d8e0033047083e8415620015070681d8423e20eed024a8349408b201b5012580d2404fe0061062880c2a010306c5036582ac418560181037b8385c030e041f001981f2c0f0604d1001883e840d9a06dd036881b1c11c20015070683bb4010206e3024a8349408b2042d077581b9c0db2003d00ed8015400c2010705be8005c1e790081879583e840d9a06dd036581b440d8e08e10558800541c1a07610776830ac0d8a0257012e8069c000a06ef036a83d6c17ca07f3036b80e5c00760081012fc26ec226a0da480c0c061c006206dd036581b440d8e0033047082ac4002a0e0d0776830ac0d8a078504c1809ac0dc20b7d00828097c030206e3012b809740dde06d5076f824841c6a06d903f481f940f9a001708a3406061e560ab1000a838341dda06e105be805ac0136006100d881dfc0e3204d1036e81b2c0da206c7047083e8423e2049505aa810c41c8e0ff700b4813bc0302033303778098c04b20eb7061e81b5413b2014508178239a066711f105f2845241251025f8558800541c1a0eed036e81b1c0d9606d103c2809ac0dc20b7d013e806c40d8a0c2b04c18061c09a200310019823841f42076108f881bac1ff2025f03718125416aa0e4705a28092c1fee06d9061e813bc0c2200e90830814fa04bf06dd036581b1c0da20257012e8097c0dde06d503f98239c1242037f03eb80eac07ce026d81f980f4a04d701870268800c400660fa1036681b740d9606d103638238415620015070681d8409320415022c811340f360431021b81e84036a06e30373823e41eb60257012e8097c03b60061004d81bbc0daa114508178077c07a50187836e81b2c0da206c70019823841f420ab1000a838340ec20eed061581b140dca01870371807c400c20107016182df40dc2033303c28260c0862071906218007404d6026d00da80cd416aa04d9026e8479c1b6606ee819ac1b8c08620495037283e840d9a0ab1000a838340dba06d102ab8153c0a9206eb0130807a40dda02b707e68321c0dde0d79075b40cce15620015070683bb40dca01f1003082df40dc202c3001983e840d9a11f1036e81b2c0d8e06d1074782e0c0dda0ef7027981edc0666125502ab8098206670ab1000a838341dda01f1003082df4030e06e3024a81b84083207a9067e81f8c1d1e06ed001981f2c05860031036e81b2c0da206c7047080e54072e038d036b80ccc09b204cd037581b9c054b02a5091840cce0dc20419024a81b740d9606d103638238423e20015069283d3c22920cfe80f8c061c0dc60031001983e840d9a11f10558800541c1a0eed0365830ac0dba06c7036881b141632003900f881bac03d211e908f180d2400a606d7070b8260c005a003d001f82e0c0dce101f037081bbc03620b7d0131809640666027d05c583f6a03e30fa1001c82ac4002a0e0d077681b34163206e3036e81b2c0da206c70470830ac0d8a055700f8800f40076003f0373827640dae021182d48222203e30981070b82c9416a901878018800cc1f4206cd036e81b2c0da206c7047082ac4002a0e0d03b083bb4185606c5012b8097404be01a7037781b541eb607f3003082c640072018703758155c1cae06d70020800ec008606e704c08141403e2079b04914061e00660fa10558800541c1a0eed036681d84034e0f5b003082c6404ba06d503f98095c0dde025f001881b740d9606d103638238423e20c2b0362807a423d211e3002981b5c1c2e0983001680df407e6003d03e582e0c072e06e70370833ac0bfe101c801cc1b3415620015070683bb40d960c2b03628136406de008f0375400c600660fa1036682ac4002a0e0d03b083bb40d960c2b03628061c0dc601a707ad80184006204d9026880dbc0dd6008f0372400c615620015070681d84030e06e300d383d6c00c2025d036a8097c007206ef001983e840d9a0eed010881b941632003105b78014c0dce01e90282807c40dd6000f02ab817e40b3e0be502f581b5c0f8a004306e581e6c098500318558838341dda06cd058c81b2c185606c50014800c41c2e0efb001e800fc0dae06e701be80fcc0b62038a8108c2ac4002a0e0d03b08061c0dc601a707ad804140066025d036a81fcc04be0039037783e840d9a033501a98077c0dae039108a280dfc0db2087f084980844074607d3019380d9206a70ab1000a838340ec201a707ad8041405820061013e81b541f4206cd01a981b5c07220799019d80e840daa07f3036e81b2c0da206c7047083e8415620015070681d8423e203a301d581f740fb207d703e881f4c116a03a5037583fe4049a0c510376817dc11d605db06168177c10da0b1f05f480dc407a503a582ab8282c1c6a0b05072a40e8e07ce021101fc817740bc206d905ea80c9c0dda0b5b037540e460daa07f3036e81b2c0da206c7047083bb415620c2b03628337c23ea07cb020f829f423820451046481f6c07220a9c81d0c1b540fe60fa1036682ac4002a0e0d036581b1c1ae6079b03cc80cec0052002b01c780e840fa603ab01f38084407e203f9036c822d40745) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4eb008480c5406520327037781b641422080f06ad40426030e06dd036381b2c0da2008103c281344156200150706800cc11c20d4d00188155c0dd6076108f8849541dda06c506158260c0e32001d013e831440dda04eb008280b041ff20fa1036682e2c1f9a0b87076683db40ea2060508cd40206002a003300188155c0dd60ff902a48153c23e2) (ReplayFast.packedGroup 0 0x21311f1092a8061c09a208e103b083bb41a9a001d013e831440dda))))
def a10 : List (Nat × Nat) := [(24,0xe8070832416807103780e0068020), (28,0x2300e106c832416809802a80e0068020), (64,0xe106482d010a07103780e0068020), (132,0x1d20e607203841920c205a02a4144092048022810e07903881bc09003801a008002200c), (195,0xe106a032416807103780e0068020), (248,0x2300e106482d00e206f02a80e0068020), (264,0xf906f03601ae0cf06482dc12c056), (303,0xb882600b00380100064028007), (309,0x1e009804001e40e206c034012407002000c8050022007), (310,0xff07c030017e0b905a02bc130038), (338,0x17807c01f40f207102b8154070037)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab1000a8383409b20335020a81164089a008103b083bb416fa0f5b000e834140dc60721066f83454085a0a7d00704020609b20ab1000a838340ec211f10776809fc00c20f5b00c38020417c606e30127845040dda092907758359a00b3003303758136415620015070683bb40d960c2b036e81b1c0da206c5037280164067a0fa102ab81b3406de0b8505ae81e1413060437008040dbe03ce0b25002980d9613060353801682e0a067b003303758136400620ab1000a838340ec211f103698060404fa009b013583d74066a033d01278235c17b9033d824c82ac4002a0e0d077681b2c185606dd036381b440d8a0b85022681e1413060ff508de40cd6036a10688135c1b4c0932003303758136400620ab1000a838340ec211f1077681b2c185606c5092a815340a8a0f71013081d1c19be1213013d810640f5201b101948412a030306d3001981bac09b200310558800541c1a076108f883bb40d960c2b036e81b1c0da206c505be809ac030212550878815340a8a011f02dd8061c034e01b9037180c2c04f60329037683a3c064e078504c180cce0e320c428194c069c0dc603110191843bc0db1032783718126409b206dd036581b1c0da20e8f0422813c411160785049483aec08be0431037781fac091a031104ee40c2e0dc60ab1000a838341dda0b7d024c81d840dba06cb036381b440ea2074d03be83f14004206ed08a883a3c11160785075d8117c086207eb015cc27740919018783b08061a04d707610127806d41d9e018786e18007203030ab1070681d841dda06cb061581b1c0d8a0180802cc00cc0dd604d9001882ac4002a0e0d03b0847c41dda06cb061581b1c0d8a0061004e801640da600ab092a8093c03010059803081bac09b20ab1000a838340ec20eed0365830ac0d8e06c502ab8016401020181880d841a41dc1005987d081b340dd60557003081b94093204d90558800541c1a0761036e81b2c0d8e06d1037681df400b20311030580c8c064206ef036c80f24009605c505e183bdc0b32029705c18164c0f0a0d9f0083c06d41a0900598030809fc15620e0d03b0847c417c61069013b400ce23e20ab1000a838341dda06dd036581b1c0da20f2b001984954049a0255012581b4c11c2005905be81b8403020e8f05c281bb409a204dd0266804240dce010701618061a03030ab1000a838341dda005905be81b84093206dd036581b440d8e0033012681b4c11c2024b012a847c424aa1043079581d84185606c503c28260c165a0719037380074169a002100ee841a40dc61151026880424086206e5008380b0c08a60029020b8106c134e073303a182484030e06ed07e68060419de039703fc83ff2030306ed036e81b44190e018080c3c1b941a621233019e4060609e20845036a81b8c23e206ef05b982fb4146a051b07d7401660dba06cb036881b1c0066024d0369823841d3e024b08f884954208600310558800541c1a0eed061581b1404fa00610786804240dc2049905c2811341306041502ac400ce00620ab1000a838340ec211f1077681b2c185606dd036381b440d8a003300c081bb4030e0f0d037083a3c093204f103c28260c00b20061004d80424039606cd08f181b94082a0e3d049981fac0f56110702598163404c208e102a483534190e105f053940986208e06d280e5c3a7c1f420d4700494016615620015070681b140d960c2b0363806040dda11f100188061c1e1a0e8f04c181c640dba06d103c281b8409e20499001983fe41e560761077682d34004206e302188072c0dca0261013583a7c1f4204db002c83214196210890377820a4058a0e67063281b5a04d701cb037281b740d8e06cb0368806040dda0ab1000a8383423e2003100c383c341d1e0785077681b1418560983038c81d84169a06e302188008422a206e10278821140d9a11e30014809ac082e041b04d381d1c04f60315019480c9c0dde06d904a48203c0ad609dc8135c005415620e0d03b08072c0dca0eed036281b2c185606c700c081bb423e2003100c383c341d1e098303668478c013a00ab00f481c6400420261036e81b440f0a0b4d0371810c40dc20499001983cac08aa0ba1022981fac0a9e0549064381bbc062a11e68130c1b740d9606c70368821c411c206cd03698422403e3009d08f14072e0dba06c7036581b44030206ed0558800541c1a11f100188061c1e1a0e8f03c283bb40d8a0c2b04c181c640ec20b4d0371810c400421151000e81b8409e20499001983cac09a20415071e8353410aa08c9049981eac10e20791022f81b4c211206cd004e80b1423c6110702598163c13e2082504138072c1292105f05264072e0dce09d9056f4061e030206ed001982ac4002a0e0d03b083bb40d960c2b036e81b1c0da206c5013e809fc023e0b7d008483e8411c20e8f036681e141306071908f1839d400390181801983cac00620ab1000a838340ec211f1077681b740d9606c7036881df4063a027b061e809f404fe02cb008f81b8402120fa10470812640d9a0261020a81154069206e300d383d6a00670f2b0558800541c1a076108f883bb40d960c2b036e81b1c0da206c500da800cc0efa031d0628830f41806027d07cc81b840dca0d05055783e8411c20cdf04c0837f40d9a10370135400ce156200150706806d4006211f103768020404fa00610084800cc14e50109826d81344007206e48040c2ac4002a0e0d00da81d841dda0b7d068283a3c19bd0033837680c9c0db2080f018a81bbc06520ab1000a83834036a076108f883bb404f20f0d03a881d340dc2001d06e2805ac236d00318558800541c1a076108f883bb40d960c2b036e81b1c0da206c5001983e840d9a01870268800c424aa0557037583fe40102078504c180424089201b50225807bc1a0a027d003080b04029a0c5100f88014c00aa06ed001581c0409d604b300a58163c1fa602b9018a80ca4039606ef0807814fa02130ab1000a838340d8a06cb061581b1c01020983038c81b740da207850019800c40aae06eb02a48153c0211) (ReplayFast.packedGroup 2 0x59020a812640aae04590226800c409d206cd019a80204067a06e300708065404fa013708f883bb40d960c2b036e81b1c0da206c5066f82604170607a90002840dc1de2018905b7805140dce0a7302848182c1f05033d836681b2c15620c2b036381b140862042d04c081b9c020301db049e403860062003303758126400b204e902ab83e840d9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfa102ab81b34066a04590226804dc010200e1004d80534067a0d7303d0810dc0dce0b6f00ed81c04205e014b01c5c093c11f1033d8558800541c1a0fa1001981bac09b2) (ReplayFast.packedGroup 0 0x20600620ab1000a838341dda))))
def a11 : List (Nat × Nat) := [(24,0x70832416807103780e0068020), (25,0x70832416807903880e0068020), (44,0x1c20d4066832416808803880e0068020), (64,0x3e41c20dc06c034019a0c906202d015208803880e0068020), (128,0x11804c015c0920380100064022007), (131,0x57e088024010e07102480c0040011), (132,0x8c03841b20c905a00e0068020), (192,0x4401c20cd06482d015008803880e0068020), (195,0x5c02200f004801c40dc0680280080022008), (229,0x2500e105a026410e06801c00d0060008), (248,0x12904c01e40aa0380100064010005), (304,0x12805a02a010e06801c00d0060008), (309,0xb804a01d20e106683241680a803880e0068020), (348,0x8003f41d80e607203701a00cf06503181840bc05102380f804e), (389,0x4402000f907a83981c80e106683241680710368138068020), (403,0x10007e83e41ea0e6072038419a0c905a02381020710300138098034), (404,0x7c83981c80d806482d010207d0388144068011), (409,0x110067823c10e0300100044010005), (410,0xe807083601680880388144068011), (425,0x3341920c2054828812408a0428154032015), (434,0x55406683241840a9051024811405500c8054014004), (439,0x55408c03341920c2054828813009204501540920380100064014008), (453,0x7402e01520a604401c40d2049)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x500a5802e6007e00b880a5c2ac41c1a06c5036381b2c1856098103718001419be06f703b081b840362077f08f883bb416fa027d013c8091c049e10430375809dc0c16016b00ca801840e3a0b19002e801540dca022f008f807cc02660f35051582d4c043a0587037781bb41606032301e181b62023f01fd00fb837b4184600bd83958058a017306e3001d800f40e2a06d70373828ac0b5200a382848130a006f06dd036381b440d9608710369847c415620015070681d84006200590370806c40efe0eed05be809f404f21255082181c74006606eb026c818740df2078306b98351c0f2a079303c8800dc092a0445005183d8c0dc900a3832381b8c0cae062d004d81d841dda06d3004b8186c0c4e06e100d881dfc23e2027d013c8093c0c9a023f0123818bc0ce21043013b805ac032a0305003081c740ca606eb033e819cc0c52063d033b818640db606cf031b802740e02011d030f82dbc00ba0053032f81b9c045e01f30337807fc03f201fb0114837bc013e063106f8802f4129e00bb005c802dc0c76067b0320818d4023e00a300c78055c139e0925030581bbc062202f9037680b4c16b500a383738198c0dc2094103128192c0c160687032c81dfc0ca6066708f8819dc0c6e017d02848059c0cda04c70491813bc095206850377819ac0145011f83378198c1282065703128192c0c160687032c8199c0ce6018d05158057c02aa05090334819b4098e09230113812a40d0a00a3817780c440636065d033f81a040c8a0616804fc003400e20a2b039783092013b016b037081dfc0dd609af00b1800a4005604ef02598161c0dda0311019180b640dde06d904e3802040daa007100a581b5a0103073903fa8028c13e900378558800541c1a0eed002c81b8416fa009b03b081b4c1a8e009706b981e0c006201b103bf847c404fa0279012784954208600330375809dc0c16016b038e8136412660a6505b3826bc02c6016903728009409de022d03b8814d4006e06ed05ec8161c154a0d5905a981b5c07aa007102008354a006f060b0116814d40a7e07bf03b081b2c0d8e0311019180b640dde06d904e3824a40a26050501b881ce40dc606e7047681c9c1d3a000b001b8270c013e06d503fa827d200b3003303758136400620ab1000a838340ec20eed0365830ac0dba06c7036881b14093200590438823840d9a06d30040806d4041a011f0135802ac013a06f5037b826040f1e022504998105408360f288112c4404156200150706806e4034e01b1026c81d8423e2054d02a2816ec0616027b019480c9c0dd9009d800a82ac41c1a0761010681b740d9606d103638016411c2026b005580274023e008100d381b8c006606eb0880806d403620871024c81364006211f10776830ac0d8a0983011283a3c0a9a054502dd81bb406160329013d409ae002a0ab1070681d840dba06cb036881b1c00b208e101068047c010201a70371800cc0dd6110100da806c40da60871024c813641dda0061004d809ac1ee2073101124083615620015070680204034e06e3001981bac220201b500d881b740d9606d103638016411c206d3043881b34093204d908f883bb424aa020d0030808940e6200e08112c1b340d960ab1061581b740d8e06d103628385c1306041903d482cdc08ae0939021781b9c160a003d08c94083601020271013981b740d9606d103638016411c206d3011f8091c23e212550558800541c1a01a70371800cc0dd6110100dc806d40362087103668126409b207610776830ac0db606cf0362808940e8607450398800841c2e0983038680004083207a9074782cdc08ae06ed021783844160a06e5058c80b8c05be02e7016d824a4041a0c2703774089623e212550558800541c1a008100d381b8c006606eb0880806e4036a06dd036381b440d960059043881b34093204d90776830ac0d8a0225037a81bdc0e320981049981e540f22078f020a8106c0dca120b037382764236204c302da814fa044b00810138809cc23e212550558800541c1a01a70371800cc0dd6110100da806c40dba06cb036881b1c00b208e10369821c40d9a0499026c81d841dda0c2b03628385c1306041903d483a3c166e0457049c810bc0dce0b05001e81b941632009d01718025c0e1e0073003d800840daa07490173833f414ea085503f1804de08e6047501d4402060dba06cb036881b1c00b208e1036981264006606eb001882ac4002a0e0d03b0847c41dda0c2b036280204026e0b7d07ad8007414da0e03037181c840e9a0ff5038c8089417420e17037781bb40e1e0311004b80e3605020276809bc1b740d9606d103638016411c206d3000a800c40102024f08f88495410e206cd024c800cc0dd604d90558838340ec20eed061581b1404fa0061008280654026e074703988351c010e0277070b8260c0c160419022b80e340dca11bb058c81b5c0e1a003d038a81b9c085a05a9037181714031203c30115814240db2053f000b83f0a071b06eb030581b3409d2038d03768306c0b0e0d5904078394a071b060b077680c44064206ef029f8327c0a0a06e3037380cf6007a0da2809bc026c00c2027d036e81b2c0da206c7002c823840da60015001880204049e11f1092a821c40d9a0499001981bac09b20ab1070681d841dda0c2b03628025c026e02770305803841c2e0d7303898358416320b530372806060b0e06ed018880c8c0dde06d900a5c0f0c160500e1877681b2c15620c2b036381b140dea06f7038c82604126604150070404de020a06dd036581b440d8e08e103698093c23e21255043881b34093204d90558800541c1a0eed061581b140ea2074d03bf81df404de0fc50376830840c020fcd03c28260c183609330070c2d9c0dc90081836982ac41c1a076108f883bb40d960c2b03628047c04f20fe300c381d1c1c2e009b07fd401660932003303758136400620ab1000a838340ec211f1077680164082a0081036980604156a027d004d83dc404d60747019a809e201030059027481054093200330375813640101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x279092a8410c006606eb013b8182c032a0105026c81c340076003d038a81b5c0dce0b530216816a40dc605c5051580f0c04560509036c814fc002e031b037681bbc031b05d505844057e0d8a06c7036582ac418560981000a838340ec20031002c81b840362077f08f883bb416fa027d013c8093c24aa104300ca800cc0dd604d9022b812540dc6) (ReplayFast.packedGroup 0 0x31f0ab1000a838340ec20031002c81b840362077f077682df404fa))))
def a12 : List (Nat × Nat) := [(27,0x3841920b4054023811208703880e0068020), (44,0x7083341920b403880e0068020), (64,0x3fc1820af0530238056027), (78,0x11107403841b00d506603101680a60470210102078038814008803401800a404e02400c8030010005), (79,0x53822c0ce04b01b80ac04f026811805e029013805c022006), (81,0x7b03841b00d706302580be056), (92,0x29c0f9070836019c0c605a01b809a03400c805c01c007), (94,0x14c06601b00a004d022007402a00c), (112,0x11107403601a00cd06482d00900340120064022005), (143,0x5642980cc06202500d806402a014009a04801a0054018004), (155,0x67832c18e0b005782a814c02e), (165,0x3a01c20d806703301880b404c025012008603c01c40dc03801a00a4040016), (175,0xe106483181880b404c025010c07101c00d0052020), (192,0x7c83d41d00e106c035416e0b404081e00e2034), (198,0x10007f83f41ec0f506f037415e07e), (199,0xf007083401920c705a02bc0e203801a008002e007), (274,0x5c02200f9074838419a0c905a02380e206e0340144068020), (414,0x111043015c09e02600c8044010007), (454,0x9483c010007103701b00a0030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65001281b4c0ec211f1077681b2c185606db036381b3c0d8a08c107878472c0dda04a1024a812640e9e077d0188838440dc606e107898095c048e023f05ef8309c12050025836c818241ec204d9079582ac4002a0e0d03b0847c40dba06cb036381b440d9e08e1049680f240ff2033503f28203c101a0a9302e282b0c1e1e039d037683444092a0499004280ecc0efa0985037181b5c12de0979001281bbc04ae0311086b80abc01e60ca48012c2ac41c1a06e1038e81b641dda06cb03638353c182e0ca10372800d41b2d00078558800541c1a076108f883bb40d960c2b036e81b1c0da206c50018800cc0dd604d9002c81b840efe01b1038e82df404fa00610060805ac04ee027903058410c24aa000707d082384008606e500c081b5c016e06ef008f80c8c064206d901e481fe416a20d4f089982f0c0b8a0cbb01b880db4160a058902d181b9c10ea0b6f002080154028a015b020f829940f0a098300b1805a416aa0025037f81dc405b206e304e3805640e720177047282c7c011606d5005f803ac01de0e9c80bbc1fa40fca0a2500afc1794081d015b836c80dc40ff203c9037781b5c0dba06cb036881b1c11c204d90226811441a4a052107758366423a2008b03d081b54017e039d03f2833b2023f06eb026c81b740da206ed05ad82afc0b0e05cd02e78167421e60b110082c1074017707cd04fb402de0dd60311018d81bb40db203c906ac4010e000e0fa108f882ac4002a0e0d03b0800c400b206e100d881dfc1dda0b7d013e809e424aa1043001981bac04ee060b0030813640d960c2b036282c64220606e708d181b140d960ab10615800541c1a0eed002c81b8416fa006103b0800c40362077f08f8809f404f21043000383e84220606e7058c81b740da206c704708495404ee016b038e800cc0dd604d904c08385c0f060363021b82c9418620029008e833cc08a20879049281bb400a606ef00e080c6c1bba09fb036c800ae103e0abc8003c47c415620015070681d84006200590370806c40efe0eed05be809f404f212550821800cc0dd6027703058041400c2071d026c81b2c185606c7036281b4c000e01810372800d413020f19001582c6417b606ef018d81b64007f037307b3400ae0dd60b53036e81b44007a003f0373816a40b8a03c3036c8005c06360ec3037681bbc161204c302c2810d414210007836982ac4002a0e0d03b0800c400b206e100d881dfc23e20eed05be809f404f21043003081c740d960c2b036381b140dae002b001a82604000e0037801d82c62006b078306b98351c1ec5000788f882ac4002a0e0d03b0800c400b206e100d881dfc1dda0b7d013e809e424aa0033037583d0c005606d7000381b4c049e1043013b8182c02d6071d026c81b2c185606c703628337c13020f19001a81b8c238202210228821e40dce0bcb01038082c0dda08f5029d836e40dde0c3b027f83ccc101203cb065f400d619be00070558800541c1a07610018801640dc201b103bf847c41dda0b7d013e809e40da6024f092a800cc0dd602770305805ac0e3a04d9024a8349405ea0fb10446400ae0dae00070558800541c1a07610018801640dc201b103bf847c41dda0b7d013e809e40da6024f092a8410c006606eb026c81b2c185606c7036281b940056003707a1800d419be041f022883494238206e2801ac00cc0dd611f1002c81b840efe00310558800541c1a076100d883bb416fa027d013b800d40dde06d3013c84954013604d906a38025c00e206d5071a8010c064606d9002ec0f2c182d00438375800d40dde060b036e81b2c0d8e06d1037683d3409d60d8f019681b62006b060b018880c6c0dda0bd9056881b62005706e5000382ac4002a0e0d03b0800c400b206e100d881dfc23e20eed05be809f404f206d3011f8091c049e12550821800cc0dd602770305805ac0136071d026c81b2c185606db036381b3c0d8a003b00208010c006a0981070b81b9c0f060b5506a3810dc126e103f03718025c14ca00bb005b826bc02c6016900158009409de022d03b88055c124a06ef018881bb416b6021502c384494053609d1025b80a64095209c8801bc1b94000e0ab1000a838340ec20031002c81b840362077f08f883bb416fa027d013c81b4c047e0247012784954208600330375809dc0c16016b004d801840e3a04d90365830ac0dba06c7036881b1400ba00550117800dc083e0a65020e81e141306016300b482d541a8e002b001281dc40dc6009700ab801e400e206d5008f80c44064602d9037781b64138e0e3501f381fd40e7203ab02b28052e160a10f2808fc1b9409de06eb036d81b3c0dda0b5b010a8161c042e09d1025b8172c03e6077700df8205c09820e1a804ec1f0c0f76053a801bc001c15620015070681d84006200590370806c40efe11f1077682df404fa027903698093c24aa1043013b8026c0e3a00330375813640d960c2b036e81b1c0da206c50228834940dc611c103c28260c1a8e0b8903d081c04013a00968003c1b4c23e20ab1000a838340ec20031002c81b840362077f077682df404fa0279092a8410c04ee0061038e800cc0dd604d90365830ac0dba06c7036881b1410e2003703c78337c1302078b03c483c64000e015f02208063c1632014b0372810cc03020d7b036b400de0dba06c7036881b2c10e20ab1000a838340ec20031002c81b840362077f08f883bb416fa027d013c81b4c048e024f092a8410c006606eb013b8182c02d60061038e81364185606c5001b8337c130206f703c581e241e32015f02208063c1632005d002a8052c0dca011f0117810bc086601f300fc806040dae0d6106bd8377c0006015b037780c4402ee06ed05ec803cc16c1015b8558800541c1a0eed037082df402d60105038e806c40efe06eb026c82f241252050b02b8823a40f7204ef024580f9c07ee016700ad84892030306eb03058060416a501f9836281b1c0d960ab10615826041c1a076107768120408fa0f3506d183a9c0a7e06ef0275807de062206ec80c7c47c4031d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa828019c1b5404b204d90558800541c1a076108f883bb40dc60cbd00198126411de0535037683f1400870311013b400ce15620e0d077681b540dc60cbd0006809640ec211f10365830ac0d8e06c503708365c0e3a0bdf06a080c4400e606ed05ec82604006a06e48018c13641e5600070558800541c1a0f61003381b640c1205c30035801a400c6) (ReplayFast.packedGroup 0 0x5984b7825e40a1e0add0377823bc09ea06ed01888384421ae))))
def a13 : List (Nat × Nat) := [(3,0x3841920b403880e0068020), (18,0xf907403841920b405482800e206002000d003c01c), (21,0x7e83e41e80e506e031418207c), (24,0x3e41d00e106482e01680b003f81c4070034), (25,0x10007c838419c0c905a02c415c0a003f81c40c005001f00d0052019), (26,0x2220b4043815409a0340148064018008), (27,0x11804c01540700370100064010007), (31,0x8003e41c20c105b82bc132040), (33,0x17007801fc0fa07103701b00a0030), (44,0x2e884001fc0f907a83841be0d806783341920b405001c40dc06001f00d003c01c), (46,0x3fc1f20c10578280132040), (78,0x4001c20dc06c027c12e060), (91,0x3a01c20d806a82d015208103f81e00e2034), (93,0x1e80ec07403941880a9), (130,0x3d01d80e807283541920a9), (165,0x7f83e41d40e807303901c20d806a8308144078), (175,0x10007f83dc1de0c105e02e0160040), (187,0x8003fc1f40f707583281820b805802a814a040), (192,0x1d00e106c035416e0b404081e00e2034), (251,0x1f80b404081fc0e2034)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5056183b44050201fb05d68415c046a06ed037182eec1f96088b03f083aea03f7003102ab81b4c156200150706847c424aa006f0776843c40b7605bd000380de401ea0ac3076880a04038206ef086181b8409b210c705fb807da01eb0007003780de423e20031092a800540aae01c103778430c0dc204990369843c40b7a05bb026c82ac41c1a0eed007a803ec208a0f1f029a8431c17ee0fc5017580b9a00df11f1001884954002a055700e081bbc218606e1024c81b4c21e205bd02db816ec0a9a04d9000382ac41c1a0761077681b2c185606dd036381b440d8a06d908718019c00de031b0454814d410be06cd047783f1409e604e9043882f340dda0eb901b483c4c1c2210bb080b81dac130207c301738164c0daa07b501728213407da0857060e801ec077501c180188155c0da610f102de816ec0a8a054d08f88495409b20f2b000382ac4002a0e0d03b083bb40d960c2b036e81b1c0da206c500e081b6421c6006f05e481b8c034e0ef50629841d40dda0f39027b83f141cd2106f036a40706006205570369843c40b7a05bb08f88495409b200070558800541c1a07610365830ac0d8e06c501bc807ec182e1245036b807040dc6049505e48142c046a0fc702a0407ee000e037900188155c0da610f102dd847c424aa04d90558800541c1a00fb082283c7c17920e768018c13641e5600070558800541c1a0f61003381b64006201fb00ffc0f0c17ad01fb8558800541c1a000707b08019c0db2060900348136400d6003105e481b8c034e00630032800940da60f2b03b083bb40d960c2b036381b140dae01c1052780f9c17ea07f5037681f641012080d075581df41152053b037081c74042601fb066f826041e6a000503738007c0b3e11c102e581324095601fd8408813f203f70ab1070681b840e3a06d3077681e0c1ae60d4700c582a34067603ad00fcc01c41e760d4280e0c2ac41c1a01a7036981d841dda06d5012e801c400ee00b500588025e012e074506a1401de15620e0d036a800340da60eed0365830ac0d8a11cd08aa81cec1e750031800382ac4002a0e0d07b08019c00d60069003180194004a06d3036c8182409b20761077681b2c0d8e06d1036781bbc006203c3036b801dc092a0add029b8217c0a1a050302878343c181a06e704b7801040556097900ab8070403e606d5012c801c415360c110554407ce0fea0a3e80e0c1bbc0dae02ab07e283bb40d9604f3027b813b409f606e1037681b9403620311086b8030405fe0783018483584155101578078821940da900c1837081b2c15620c2b036e81b1c0da206c503c28260c1a8e11708043c1bbc23e20311086b8396404ed0077800382ac4002a0e0d07b08019c0db2003101e181b5c0dde006b00348018c00ca00250369818240ec211f1077681b2c185606dd053381b6c0da206cf036281b8c034e0257003b803b401e206d5043281d3c101e0809040681bb412fe0d1103be80c4412f609850789809dc12e2096f0123808fc05d6030d04c3825e4184e02dd03d9825f412a2076f04eb401de0dde06e3012b82ac4002a0e0d00d38001c1ec20067036c800c4078606d70035801a400c60065001281b4c0c1204d9079581d8423e20eed0365830ac0db606cf0362805140daa007703fa810340e9e080f037681df406220f13013b8091c047e02eb01868309c239208b1016f80abc0dca007982c58172a00ef00150558838341dda0761000383d8400ce006b00348018c00ca0025036981b64006203c3036b81b8c034e06ef012b805140daa03cb0304813641e5611f10365830ac0d8e06d1036781b1407f603ff01f280f641a1e096f04bc805640dc2077f038e8430c01820247011f8021c00ee007906b08385c0f06018b029d8088c02ae01c101888435c1cb501c18377818240db606cf036281bb416b60b6500dfc161c224a0815041c8172c031f084f02e94055e0dde02230558838341dda06d501f280f640f06018b037081c740dba06db036881b3c1a1e096f04bc825cc12ee0917037881b2c185606c7036281b94006a0029008e845c4003e0d5f04d8833041b9e016901048080402ae017b037683a74031e04ff037380104055601bd80ea80732031f03d905bd825d41bca06f303f781f6c14de05db01d481ddc05aa0dbe80c5c1b840d960ab1061581b1c0d8a0861045a81bb40dca021308b8405660c1204d9024c8012c1a7d00c1837781b8c04ae0ab1000a83834034e000707b08019c0db2003101e1801ac00d200630032800940da60609026c81d8423e20eed0365830ac0d8e06c500608001413020e1703c18351c012e028100ac8056e0efa004280acc0c1c000e0ab1000a838341ec20067036c83bb40ec2006b00348018c00ca00250369800c4078606d700d381bbc04ae0145036a80f6407ca0609026c83cac23e206db036581b1c0d9e06c5037682e3410c206e1029d8430c1c5602230123808fc0dca058705ad8172c224a02af017c403060dba06db03688001c1562001507068018c0d9e0067036c83bb40ec206d3036b81b8c034e025700a281b5407ca0d0f04b7825e412e60977048b81bc407b200690035847c40d960c2b036381b14003e027d004d80304032a0857004b82aa4048e023f03a381cc40dce0277070b8260c0622003b0376802fc1d1e0861017880aa40a76018b027f8055602aa015706534051600e2000d00778350c013600b1008fc41c4012d00ef83a281cfc012e00af805a802ba00b300a706a0802d41ca1003183778001c15620015070683d8400ce006b00348018c00ca0025036981b640c120ac3001881fd40daa100b002c81b8c034e0032802cc001c15620015070683d8400ce06d90304801ac158606ef001881fd40daa100b012c813641e5605c502e1801a400c60065001281b4c23e206cb03638125415ba053702868140c0a1e06e70156801640dc200eb018881bb417b20861037281c9c07ae01d5074e81b5c037a0071002082794155100eb83b08317200b306d1036781364092a05370286801641a1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c080fdc3a7c0da601c1836681fe4239500f5882180934239607f90369401be0dd60ab1070681d8423e20eed0365830ac0d8a11e10192808cc046206cd082183a7c1f420bc1077a82ef41e260e730864400c6000e0ab1000a838340ec211f1077681b740da204d90018849540aae10f102a2816ec0b7a06d300e081bbc218606e1024c801bc06f2) (ReplayFast.packedGroup 1 0x7ac0054000e0031003780de40dd611f10558838341dda06cb04778203c0dc201b1007a807ec03820f1f0861803ec199e06ef056181fd417920f1d0768407061f42))))
def a14 : List (Nat × Nat) := [(24,0x3e41c20c905a01c4070034), (44,0x15c0a804801b80a003e01c00c005e029013004401c008), (55,0x4001f00e106082d012007103080e0068021), (59,0x9702d015c0a804801b80a004f01c00d0060026), (60,0x8003e41ec0e806c03540f0075), (67,0xc6e0fe05a01f40e206e03601780a003701a00c003c01c), (75,0x12808802a012005002780e006002f0148098022008), (87,0x9481b807c03001780a804c00e), (96,0x33016808403601700aa05001a00a4032008), (117,0x3f81e008003f81d80e206e02f013407c011), (119,0x2a00dc03e01c00c005e029013003801a008), (122,0x4001fa0e106c03241820b805a01c4070034), (143,0x9704a015006e01f00e006002f014809801c008), (162,0xa804801b80a004f01f00e006e03001780a4022008), (170,0x36283680e4066032013c09a04b), (171,0x10006082f01680a003f80fc06e034), (172,0x3e41c20cd064830417e0ba0500248114060), (173,0xb803c00fe07d03881b80a0030), (197,0x1c20dd06602e816809e04201b00a00340120064010005), (199,0x3f81f60f7075036817407a), (222,0x15606b01d80bc05702a8118032016), (223,0x8003f81fa0fb07c83b41d00df06c035417407f03c01980c8042011007803800a), (224,0x2000e106082f01700b405480d0042011), (249,0x2000da06082f015e0a004e0248114040), (252,0xa8048014009e03801b80c005e0290120044018008), (253,0x10006082f01700b401a00a0042011), (254,0x3f01ba0d4069833013805c), (255,0x3fc1f20e806c030416e078)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ed010480b2c23b21005073380af419a204e9020a807bc1ce606e7012ec14f40976022d825e8232204130ab1000a83834000e006f003881b3400d20379037082fdc0dda077d001881bac037603bf036b80a84062a076108f883bb40d960c2b036e81b1c0da206c5080a83de404f602b7007480b0c19be098105c1800ec206e005680ddc2ac4002a0e0d0003801bc00e206cd00328018c00d20031037580c5406f2076108f883bb40d960c2b036381b440d9e06c503698430c07a20f1f037080ef4037601a705fb81b8c0dda077d085d847740daa0add029e81fd4080e05010286827641a1e01dd014f825bc056e0979016580b1405da10d7013d8215c04c20a5704588096c07120cdf03728240410b10071801881bac062a000701bc82ac4002a0e0d03b0847c40d960c2b036381b141d3e0fa101e08430c0dae0e31014080b14200a023107bd83e5200df000701bc800c40dd60ab1000a838340ec211f1077681b2c185606dd036381b440d8a006f0308818140bfa06ed037781df40412024d0038808b40fea025d0371809ac0d9a087107d082e6c1e2610c3085d806d4037206e10138809ec04b6029907c680b1417020857013081b5c07120cdf01ab80c7c07550299824a813a414720415067f409c60d9a0fa1036582ac4185606c7036280a0405960b81013083e340dae0f91066f409ae04ba06e3011681fd400e20031037580824049a006f030281bb40efa05fd037781844000e03790558800541c1a076108f881b2c0d8e06d103678019c00d200630032823540e9e080904068344401f6098504b7825e421ae02170274813bc0dc202dd017582f3a04bb022d03fa801c4006206eb01048093400de0605037681df40bfa06ef03088001c06f20ab1000a838340ec211f1077681b2c185606c7036881b3c0d8a01a7012b83dd41e26027d016580bac061a0fa103668019c00d2006300328476411aa074f03ec82024101a0d1104c2825bc12f210d7016e8081c09de053d024c81b840e3a0cc5000f80014001e09810119c0dfc0759022d8038800c40dd602090126801bc0c0a06ed03be817f40dde0611000380de415620015070681d8423e20eed0365830ac0d8e06d1036781b140daa0cdd012c842ec04fa0283016580bac1f4207f903668019c00d2006300328476411aa074f0404820341a22098504b7825e421ae02dd0277803ec0dc601a70106c003422a90071801881bac0412024d0037818140dda077d02fe81bbc000e0ab1000a838340ec211f1077681b2c185606c70362808bc041a06d5066e8096421760f7f011a83e8400e206e3036681b5c092a006901ef808b2041b006f02fe81bbc045e0031037580824049a0605037681844000e03790558800541c1a076108f881b2c185606c7036280f7407ca03d9036b80a84041a06e3024a808cc036201b9011681b341c620281016283de42009022d8371818140dda077d02fe81bbc0c22037903b081b440d9e006300328343c0452096f029e825e40a1e09d9086b808b2046706eb012681df415620e0d03b0847c41dda06cb061581b1c0d8a0f13056d8230c1f420231069881b34116a01dd04ec814f2041b077d037782ac41c1a076108f883bb40d960c2b03628069c15b20257080a83c4c194a030d07d080b3c05a20d190366801941d3902098037818140dda077d02fe81bbc0c22000701bc800c40dd60ab1000a838340ec211f1036e81b2c0d8e06d1036783a7c0da606cd047081fe400ce00630032808240822020d03718069c04ae02770117808d422ce03e501198343c0542096f086d83292046b0ab107068069c1dda0f7c8119c2ac41c1a01a7077681b5c129603dd069b408be07d203e3067840836000e0379036981fe415620015070683a7c0d9a006701048104400ca00630034801bc0c0a06ed03be817f40dde0611001881bac0ec206d1036781254041a0229029e814340a06050f0687825bc12f210d70373808b60dde06eb08f880774053e02b7016580c3c17a206d501f480bfa04530605037681bac0ec211f10114813cc09da06e10372806c4045701e906e3408a60c0a06ed03be817f40dde06110375847c40d9606c7036881b3c1a22098504b7825e421ae02170274813bc09c606e1078a806c40e3a0289017580c3402ce02dd0114828f40ece08b5036a83a7407b6025903b980bf2045306ef01f580f7c07ca06d7036a8089e05420d2c810bc1bb40dd606e5069884764041e02158176822ca041b0495036e81b2c0da206c703698238423e212550125823f422ce0fd9022782d54105e0a9e8104c2ac4002a0e0d000383a7c0d9a0069036981fe40dba06cb036881b1c11c2006f030281bb40efa05fd030880de4006211f103a781f941012080d01ca84954041201b100d381b840dc600fb027480b9c05da11d88104c001c15620015070683a7c0d9a0063037681bbc00ca06cf036883444130a096f04bc8435c00d206dd036581b1c0da608e103be800c40dd6076108f883bb418a2027d016580bac061a11d9016e813bc01f606e3012b8081c0a7a0499037081c7401ea001e8103c1bbc0d9606c7061d8088c10de06e6807dc1254191100f58369847c415620e0d077681b2c185606c703628081a00df000701bc800c40dd60ab1000a838340ec211f1077681b2c185606dd036381b440d8a006f007a81bb40efa031d007d83a7c0da601fb0366823840ff207e5003380e541e1e125502508125409320c51037181b8404fa071d000f8081e198a0005036a82c54130100fb801881bac01ea06ed018e81df4002a0007003780de415620e0d03b0847c41dda06cb061581b1c0da206cf03628093401f60f13062883e840ff201c1013e80b2c0d9a080904068019c00c6006508ec82b0c1e1e0d1106a78125409320985037781b8c1b2e096f012b80f7407ca0979036b822d4010e02018111814ea01f706eb018e82ac4002a0e0d03b0847c40d9606c700dd806c4034e0535029b8217c0dc206e30279813a413b2050d060682f24197e06e5037782fcc0da9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9790135814ec0bfa0605037682aac21ae0e9d0138c03b40601026b827f8147c24a1017f837380a240efe06cf03688493c17f60913029e8059c0dda050704ec814241a1e017f00438449a04bb06750707819ca0413049902748105404b90071801881bac00de01bb01df81b5c05420ab1000a83834000e00710366801a4062a037903708126417ee) (ReplayFast.packedGroup 1 0xbfc238400ca00630558830ac0d9e06c500bf812540dc6000d00028003c04ae06d504c0810dc06fe08c501b08343c12de))))
def a15 : List (Nat × Nat) := [(55,0xe106c03241820b805a01c4070034), (56,0x3841b00c906082d00fe0710340130070034), (122,0x1700b4052024011008003881b00a004f01a00a001e00c), (125,0x3841b80d806783241740a004e0248114060), (191,0x5f82e214c07c03841b80d806b83541980c906103041680a9051028012408a04001fc0f207603881b00d006002b014009a03801b80d006002100c804401e00c), (221,0x3841b00c906082d015007f03881a0070034), (256,0x10007083701b00a003f81800be04f), (259,0x17e07f03841be0ba05a027010007a03c81b809e034), (260,0x7a03841b00d706a83341920a905001800a8048), (262,0xaa812e08802b812006e028013c06002f0148044014008), (266,0x5e41f808003e81e80e805c), (267,0x3f01f00dd06a02d010007a03400e0068019), (275,0x2fc0fe04001fc0f407903880f806e02f), (276,0x4041f00e106e830417e0b403881a007003400f0070032011), (277,0x3e01e007d03c81c40d005502800e0060019), (278,0xdf06c035c1a60d00648310152048), (279,0x6082fc0fe03f), (281,0x5f02c015e0aa054823810e02e), (282,0xb882d015c090038813c07c034), (302,0x3de0f1), (312,0x17e07f02000fe07a03b01b8076037), (332,0x7083601aa0cf06683241400990440180098048)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf610868816dc0dba06c7036881b2c10e2036701b4800540d9207610776847c415620c2b036282804156e035f01da83d9c0dce078504c08252c0f1a02590001801cc014e00b504db802541cd60133009a81d1c0dc60455024b8397200430009036680dcc0dba06c7036881b2c10e20e9f070e806ec079a036701b4800540d920eed08f8803dc01a60d57007c81bac201a0ab701af80d5c187a060907b081b940f0a06e10868815341d1e035103768437c052e01a700dc8164c0dc608a90424821341e460b4306dd821ac0faa04128004c1b440d9606c7036e801bc00120021006a8031c01a20409037581b5c0da608e102ab8395a0043006f00048033c06f6036d01b8800540d92006b03b083bb423e20021018a80c4404c600a50370806c40efe087305be402960dda080f037580f3c0da206cb036381b74093208dd0278821140a7e0ce9040a815140f6a05c504028169411aa06d703fc803240da50021803780024019e037b01b680dc4002a06c9003583bb423e206cb0558830ac0d8a06d1036381b74187a06e1014e80134034e01b50371800840dae00c9006681b4c0dd608e102ab8406a0043000901b881b2c0d8e036d08f8800540d920eed0035830f40dc2037b024c801bc019e06c50558830ac053a004d00d381b8c1e4a07b50393809640ec203c5081a82d1c0ff206e50369803640dd610f70010813c409ea0fc50376809ec052e027d01758253405b6074903b683c6a00430015036481b1c0d8a06cb0558830ac23e20eed002681bac21ee06d3061e81b84168e06e503f081f8c034e06e3012c812640ec206d1036e814fc193e08bd06278143c1fea041b020b810641c96078504c18351c1be6002905b3833dc13560021013d80894014a030b02e28169c05f5005f83fa8017c081e03c5036b40a760dc20499036581b1c0daa07f5002f81b5c129603c5014dc40d411aa07b503f681fac09ca028d82358204c0a7d005f80648033400be06ea8067c00540d92006b0776847c40d960ab1061581b140d8e01b908f080c640dd6004d061e80f3c0daa07f5002f8032401a200cf0135c252c11a900cf8370806e406da037103b0847c40d9606c7040783c8c0dda06e305d6809f421cd005f836881b2c0d8e06dd0369823841dbd00098037800540d920eed08f881b2c15620c2b036281b440d8e06dd001281b5c078a000900dc801a423c20319037581824009a06d504a581fd41ece0413006882a4c0da5004d812c8456a004b06d1036581b1c0dba00c9006780334018e06d3037582a4c12590009803781b440d9606c7036e8002401aa00d1037581b4c11c2055707ff4002600de03c500128017c17ee06ed018881df4002a06c903b083bb423e206cb0558830ac0d8a06d1036381b74248a011b03758033401b206d3047081fe400a2027d0175805fc0012004d039181db400ca071b07ee82d3405ce06e3007d8202407ae04108004c1bb40efa0499000a81b240ec20eed08f88018c00120fdd00108069c036a074907fa81b8c05ce021b867f8232202ff06d303fc81b541296037d05ac8104200a306d303fc81b740d9606d10363823840622077d000a81b240ec211f1013d82f4401d206d503c280df4142d004d85fb81bb4023a06eb018881df4093206cb036380b2c05d6030d0026814f400a20415042a8204c02fe0c0d0208808bc1296026b012c8071e043602fc80bfc1ec40f5a050d03718095c040d011d836781b4421ae02d10167825e41d3a096f03d6803d6130a0d108028c1bac0dda06e5069882bdc129a06e7028383a7405a211ee8026c0c3405d606ed03be81b3c0da204f3027a8344402fe10dd04c24009600be0bf7037680c4400de0015036481d841dda11f1036582ac4185606d1036381b740e3a01b1061e82f3c00ce0063003280144009a004f013e80a34061a001f001281b5c078a011b0375803640da600f50274813cc09ea06e506988071c1ba2011d00b3c2e0c02b30d7306314046e0c120ac301eb80562004b001503648019400c600670064803340da606eb02ab8009200bf006f000a81b240ec211f10370806c40efe005f037581824079e016701888098c063606ed013c82b0c1182022f03fc8046c211e06d280b3c01bc00be06eb01e7818240dc20015036481d841dda11f1036881b2c0d8e06dd061e82f3c00ce0ac301178046c0dae00c9036982a4c03f5011b836481b840362071d077681d8404fa001f0144818240efe06cb0558830ac0d8a06c707b380f5c07be06d5065e8000c0dc60e17056e833cc116a06e4802fc1b840efe00150364806c40e3a006f03b083bb423e206cf036281b6c00be0ee3006a8037c019a00d9018a81b5c0da60c3d05e7849140ff200630032809f4051202eb018682eec003e06ed007a8084c02fa016300b3805fc0dca077b03ba80b44059a011b0626809d6053a0c28807ac1b4c0ff20bbb037681b5c248a0015036481b3c0da200f5020880f7c1296022f06878003404b2096f0371825e4092a10d70431814f201eb06dd036581b440d8e06d3047081dfc002a06c900d881c740fca08090406803d401f606e28135c1bb40dae031501ef8252c045e0e9d012c81d9c06020209815980b7a02ff06ed018a822cc05ba02b303a7810441296022f0696405f6177606ed036781b440d9606c70276813bc1a22098504b7825e421ae02dd03a78104407ae007181ef822d200df0015036481d841dda11f1036781b440d9606c70003800c400de007100dd801a400ce0063003280de40dd603bf038e806c40efe0315036b809d40542027d014480b2c05d608c3056d8007c19a20e670739807bc0dce06e50104805fc09c604ed0275813bc1a2206ed00b18059c130a0a6504b78390412f206e3086b8003404ae017d016e81b54010e074f02fe807ca02ff000701bc800540d92006900dd800c400de03bf036b81bac23e2007100d881d84062a077f013a80b2c1cce02a1056d807bc11860e73066881b9c0dca0209038e83bb404fa001f018680a240dba06cb036881b1c02fd) (ReplayFast.packedGroup 2 0x1cd03708143c11510049824a81b5c0f820373036e81b1c0da206cb043882ac4185606c503c2826040f1a03510024836ec1bae053708a98278a016b06d7030480dcc0dba06c7036881b2c10e2001503648069c036201b500dc812840dc606e104548012c0a06029904ec83ae41e5d006f8010800240d9a0e9f070e806ec079a0373030482b0c045e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15036481d841dda0495002481e0c21aa035901ad83cc41ae60d4703cb81e7c03a206e7038c80aac135200cf022a803e614ca041b03704033e0dce0139009f80444229e) (ReplayFast.packedGroup 0 0x1260da206cb043880d9c06d2))))
def a16 : List (Nat × Nat) := [(4,0x1c20d8064830416807f03881a0068019), (16,0x1c20d8064830416807f03881a0082034), (18,0xe106483041680a001c80dc068019), (36,0x4001f20e106c033c1920c206082fc1700b605a02a014009904501fc0e206801b80d0052018), (38,0xaa80f0048022810007f03881a00a002f0100044014008), (40,0x2e00e106483041700b705a01fc0fa07903881a0068028), (47,0x4001920c105f02f01680af02000e4068019), (55,0x3e41c20d8064830416e0b403f81c40d0034), (56,0xe106e83541820bf05d02dc12408a), (82,0x8003841b00cd064830416809e04e01f00f006002000e4068019), (90,0x1f20e106c03241820b605a027813209704a81c40a2034), (122,0x5d0051027004401c), (124,0xc906282d008a034), (141,0x7c838419a0c906082e016e0a004902280c0040), (142,0x2d00fe07d03d80d003c01c), (172,0xaa80b40450210068004), (179,0x2aa03341920c205a02a41440940490228068004), (190,0x17c07083741aa0c105c02dc1680b005002000fe06c02000d003c01c), (191,0x3041700b705a028011004001b00d005c028), (227,0x17e07f037c10007f03d01b80b603e), (260,0x2f80fc04001f40f407903b81b0078039), (269,0xe106e03601a00cf06683241880a90500180098048), (309,0x1c20c105e02e01680b002000d806802e), (314,0x7f03c81dc0e406a032016808403a011007803800a), (326,0x4001d80e106e036c1b00d006682300c004c), (333,0x10007083601a00cd06082f81700b705802781380920450180098040), (334,0x4001c20d8064830416809e04e018009804001c80d005c019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3301b880db40a5e0ce88019c0024208611f1092a8093c049a06eb030481364006203cf02e2803240dae05a902d2816ac009e03190188809cc030206e5036e81b440b860847037682c4401a2005f002d812541ece0ac30460808bc0065005b8376800c4019206d7006880f3c0c1206cb03638016c1586092f0044c0f5c07be0860802dc00540d9206e1038e81b9c03aa06ed026c83bb40d960ab1061581b140da206c7036e80dcc00d6037101b682df419d2006100b58073c006a04f903c2826041fee0c59001e8115c00b60d9902198370200bf06eb01e78182409b206cb0363812640236004b01b680292009f0009012681bac0c1204d908f884954006203cf02e28410c019206d702d5819ec0b5206e70332807fc0d0a05a50068819140c7200890315802440c5e05c30423818fc0d0e008d033e8093c002a06c903b083bb40cee089f036582ac4185606c5036881b1c0dba004f03708126402720259002f818cc016a01a700dc841a40caa06e3033783c940236004b0438801ac06da07b5005280f5c206a0c4507088190c0fc607e105a3819e40cc206e504fc83bdc112a0621007082bd40c36011103c2824cc0f2a0417061a820740a2e0eba8088c00540d92006b031481b740d8e06d10365821c40c4e06e1024c8196c0ca206670326819c41dda0619030e82ac4185606c5031b81bdc14be0e8f020c837dc18420e1703418115c08c20517001e810cc0c9e066d0311819240c2900e1877681b2c15620c2b036281b1c01c20d73070b8318c007a0003020c826ec026a0456805ac0024208611f1092a809340dd600310068803240dae004f002f804e404b206e1024c80234011204d90127800540d920761077681b2c15620c2b036281b1c016a0d350634809f401c206e3013b835cc18c6101b03a883f141841005f837081264006203cf030481364002a06c903b083bb40d9606c703fa83d9c07ba1035003580dc406da005f03da80a6c0fda07eb0088404e60dc20499036b8182409b20031000a81b240ec20eed036581b1c0daa094b03fa83d9c00be006b01b880db40fda07eb060680a740223123d00dc83fd4237e001c8027c00242086024d0375800c4019206d7006881824002a06c903b083bb423e2071d00d881dfc009e049503718095c198a0bdf036a809f421ce0f668027c1dfc002a06c900d881c7400121043012681bac006200d10046803240c120247011f81d841dda11f1036781b140db6004f0372802d416fa027d017082f7c10d20259036a8252c0fea005f076981d3c0fb206ed045883724138d00b58004809340dd60609026c847c424aa003101e781714208600c9036b816a40dce05ab00ff8034401120015036481d8406f20a6907b382b0c043e06d50117832aa009f004f00048410c049a06eb0018803240dae00d108f88495409b2060901e78170c002a06c9036581b1c16a2058b005a801a406f20a690561824bc0f9203d7045a402d60dda06c900d8818240ec20eed08f881b2c0d8e0b7d013e808dc17be1137012b809640dc60111036a4013e0012024d03758182409b211f1092a800c4079e05c50821803240dae05a903738169401a205c30127800540d920761077681b440d9606c7036e8075403ae004f037282c14016a0b7d013e82f7c04ae0259037181b54092a011183fa83d9c206a037105a18474a016b06d1036581b1c0dba06e1024c8105409d2083b0226824cc00a30c2103c24012600520d9a8004c00540d9207610776847c40d960ab1061581b140da206c7036e80024099a04d1026c8137409b606e7037281bac0d9a0315002481b5c019a1005002080b2c058602c5002b82f3c005a00290370835cc18c60b8305c081b4a00930009026c81bac062a04cd037380a7c09b606cd026e800540d9207610776847c40092005103698036401070adb05df80ada00a30009026c800540d92076103758137409a206e508f880c54099a06e7014f80124189a06ed03028203c09b606cd077681b2c15620c2b036281b1c0ff203bf00e08001c009a00d50066809aa00930009026d81b3409b206eb022d800540d9206d1036581b1c0dba01a700d881b8c0dc20049047081fe4077e0051003580dc406da037b00038036423ae0fff03da8111c1c9d0049802481b4a00a30009026d81b3409b206eb000a81b24010606d303fc80144101e060505dd807ec01aa00068028c002409b206eb018a813440dca04cd037381bb41b620bf100284020e002a06c900d381b8c001204d9037580c54099a06e7014f8136c0d9a04d10372813740ec211f1006c8001c056e006700318019405da004903fc82eec0dda0db103be82fcc023a0a95036a847bc04b603dd01be801ee0682087e8024c002409b206eb026681b9c053e0315026e8136c0d9a00d9015b80b14059600150364806c40dc201a7037181d841dda11f1036582ac4185606c5036881b1c0dba0093042b809841da20a9703a381e14130206d508ee809ec0832007b03fa8008614ea08668004c00540d92076108f881b440d9606c7036e800240d9a0871074f80dcc1c3a01bb01e680da406ce0021002481bac01960315036b8280413fa0357037381e141f22078d01a881b94010601a700d8812840dc606e1072783a3c1e4607b5037680f5c17e60f47046a4020e0d8a06c7036582ac418560009036680dcc0dba06d1043883a7c1c3a01bb002481bac019606d704fe826040f0a0315001080f34002a06c903b083bb423e2106303768181417760e8f056181fd40efe094b0037c0964000610d88024c0084001206cd01b981b740d8e06d10365821c41d3e0e1d00dd80f3406ce0369000a81b240ec20eed08f882ac4185606c5030482b0c0f82006f036b8020c016a004903718095c022209810002804cc012a074703a282f120267076101408026c18f202788088c095c0d9207610776847c4156210d506b980a0401360a73073280c440daa06ed0067c1fd411810049803781b5c00420009036683a7c1c3a01bb01e680dcc0c120ac3036e81b1c0091) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xedf05498031c004a033500e083a4411f20395036a80dc406da0d3506b9829fc070a07e903e6809f40162016b068180c640622026f005b802941d1611de8019c47c400121255082181b440d9606c7036e8093c049a06eb0018813640c1203cf02e28170c019200d1042381b5c0b5205a502d58013c063203110139806040dda06e505888017c00b6) (ReplayFast.packedGroup 0 0x12c1fe420860015036481d841dda0ab1061581b14006204d9030480f3c1e56))))
def a17 : List (Nat × Nat) := [(4,0x7083241820b403f81c40d0034), (16,0x6e033c19a0c405f02c015e0a603f81c40de04c), (18,0x7c83c01d00e106483081820b605a02a414409204502200fe07103480dc068028), (25,0x7083241820b403f81c4068029), (36,0x17906282100aa02900c8030010005), (40,0x3b01b80d00668308144092045022410c04c), (55,0x1e00ae05401fc0e206c034014006002f0148044010007), (61,0x3b819e0be057829813e02e), (65,0x1f00f005402000f207603881a00b005001c00c0052008), (68,0x7e83841ba0c105f82dc12408a), (103,0x3f41f20c105c02bc140040), (153,0x2520f004801c40dc068028004401c008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25036b80efc1f4206cd03fc80794062a024b076381b2c15620c2b036281b1c008200a705898338422560feb06b98385c18c606e3008b81c440f9607a900298124c174200330376809f405d60cd503be8007c00c6006503a480446023a08b08053c1d8423e2028706648314400ce10508029c1b7c1d8e11f1012580c540dca107703718124c0f5201b503b081b3403ca06cb0558830ac1a1a06c5036381b740db60b13059a804bc0226011705d0828141c9e06ed06d883bdc0efa091f03d781eb40e4602eb066a8348c00c611ee8020c001c0dbe002d00da81d84004a06d701df81fe403ca0315012583b1c23e206cb0558830ac0d8a06d1036381b74111e0f9d03d28126c069e0bbb084581bb4123e0d17014180a1c022a01170589844ac1c2e07170371832bc066e0e4f036a8303404b209ff0053400b60ff206d1036581b1c0dba06c90447800a606ea0a988012c3e840d9a07f9000381b7c03ca0315012583b1c0d960ab1061581b140d8e02a1006680094058602c900148015c00a6003b01bc826041c2e011507f5806d416f206c88014c001c0dbe024b018a8079405420fa1036680334004a02c9016180b2c0ff20ec708f881b2c15620c2b036281b1c005a002906b98385c18c61077001d81f2c0f5206e3058c8124c06f20033071182814036a0cac8019c1ea4049611f1019781e2c0d920ba103b0806d418a206ec8012c0adc057e029306d880a54001304f105d24001e23e206d1036581b1c0dba0015036483bb400121043092a800cc0da60e9f047083ffc0dae002503758092c04aa02a100668001c0362106903708133409a204dd037381b940082000f002b80b0c00be02bb0376803ce052a00b584078016e0c0a08ac8007c1b2c15620c2b036881b1c0dba002d00148059a000f0015036480024208611f1092a800cc0dba06cb036881b1c0da608e107ff81b5c004a06eb00668001c00ca0063012a8092c0ec2005b030281bb40efa011d0007814a40a5a044d07fa803e4016a0277014480bac01da04e9027a83c9a01db06e10074c084c02c500b5800a81b2400b6000f029680024004a06eb012581b740d9606d10363800cc0da608e108f8849540a52044d07fa8410c1ffe06d700668001c00ca0063030281bb4023a0255012b803a40dc60785080d8107c0dc206e506988082c15c60bca8007c00540d9200090821847c424aa0033036e81b2c0da206c70369823841ffe06d7001281bac019a000700328018c00b606050376804740efa05fd01bc80a8423c20255012581fe41d3e0ab1061581b14001e0257012c803a404b606e3036a81e141302116703e5800ec0806039701c0802d4099a04d1028d8017c030a06e5069880bb423de00e181a082342016b06e3024a81df40dae00cd01508005423c206c903b0847c420360d25029e8113c0dc20ff5020f8140c13b204330372807741c760bca8007c04740efa06eb0150800540d9207610776847c404ee0ca5013e80a240596030d0076803cc0606005f005a81b840e3a001f000781b8c092a00c38287814f2001f06e1038e81b2c15620c2b036281b1c043a0223055580014001e06e7074e82604017f03610468402d60932101b029e8088c0dc5005f8268813741a6202ba802dc0024208611f1092a800cc0dba06cb036881b1c0da608e107ff81b5c004a06eb00668001c06f2001503648019400c6006701508478404aa0243011d81fe40d9e06c5036d8016c02ae040d002f81d440efa077f07e2809940dda06e102ec8176c17ee0e7302f18449409ba11ec8048c0c3c0601005f801981b4c0ff200090821800540d9211f1092a81b740d9606d10363823841ffe06d7001281bac019a0007003380de400b6040d00ab80a8423c20255002f8024409a20535056e814ec093206e302f48088c0dc2025700754024600be00090821847c424aa0033036e81b2c0da206c70369823841ffe06d7001281bac019a000701bc8016c02ae001503648019400c6006701508478404aa07610372807a40122011d069880aec0596030f013b8095c04b206e3036a81254126205390052c143c05fd009180048410c004a06eb0372807a400be0033036981fe4002a06c908f8849540dba06cb036881b1c11c20fff036b80334000e006701bc8016c081a015700328018c054211e1012a8090c04760e9f03b083bb415620c2b036781b140db606ed067d80e5c01220257012c803a40dc606d503c282604092a038101ec800ec0a7200bf04ec82d0c01860b9d03d380d541bd10091813b80b2c0576029504698178c224a0ca4802fc0024208611f1092a800cc0dba06cb036881b1c0da608e107ff81b5c004a06eb00668001c06f2005b00ab800540d92006703b083bb415620c2b03628017c0dca00910376813c409ce04f70370807cc0daa0259078680a24219a0bd28048c00242086002503758017c0dca01e9002d847c424aa0033036e81b2c0da206c70369823841ffe06d700668001c06f2001503648019400c600670150809540ec2011d06988083c057602cb0176809dc116602590273813dc011b01f3036a4017e006606d303fc80024208600150364847c424aa06dd036581b440d8e08e107ff81b5c004a06eb00668001c00ce0379002d8103402ae0065003180a8404aa076102758138c09da06ed0520807cc023a0f7306524016e002a06c900048410c23e21255001981b740d9606d1036381b4c11c20fff036b800940dd600cd00038019400c602a1012a8092c0e9e080f037681df4023a004f03728134400b604e9037681df423e206e1038e8084c05ba02eb017483c3402c60257007c834940dc5005b80048410c004a06eb012a847c424aa0033036e81b2c0da206c70369823841ffe06d70150803340e9e080f037681df4002a06c900038019400c6011d002781b9409a206cf040683444130a096f04bc80de400ce11e103fc81d8415ba053b0371847ac0446025700434013e03d20db105704009623e20009092a800cc0dba06cb036881b1c0da608e107ff800940dad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x91b076e829cc101e06050278821140daa019302ec81fd41ce611cb02e082f02006706d301b98433c06ea06cd006c80a42004b0007036f81b9403ca0315012583b1c23e206cb0558830ac0d8a06c707d081fe40d9a0025036b80efc005a076100da800cc00d6037501bd83f5c19aa004d006a829cc04b60fee8019c001c0dbe002d00da81d840dca) (ReplayFast.packedGroup 1 0x14e1782104d088a82cf2008306d303ad80c54000e06df012583b1c23e206cb0558830ac0d8a00d9078983bd40dda))))
def a18 : List (Nat × Nat) := [(3,0x3841920c105a01fc0e2034), (4,0x3f41f20f4070833418207c), (7,0x6683241680a902a80d0032015), (18,0x3841a80cd06082d015207f03c81c4098034), (20,0x38419a0c10580244110010), (22,0x38419a0c105a02a4068010), (25,0x7083041680a805081e40d005802800d0060011), (32,0x1c20cd06082d015009003f81e40e205802800d0032011), (39,0xfc07c02d010007d03d01e40ec06c02a80f0070019), (41,0x5201fa0f0070833c19a0c805a02a014009904001e40e807103401600a003801a00c0052008), (45,0x3f41e80e1066830417807c), (47,0x5e01f00e106c832416808003e81e40ec038), (70,0x8003681820bc05a0280138092045010006802e), (72,0xbc83f810007f03d01d80dc03e), (82,0x2fc0fe070837c19e08003f81e80ec03e), (90,0x1fa0f4070833418207c), (95,0x3781ae0be050027c11c087), (97,0x7083701b00d006782800c005f), (112,0x37819e0be057828013e096), (116,0x14c06e83300fa06c028013408800c), (118,0x2980dd06602d00fa06c028011006800c), (121,0x7e838419a0c103e01e40ea055), (136,0xbe03f016808003f81f40d805501e00d003c01c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e300da81d841f4206cd027483b1c0d960ab1061581b140da206c7036e81b5422be00d300068223c0f4a049b05ca8455c069e0855029e81d44107600630032813fc2152015d06f34015e0706037f01c3839ec0dad005380298001c0dbe004107d081b3403de002d00da81d84004a04e9012583b1c0d960ab1061581b140d8e0493002b8035401be00cd036b801a404fa028707f58051c085200d9004c80e0c1302012b038881b9c1666115d06ff40266000e06df01258009409d20041001681d84036a0fa10366807bc00a60493002b8035401be00cd036b801a404fa0287076383fac085200d9004c8051c0ff2031508f881b2c15620c2b036281b440d8e06dd006582354045e03df01f0804d41a2a0a75072780e6c023607ab05d081fc4111e072301b881bb40ea211e10666837fc00c606e7008e80a7c19490135836f83b1c036a024b07d081b3403de014707f581d840d960ab1061581b140da206c7036e8444c1f6a088f01ba8490a019706df076381b2c15620c2b036281b440d8e06dd0065403660ff206df076381b2c15620c2b036281b440d8e06dd01ee80df411aa00cb83f681f940fd6039b067e8223c22250099836b81fe404b206d504a580df411aa009383ec8219a00d30fa10366803340dae00df006a81fe4062a0007036f8092c23e20edd05398024c0daa094b012d80dec1fd90057800381b7c00820fa10366807bc005a01b503b081fe4004a04e9018a8092c1d8e11f1004c81e0c1ae60cc7002b8246c1dba0c51053983ad40ea206d5037682d9404b606e7019f80dfc04d21093036b829d408520e7c802bc1b7c0d9a01ef027483b1c04fe028701658443c1fd6014701bc801a40e020dff006e83ee400ad0099824981b7c036a06cd027483b1c0d960ab1061581b140da206c7036e81e14130207a9021380264050e110f00a380de400d2012b06ff81b9a0133076108f882f3c12360751067e4014e000e06df002083e840d9a01ef0016806d40ec207f90012813a4062a024b0763847c40d9600d90029847841fae037900338032c0dc60dff037380a7c01ba02b7056d80b2c058a02c1016481df41dba0a7307f581bb40daa0429092b802640e8e0ff0804cc1b7c036a07610763847c415620d7306a381c64198e0099075f80216010a0129853a834a201bb0609026982b7201970041001683e840d9a0315000381b7c036a01ef08f88036400a60fd700328018c00ce037908f081d840ff20025012583b1c0d960ab1061581b140d8e02570539809f404fe0287018683fac028e0d390479804a401a60981070b81b9c0daa078301bf81c640e0204cb074c8007c00ae0dbd00c180d8c118a039305dd81bb4023a030304a880a8c00e706d704a580eda00a7004107d081b3401b20007036f807bc005a01b50012813a4062a024b0763847c40d960ab1061581b140da206c7036e8223c06ea0c81034a81a640d26005303718095c191a0a73036b80a1c059603bf07f5834e411e602b5015b810a4130206e7034b80a8c070607970265812ec077203b70253820040d160e188029c1b2c0da206dd03638223c1902108b07d081b340dbe0ec70558830ac0d8a0dff05728364c0dce0981036a804ac007a0073063940106004a0007036f8092c1d8e06cb0558830ac0d8a06c7036980104036a01b700d0806cc0d9210a5037180dd40ffa07a505bc80d2c12a606cd06ff82604211606d5006c81b9c00e60fa5054b401060da6075b0012813a4062a0007036f8092c1d8e06cb0558830ac0d8a0041006e8014c0196027d014383ea4222600d9085681b3201bb0007018a80094008206d303ad813a40dbe024b076381b2c15620c2b036281b440d8e06dd00ec807bc03d604d7037381b3420f203730683825640dc61015013e80a041dea101307ef8419401ba06d7070582b5406ba0789054581e141306079503c783a5c1d6606d5053c804be0fea03ac8065c001c062a0025002081b4c0eb604e9036f8092c1d8e06cb0558830ac0d8a00330029809f40502028707d48404c1fd60147006e80364085206cd083383f7c019607e303f081fd4114206d5006981b8a019706cd0683813540d8a06c7036582ac4185606df076381b4c20ca06d7027481b440dba00cb006981b8c09260e4f008d80d5c1662111103c24046e1e4607b50089c0f5c11a900d38732844a2019706cd036281b1c0d960ab1061581b7c1d8e06d3083281b5c0da206dd036a8252c15a60a7903f681fac114206e3042e8049c0dce098107058351c210a00a783c780eb200a70007036f8092c0da6075b001980c541d8e11f1048d83b7418a20751036a81bb416ca07f50407818140bb20e7305e08037401a60bba8020c1b4c0eb606df0125847c40da206cb036381b740d9210ad01ba81ff40f4a049b054c82de40d9a078500f7803640f160fa306a5831441c7a06ec8012c0c54000e06df012583b1c23e206e500f280094021e01a9064a83fac005a0287036981d6c1a95002583728001c0dbe024b0763847c40d960ab1061581b140da206c7036e800940da6004100da806dc034206c9085281b8c06ea07fd03d282a6416f206cd056081e1401b206d503c5842ec247d0041836981d6c000e06df00f280c54049611f1036582ac4185606c5036881b1c0dba00410364842b406ea07fd024d82a6416f206cd03c2803641c3e078b07d181b8c1c9e0fa70539401060da6075b000381b7c03ca0315012583b1c23e206cb0558830ac0d8a00330020842b41f3a07fd0366803641f52091b062881d441f8a06ed040781814177605d902e08274a00830007036f8092c03ca06d303ad800cc1d8e06cb0558830ac0d8a06c7002081b3400a603cd006581b5c01260287058983384209a0d73070b8318c02560cf908884024e000e06df0125847c41dba0c51036a8252c0dda006b83fa83e3a00a7004103668001c0dbe024b036981d6c006603150763847c40d960ab1061581b141e260ef503768246c14e6080f0302813c4108a0747012b81764012606e307398053c00a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5303718095c14e6027d014180a1c061a10e707f58051c1542112b069c823cc08520981070b81b9c0f06071903818132c00ae006306af8026423c200d3000f836f40306017b006681f740fb607d3047f83814094a1107025c40336062a03ad01178487a01970de703e9820cc075100998447801a60f4a049b055c4018e099602870141809fc04fa) (ReplayFast.packedGroup 1 0x4182c58134c0b8d0025800381b7c1d8e11f1036582ac4185606c5036881b1c0dba024b018a8009409d2004107d081fe4005a06cd03b0806d403de))))
def a19 : List (Nat × Nat) := [(18,0x7083341820b403f81e40e2034), (32,0x8003e41ec0e106a82e00f0075), (43,0x12e05a02a414e08703f813c068011), (52,0x38419a0af0500244110087), (53,0x3f41c20c105f02e015e0a0), (57,0xf606082e01680a604b00d806802e), (66,0x1b80cf06683101600af05482380fe0710378130052027), (73,0x5f02f41600af05301fc0e206f), (76,0x38419a0c205782a41440a00490244114087), (83,0x5f02c015e0aa053022410e02e), (101,0x1b40ce06583081600af053023809402e), (105,0x15f8aa8110048014009e04902380bc014008), (110,0x7c83841b80d50678304140060), (137,0x7083041780bb05c02dc160040), (141,0x1c20da06783341820b805b82c013c09c0490228098040), (148,0x6e033c19a0c405802bc14c08e03f81c40de04c), (151,0x30417c0af055029811c02e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3d04bc80e9c0fe203ad02bb8211406fa06ed004381b5a00ab06cd00ed83b1c0d960ab1061581b140d8e104f020983edc1a0a0d0b0536826041296070d01558031c225a00548054c1b1c0d96000b028681404181a0025037580f24005a0609000381b7c015204f300298145c04b20fc88054c0184005a0025037581824079206c703658002c0a1a0501060680704000e06df07d081b34004609d900ed8124c0ff20ec70558830ac0d8a00a9012c8096c0daa00d1003f80dc416860a3d03e8823540756037f01be826040dae00d980638255a01a30fa1036680f240ff20609036582ac4185606c50269814740dca104f02098440c018e094a8054c018404fa002d001281bac0c1203c9036381b2c0016050d0280830340382002304ec8124c000e06df00da81d841f4206cd03fc83b1c23e20ab1061581b140da206dd00548134c0a3a06e508278440c06360fb700688031c14e6027705ef81b5c04a2075107ff83084225d00a9818281b1c0d96000b028681404181a002304ec8143c0a160493000381b7c005a01b503b0800940dd603c903fc8182400fe037105a1802a423861035020781b5c100a02ab017d80c4411ba06ec8054c0c1404fa06eb08f881b440d9606c7036e80c6c14e60277052c809440ea2077d036b8170c0b8a06ed02ed8169419cd007f829a8104c22a603dd08af4008e00160493000381b7c005a01b503b083e840d9a0025037580f240ff20609076381b2c0d8e0257001181b540152014d00ca8014c01be007f02868140401b20c0d01b8824b40d860534806fc124c0dbe06cb0558830ac0d8a06c702678134c0dce06e50092808741d7a0115008b8043c1c2e0855000281184032100d982808121c090a00d5866582d0a01530fa10366800b40d960ab1061581b140da206c7036e8439c015200d505438223c24b100d5824983e840d9a002d036581b1c00ce01c1056182024101a0b430600828f2015306a305444008e00160493000381b7c005a01b503b083e840d9a00250375818241d8e000d001181b9c0a0604cf0534801fc21ce0a6d0351822a200ff0257000381b7c23e2027d0029814fc227210568011c00b4001a025700058124c000e06df00da83e840d9a0ec700ed80494043a002300a6806540292019102308058400a60855008b810a40dc9005380b5809f4036a076108f883f14237201f7013b4008e005a000d00058001c0dbe01b503b0800940dd603c903fc818241d8e06cb03638439c0046069b035e81b04003e040b056181c840fda080d0195828f2004706df009283e840d9a01db00068095c036a07610763847c40d960ab1061581b1400a6002306698051c050e0c990837829cc0dae077d018d8448c0dd900538006806d40ec2024f03488051c02a211548011c00341f4206cd036582ac4185606c5036881b1c0dba00d9037a81be4007a0c6303e580e64072a0a7f0447826dc003e073f08e64002e000e06df0016806d40ec20fa10366800940dd603c903fc83b1c0d960ab1061581b140da206c7036e81b8c04ae000b036a8003400a6024f0128844e401aa0023005481b9c18da01950873803640dea06f9001e8318c137207cb003f80e6201b30c2b04c08385c227e0e65005bc223c190100a98012800b40dc6000b000381b7c00a6024f012881bac0ff203c903b0806d404ae06d50006844e401aa002307d081b340c1206cb03638133c0b8a05a9036b803c4015210e708d7822a41f6604ff076d402a60daa00f100068095c0ec20fa1036683b1c23e200b108e3832a401520719005b81cec1f9e06e48011c1b54001a0007036f806d40ec20fa1036681bac079207f9030483b1c23e206cb0558830ac0d8a06d1036381b74024e012504c08385c0dce0783047281c64099e07e500e083364208200230897802c40dca00b70654403560dc60609076381b2c15620c2b0362809f4051610e7063681b9c099e08a90111813fc0312104f07db8034a00a7002d03718002c0daa000d012b8001c0dbe01b503b083e840d9a00250375818241d8e06cb0558830ac0d8a0053013e80a1c051610e708af8018c0dca04e90269814ec0a6a0223024d8033601a601888031c079c22550053800581b540dc60257000381b7c005a01b503b083e840d9a0025037580f240ff206090763847c40d960ab1061581b1420de0a7303a881df41f8a031b037682d94101e08c1037283dbc21ce014d08954002e0dc60257000381b7c005a01b503b083e840d9a0025037580f240ff20ec708f88002c00a6078306b980dfc0e3200630539809e40622031b03a881d1c1f8a06ed05b2823040dca0fcf08734018e000e06df00da81d841f4206cd037580f240ff206090763847c4156206c5036881b2c0d8e06dd01278094411ce0399044781f940382112f0372846a409a606ed005b82d3a00a7000b03718095c000e06df0016806d40ec20fa10366800940dd603c903fc818240d960ab1061581b140da206c7036e81e14130206f703e58049c000a00530031833940312022304548439c029a008b012780944121a11c7036b4022e000e06df00da81d841d8e11f100454018e1f4206cd01e481fe4000e06df0763847c4033600630045c2c4c14e60279037280c440ea20d4503764018e0dba06c7036581b440f0a07cb036282ac41856098107638093c04a20399048680e040dae003b04dc4014e0dc606df036281b1c0d960ab1061582604024e06dd036881e140f96025707d081b341d8e04cf027081b9c043a003d00c48066c1372014701c08022c0083025101cc4002e0dc60257000381b7c005a01b503b0800940dd60609036582ac4185606c50363809f4051610e7000582604024e0005067280624043a022303738133c1151000b800381b7c005a01b503b0809f421ce02eb012b83e840d9a0025037580f240ff206090763847c40d960ab1061581b140da206c7036e835cc01320719000f82a1c1d2e000b003380194038208c105618305c0e9e06ed01178252c0efa0311008e822c4194a02df037280abc0081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f1018d80df40aee0845036b809dc0dda00c70142847da00ab002300058001c0dbe002d00da81d841f4206cd001281bac079207f9030483b1c0d960ab1061581b3c0d8a06d1036381b740a16050302868143c13b205010606807040152005501ba80dc416660d050685800741a260b4308a881e14130206d5039081d340e36096f03e881f2c0002) (ReplayFast.packedGroup 1 0x21e0e9a0721000580db406e20ae9079183e840d9a0c2b068581b5416661151001281bac079207f908f881ed4147a07d1046a80eb4074e))))
def a20 : List (Nat × Nat) := [(5,0xe106703341820b405481fc0e2034), (17,0xe106683041680a903f81c409e034), (32,0xb805802a414c0a403881a4092028), (41,0x2220e106e82d00fe0710370124068011), (42,0xe106f83341820b405481fc0e2034), (49,0x15502900c803401540a004f0248064014008), (63,0x4001c20dc06c03401820bc05c02d01600a00388124068011), (67,0x15f82200e106d03341820b4054829014209204802280fe0710280124068030010004401a008), (69,0x1700a403e41c20c105a01fc0e206e0340118068011), (91,0x1c20cd06102a41440a0049024411c08a), (102,0x15f8aa814e088033812006e02f014009e0490178038014008), (106,0xee070837c1b40cf06082c015e09c049023811402e), (108,0x11804c01600820370100064022007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3818881df4000e06df000081b4c049e075b001281bac0c1211f1036881b2c0d8e06dd000581fb40fbe07eb000181b24215a0fb3024d82a6416f2034b036681e142116078b00028352c04f60f75091e83e9c0dc50005836281b1c0d960ab10615826040da6024f03ad80a04050611c508d282b0c0192022f036b8252c07ba10a68001c002c0fbe031103be8001c0dbe000103698093c0eb600250375818241d8e11f1036582ac4185606c50363806d41236028108e28000c215a0fb3024d81b3415860ed1006481b5c07ba115f07878133c09c204d30373801140dc90003800381b7c000206d303ad800940dd6077d0127847c40622091b014084714050e027d00da8002c101a074f030483b1c0d960ab1061581b140d8e0f1307ef803dc1586000307b3828f40dae1153027282cec0192074506a381b34003e098108268001415ba06e28001c1b140d960ab1061581b4c0eb60fdf014180a0404fa06c7036a8096422aa00030009826041c2e0d470011c30641be5000b818881df4000e06df000081b4c049e075b001281bac0c120ec708f881b2c15620c2b03628002c0926049b024e81b8c0d920f13048f83b3c079e00f7020582b0c0fea022f068d81b5200170311000381b7c000206d3012781d6c004a06eb030483b1c23e206cb0558830ac0d8a0023048f80a04238a003d036483f7c00160f13007b800360fea040a8005c1b140d960ab10615800040da6075b000381b7c1d8e002503758093c23e2031100118247c050211c5001e81b241fbe030d014380a0c04fa000b0304834340d8e06dd036d81b54152e025908aa803dc0006000d00098102c15860e17037182764229a022f02f4837cc0a1e0501045b81b5c05fa0075008c80f5c1a45003d837583ecc20b10023800381b7c000206d30127800940dd60ec708f881b2c15620c2b036281b1c036a01a10364842940dc60fb303d28254c0d9a1059036a8036c2175000b818881df4000e06df000081b4c049e075b001281bac0c120ec708f881b2c15620c2b036281b1c001604e50279813a40dca002304548133c09be04e1037381b34008a01b500d081b240dc607fd03d282a6416f2034b04a983e9c1302108b036a809ec0256003d076540116049e075b048f8345c050e01150013c4064028d0023818881df40dbe06d3012781d6c1d8e11f1036582ac4185606c503638078403661153053b8345c07860287008a832fc028e0e17036a81c440e2e10d28005c1b7c1d8e11f1036582ac4185606c5029c8150403ea01b3053b8133c09a602870848400060002077d0011400060002000b024983e840d9a0025037581824000e06df002a83e0c005a01b503b080f240ff206ed0407813c4108a08c1060d807040152053907db81b94227211d48011c000400aa000b02498001c0dbe002d00da81d841f4206cd001281bac079207f90304847c40d9606c70188801fc0152011703a781f64101207250092814e423a608a9027a81b94099e06e7001182b0c1522022f01ef80f940dae06d501558096404ee0ca5008e801940e36002704de4008e0dce07b303ec81d3c000e06df00da81d841f4206cd03fc82ac400ce0fb701fe8008c068208d100228049c0dae0dd900638038c19ae0d048093c06d41d8e06cb0558830ac0d8a06c701be831bc10ce0053069a404960f6607f9030481b2c0d8e115308af83d9c06fa0341035f831ba00ff06df0016806d40ec203c903fc8182423e206cb0558830ac0d8a06c702798203400fe053900e0824b409a6113907db81b9402430cd5048f4045e0622000100058124c1f4206cd001281bac0c120007036f801541f06002d00da81d841d8e11f1036581b1c015207ed03f583c8c181a04e5022e814e408de113900908345a01530001002a8002c09260025037580f24005a07f903048001c0dbe06cb036380704125a041307db8008c197e03dd02728454c0a71002380da83b1c0d960ab1061581b140d8e06d508af809641a6a0053029c400060016049307d081b34004a06eb03048001c0dbe005507c18008c005a01b503b080f240ff20ec708f881b2c15620c2b036281b440d8e06dd086780dd406e2036d0000809f401520c0d03da8045c024a0311048f809dc049e0251012c8096c0daa08e7051e81f4410ce1011046a80e9c06fa0981036b8031c22790125800381b7c004a06eb000081b1c0d96036d00548303406e207b5008b809f406ea002d086780f240ff20609036881b740dda04f104228237419d20805007880c6c11a9011787d081b340ff20609076381b2c15620c2b036381d440e8e074d03be81bb41a8a08dd03728201c1f9e0d7306318037e0f960e268054c002c0926002503758001c0dbe06dd0272811740152075103be81dfc0dda0e4f023583514157a058503d4822ac0dc900a982728000404fa036d01b880dd4005a10cf000381b7c036a076107d081b34004a06eb01e481fe40c120ec708f882ac40d8a06d1036581b1c0dba00a9006f81bb41a8a0ce903728151c01e20263018d809e4049e112f03e5838a4073100f180da81d8423e21131048d4037e0016045d0000809f406ea002d08678015400460493000381b7c036a0761001281bac079207f90304847c40da206cb036381b740622091f013b8093c04a2113908988096404b60f25036a8122c091e04cf047381e3c0dce00d18096837820153000b022e8000404fa037500168433c00aa002302498001c0dbe01b503b0800940dd603c903fc8182423e206cb0558830ac0d8a06c703f4821140dda0311048f809dc049e0251089c844c404b608e507928123c130204cf0043c04c41bc1000181ba800b4219e000b024983e840d9a0025037581824000e06df002a83e0c036a0761076381b2c15620c2b036281b440d8e06dd059983414199a0ae9000e81e141302072103a681d240e360001004380cac1c9e084502158109c0dda0149037280c44023a0c828043c1b740d8e06cb0368800b40ec20007036f80dd4219e01b50558834140f0a07cb07638021c0039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11ac8005c001c0dbe01b50001800940dd6060903768203c183606e50278800040da6024f03ad83b1c0d960ab1061581b1405020287077a83f7c238a0379007b82b0c0816022f03fa808d422be06e3059e8124c09c209d507f54000e000e06df000081b4c049e075b0763847c40d960ab1061581b140efa0311000180dd406f206c900da83f7c1235) (ReplayFast.packedGroup 1 0xcb0055000e831f4204d005580368019c1bd606cc8009c203c0da6075b036f83b1c0816040d056883b4c205a))))
def a21 : List (Nat × Nat) := [(0,0x7083341820b405481fc0e2034), (1,0x7083341820b403f81f40e2034), (2,0x5c42000f906082d01500a004301fc0e204902000d003200e), (5,0x2e20e1066830416809003f81c4068011), (6,0x4001820bc05c02bc140040), (9,0x4001fa0f906403041680b005402800e206f02b8140080034), (17,0x2e212805401b00d003c01800bc052024008803c018005), (19,0x15502900c803401600ae0500248028010004), (30,0xe106082f01700b405002440f0034), (34,0xaa80f006402000fa07102c015c0aa05002480a4014008), (42,0x1f20e106e03401820b402080d0042011), (50,0x2aa03e41c20dc06803201820b405402400d005802a814009204101a00c00520240088030014008), (67,0x3981ac0c80638218092007), (104,0x3981ac0c806382180ae049), (111,0x3b019a0bc05802a8152085), (120,0x2e00e705c02d016009004001fc0e206c02480d0040011), (144,0x2aa03c019009004502000fa07103401540a0049018008002200a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x13012780944049606d30033c0f242351001383b0806a4179e0c3d013e80a1c06f2111301188004a00cb076100d481dfc1d8e11f10144805bc02d611c50574807ec049e10bc8001c001c0dbe00010370806a41d8e11f100018092c062a0c95088c830f40dca03790009c037409460b3e8001c1824000206e1000381b7c1d8e11f1036582ac4185606c5036881b7400260baf055e81fa410860065000181b9409a6006703698093c217e03cf08d4801b616ee05c68033c203c07920aac8032c1824000206e1038e81d84000e06df00d481dfc1d8e11f101bc80dc406da001d088b809f4013611c500788098c04f2024f012881b4c004b05c9000fc20b4073100138304800040dc2071d03b08001c0dbe01a9076382ac40d8a06d1036581b1c0dba057f02c3816140dca010f000180dcc06f2037101b681b34003a01e7004d80534181611c50127809440da607f9089781f2c072a039908d981e1c002606e705858133c1cd90013800381b7c1d8e00010370806a40e3a0761000e809f4101e077f036581b1c0bb6088108ef803c406360cf48001c1d84000e06df000081b8403520ec708f88000c06360013000f83a7c1986024f07104007e0636071d03b0806a40efe0ec708f881b2c15620c2b036281b440d8e06dd03668019c03ce0e07061e800740da60251013e8018407920f6b0897809dc0dee0259070b8036412950013837081c740dbe01a903bf847c40fea07f908af81b4c19860e070005c019c0d990003840781d84000e06df000081b840352077f0763847c40d960ab1061581b14125a06d30127842fc079e08c103fa81b5422be02590661809e40d9a027d01438079c22250001800381b7c004a06eb000181bb409e20845055e8002c000206c88005c13c4101e06eb030483ecc06ea07fd024d800f4224605bf08a9814d200030007036f806d4000600250375818240dda080f060d81b9409e20845055e81614000206d3012781d6c1d8e11f100058004c04c6031b013c81d1c0e9a077f0032801b4003e0075038881c3c2062008a803ac1b9409e206d3030481b7c1d8e06cb0558830ac0d8a06c7036e826041c2e0783008a822ac00ea0e4b04d4801fe0d9a002f8017837ea00eb01b5042281b4c049e075b07638471416760ac304608252c0fc20d4306a8401b6000e0025037581824000206d303ad81b7c049e000303768203c183606e500da8002c23e200130131809e40e9a006503a381d0406360319076381b2c15620c2b03628026c0162014d08e2802541676008b0561823040e2e022f04a581fd41c2e0abb04a281b8c09c20b3c8032c1bb4101e06df076380dcc06f206cd0547800741ede10328009c002c000e06df00da8000c004a06eb030481bb4101e0c1b03728211409e2000103698093c0eb60ec708f88246c14e6074703a68095c04b206e3036a8124c0fea001301b980de40d9a001d08da8064a002706df00da81b4c049e075b030483b1c0d960ab1061581b14159a06e700e9801940025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x58102c48171412b607f9011e8091422721043018881d840efe0ec708f881b440d9606c7036e8472c003a1131013e8018405c2081d013b8095c04b2025b037181b5401ba08e703e980dc40116078503c581e2400ea04b900ed8004c097e06e68045c1b540da6113f01bf8424a00eb06d1036e81b1c0d9606d3047381fe4239606e5074f82ac4185606c5037b81f2c0f160789070b82434097206d704ab8031c081e08bb051e812941ae10013837181bb40dc20cb3037281b3c0da206cb036381b740db6013d00ed805a40dce0465045f8390c0f0a02df03c581e240ed604b9068e8103a00070609000081b840e3a0007036f806a41d8e11f1036582ac4185606c5040780194235600030188832cc0dca) (ReplayFast.packedGroup 2 0x3b06c5036381b2c15620c2b036981fe4079207e5047282604073204d3030481b7c1d8e090d01c081b5c0076001d025181b8c0a6a0d8908734007601ba036d06068205c08c60cb68009c000c0dda0001037081c74000e06df00d4832cc0dca024b012881824049e06d301e48134c0b86))))
def a22 : List (Nat × Nat) := [(0,0x38419a0c105a01fc0e2034), (1,0x1fa0f9070830416809003f81c4068011), (5,0x16809802080d0042011), (9,0x14c07c83841b80c105e02d012007f03881a4068011), (14,0x1f20f007583a01c20dc06a834c1980c806082f41680af04801800a003401800a0032011), (15,0x7b83a01ce0b805802a4148028), (18,0x4001f20f4074039c1700b005482900f0028), (23,0xf9070830413208702a806002a005), (50,0x14d08003e41820bc05a02400fe0710268124068011), (51,0x7e83e41d00e106a8304152078), (54,0x8003e41e80f007483901b00c805c02a00f0068), (63,0x1f20e106082d010e05501a006002a005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2354 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2354 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2354 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 58, outRef (192+i.val) < 2354 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 250) : outRef (i) < 2354 ∧ newAt (outRef (i)) = (i) := by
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
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 250 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 250 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 250 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 250 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 250 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 250 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 250 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 250 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 250 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 250 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 250 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 250 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 250 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 250 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 250 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 250 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 250 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 250 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 250 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 250 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 250 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 250 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 250 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 250 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 250 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 250 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 250 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 250 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 250 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 250 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 250 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 250 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 250 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 250 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 250 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 250 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 50, newAt (2304+i.val) < 250 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2354) : newAt (i) < 250 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
    · by_cases hp27_32 : i < 2048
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
          · by_cases hp30_31 : i < 1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases hp32_34 : i < 2176
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases hp34_35 : i < 2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases hp35_36 : i < 2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8335
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8335 < 250 := by omega
    have rr := routeEq (i-8335) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8335+(i-8335) by omega]
    change Replay.Sat f (wantedMask (i-8335))
    rw [ne]
    exact good _
