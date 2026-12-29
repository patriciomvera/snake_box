import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2c74b542c5cb162d641ee2d401eb2d30b4b07a8b4a233063418cc8b918b48bb18b9c6e25f88d70c083b523448cb1ee07b50ebc7b0204c7a5206081407701db20441da1ee47b203980e41eb47ac038826609a827109fc519127c51e14701b606d41b406c83b20ec43a802a80a7066c198 else 0x7239c734258a0e283ca1b3e04fbb3df9cb83f00fb7270ccfe3ee89d62754cfc33ec9cf3b38ec82748cf43d44cf83b0c8ee23b48ea23adcae7289c721fa87eb1fc8b63207481b35f0b5f7285c8d71c475e2c307667275ca071c04d213504e714b8b5d2d69c8b71bc33d0d00b0a0d04349) else (if page < 3 then 0x4be871f4be46fc46ec7104a651ad734dc764be04fa44451137375cd27329cbf7295c754a7847e11fc4884851cd17325cbe7291c8f71d03760de037c0e3438443710d64421103082020708182054428203080910443790ce047811c04690e20464118436811604550cf7321cbd72bdca3 else (if page < 4 then 0x26dd2af4ee89b94edd2a24a854444ab13b2258c97a2588971257c97025d896125d496f7355cc2724dc7843e87fb1ff07ff20a51197351ca771dd0c01e307971e407dd43a47d31f707db43a10e71f690e61f607d14395cb94d5c7304cfc72a47286fd1c552a01c4929f46c46f446bc721 else 0x4f1152738b13c33905c7a3524d56354cd4b341531372e913b30d0c5030bcc4c3139cf973d5cef73a5ce17359cc372a1c9471e550d2a4ca952aa4a9b2a594654cdd336277930a27649db4bf9447503c9dd4c209d84c189da50412fd51153015039c9e519d45d26b52a64a8d46426ed2b2))) else (if page < 7 then (if page < 6 then 0x424d5085b75d0773fdc7d3e5cfc23f0cfc73f25cfe73b1ce47365cab71f0f783dccf6f3dc14693d28f565121cfd73edce37361caa7259c7b3c1cf163c50f0a3c44f0f50cd54d5529549553154b5521cbc39b8ee43b60ee3505ced73b854165914e2f38a93cc38b93c039293c938b4e43 else 0x2dd588061f987d69e0ab4672194565119be65099c2650d89d22289a02658995267c99e265099a2664992266099d2670993266c99766ac82c61c987161c198a608181f66105e3179c75364b85466195864618c3c362f98b7602185b421107d424550541fd08142395015431083423d503) else (if page < 8 then 0x43c983660d50f160d10f660cdb5643d58326d4db52684106242750a0428d09c6cc8fd33f45abd3f5da033f49b046801abc6c79abe6c099ce67599d2672d9d167519cc674d9cf3a7ceaf3a9cea03a959b466cdae166c8de03795adf6b71adb3320cdf3328cd33464d1831d0c7331c8b76 else (if page < 9 then 0x6d85bdf4cc13484d1934c656534b6561b874d1d34d656d34a6559b836e0934e65799576e15b846569ba66e052e34ba92e56e75b7749e92746e69b9962b11a64611185461918d46298c66e19b5748198c56d51b746dc5b506d3db4e6225b794481888621db73448d8866dc1b6f6d450f3 else 0x6b11aca6f25ac670e9ac854dd5546a555536a51b946a49b916e41a936e4db92685d4e453b54e853994966819bc47021bc06f0947567d94716eb547051d947267cdbb051d19f56fd1bac6eadc166eb942667699e0676543767759d767719df67619de676d3f54ff138e4e593924f51995)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x5dd97745dc5773713d6f46c95c1b712dc5d5b696d25b456cb5b3d6cd5b9d6ea705165459756616c25b0b7029b0d5979b086c296656c39c0d70f5c5b717d63958e164b6bd564d593daf86be9bf75931af76be5bf65949afe6fe9c356bd9afc6fe55fa57c95f4589557c6b15ac76b0dac9 else 0x240890124008ff23f88fd23f08fa23e08f723d08f123c08ec23a48e723988e523906561954654194c652194064f193464b1924648191c64418fc63c18ec639149852514917c85f397d05f4db3f6d09c285f45b406d0dc296d15c2b7151b416d11c2a6d19c2c7155b4771597b75ed9b26) else (if page < 13 then 0x113844d1848438263898c262c98a262098726189852610982260497225b496c25ac96a25a4968259c95e257095b2568959255c9562554954254c9522544950253c94e253494c252c94925209472518944250c93f24f893d24ec93a24c492f24a8929249491d245090e24349072418905 else (if page < 14 then 0x50193a04bb92896984ead2c0cdfa3378be55e5172a59d15b74fb93834bb52883a64dda3368be016ec5ba16e05b4168c5a21668599186858815e457815d856e186455c18617921129726112567311215a4111d38211152de1111263110c44f1104e9710f8dd010f4cc110f0bdf10ed903 else 0x45017ba42dd78042d96d542d560042d10b24e852ef4a450163a14e8239fce7939c4e6c39ace673ac0e5b371cdc53700dae3690da13680e003660d8d32b4cab32a8ca8327cc9e3274c9a338cc8e3230ba22e7cb9c2e64b8f2e38b8c2e2cbe82df0b795e78b095d2cb085a58b075704b06))) else (if page < 17 then (if page < 16 then 0x2c64afe275c52a14a481a20647bc5128f5a277c9bc111843a12d04a802f40ba12904a102e01f4077c1bc06e01b703c80b902a420c04a403b74a9d2974996f859b966b567559c563949c4f8d3e24f813dc4de53774dd53724dad2d94b612d64b552ce4b2924a4925247490d23548c122a else 0x61f186f618183160a981d60417e73620d8758bcd8658a92c24af92c1557d2c05560b6c2da952b5491632557521c511921f4d8121e42c50af3870f8026d4e1b3d3cd7e3d48c8135f4d5d1af468d2fc4cee558cf8935a04b33e204b02ca44ac2c9cd663564b2112b8b1f31f0b2a2c70108) else (if page < 18 then 0x6b91aaa6c7dae26555ad36551a8b6541a8a6ae19526add9276499a716489a6e6b5d9256b49a6c648daae69adaa96aa1a6d60b582c69a1a606979a5d681193364bd9fb64c19906371b2268099ef65bd96c65ad819647591b605444c620987661d186b61a5866617582e608d8185f6d885 else (if page < 19 then 0x62d166d0e0c8d95d28350230d94f6388a8f37ed8f3550d4e33e084c12f855e80d5505c4a4dae56ba1ae76fa5ae66fa1c5a7161bb470cdbb37135c32711dab07125b7f6df9c3b6a11b7d70e1c3669bdb656d8dc306945b4c70f1c396d2dba16f9dc196e81b4a6d25af267b9b276bc5aef else 0x379da4e231834442f0ddf25297752f4118f5a2d4bd671861741e54c863b0bb517a98b5453838c5e083240b744ab539c281294983e40ec5e517a435a3c3105f63c944c2ba0f6b62cd4d7534540232f803849c4a7e3728dd25824497696404b68f9a3a637c39617c4df437b58b012416a3))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x51f89e0557879e26bc02404c558254a95233d2d0ae42b17bf5e0dd28749dd257481d1e7461d177455d140e716db0b705fb58f1292642d4ce4ed0643236963f1e510be3b7c8e05588bbb5774b0d4568927175519c45853fd42cd190353894217a0ddb1904c0d7490f15539490957888bd else 0x4ac17e86958df032855c267152a85fad5a61dd0cb669317724f0453918058d46910f0537c98d6164080245e918145c8fcb3c1130716f17405db8dd1411c8db2be0af42bb046911b04bf117015105581540574153054815b014c04c0148054013c051015c050013804d01551013bb8c7b) else (if page < 23 then 0x5fdcca53570a8736aca5339e0a7b57d581b58217ec5ce8e9013dca56379918227e95f329f0a5d5ce0a705c40d5f4fa4e8844b958f5f30fbd3b313de57ad2da17858476128cbb3be09d468d92d3610cebd2d551542a08a7116d85db6991a57694858b17355b15a08d2469505ac6915a74 else (if page < 24 then 0x18e0db836f0cf03a98db245495c039306004c01153164d3ea4f6116a4590eaa29e0dcb3b5113d0d915f0576580245f115e57515fc56c077643b84833c197f8573cdfc0434fb03640dee32b84813b297dd118d8ed600168345e11561634aaa44f91742854cdd5784a8a17fceff373112d else 0x4fe560a5379824410119e38d95e440e919d63c503e269103c613575e65dc5d9170905840e4e385b6177c60f4285098516845cc0cd23897ac0b4ca7229cc6a95fe917501a831d1ca05fe36a825457615b23db43f2538422e4c443a10e8c7df5ed4e3541793285dbc2a62a658d03e18ea4))) else (if page < 27 then (if page < 26 then 0x16a4d11047d2406039687602c2d42be8b560b4829328348c24f6c75a56e13d949111874f740220e2cbdb5ffc1c5696d8a544fc3431238c4f3e0d7a328bda4b61796ae3350de23c003e20f4158d27989ef335848b2298a4b45b88c80b4108541e97fb3a493da383d7525d3582929dd19a else 0x5d688c401c55ee5805763159118b281d7601d557695e9115d5ad56b80c4553537ac20f54e0c550dbc0603ed82bb63a569b28b0e8e74b0de3533c8e145b007215a05d00d1834727b16a7493d70b591c66e55b45d341549ed5a9915f56100954ef03a02a489c0625c36e288488c0d29768) else (if page < 28 then 0x591967c1a60b58176146862816cc37dca183838e2434cc5d72fbd0510b1c62f41348e811697533d90a09310519b2810a4c3a8daf41728d3a15d4fbe29fc5fc34fcda949d426f09f02ed0e903c60cb83fa53256a8373916026f914f603425617b18d9612d6fd02456c00cfca642b85159 else (if page < 29 then 0x8408450dd2b60052df4a54cb2043cb0061498130c0d7120c8d6892a7989f5779073287d2852a8104f4db5060683583b1be98f45ccc2ce329da3715b4db6611863a0cccf1353194c35738f0141c94ea53ac2fd45ec5dd67108be5a116a219894d00d814cb58f54d33a518555b78df5 else 0x4f191dc32c12610b2d79c49ac39a5bf126215152db2b88cfa377965a480d78858d13c552b4d35424074d1c9c7311c50e7c44d4101278524b49904d846e8a0b522472f23053ff07316f94dec0300a0189e4498b261e20789460d59f5f358eb116dad156797be68bcb8765a84151050003)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x123049342ec4665d14b9810b96be0c4d1331cb113044dc68511950f060718a200d539d4e6cedd57541a70f2006645e558c0dfd0b826456fe56697a206bc17c48087e73bec7f34dc53895264a293b798a15cd14c106102134251092425c27548f99c04460dcf460068426a429039f4ddd else 0x37210232f90148171109835e91e80af459752e585155855d31cad22c5d509f3167c1c61fc092417c13954df52e066f0a3400bc9305c043e0457168f08418e35ae41123e112b10f4ccb74e152f51778563421939814009a34724d603a0059d45dc5a026b85f43ec4cf216845f915bc25e) else (if page < 33 then 0x590d463464d4971ca45b5263c8bf541124139dc76046214614cf97771bf80492378e485fc05c52bf09b018c5227612594128e80084f7d45417f459c166d7fe40b859e25148dd1fe43004ce54f7049812517bc76f67e5482683c0b0070018502f970c27f9a0c5c256ba684c5e208b03d5 else (if page < 34 then 0x57d12c05aca2b319406500c99fa1de000a3da80833270ec501752d062ad89c00cc03720ace2b0e40fb405a49eb32896075720fb325e0ecb058d67011e1aff23cc80517317dc1298b0b4b356bf4e8877b15f51422e754a85ff41652e48291169066b518938a58cc72d1a190270240fab else 0x3ab15ff3164b94001d65b553d64935bc00b560461c3b95431322d58835a4a3d17e090a125929b23d8a6853356bc56ad254035413b04d54be27a590e57f9861484190843fcb4043150c14d58d78143480a1429b3c6ced38b6098dd9169cc6a0609825063802a39553c828a92a536b15bd))) else (if page < 38 then (if page < 36 then 0x370973f5d0cd200110bca5fd82b63c08e9e193034d45b42120514a675fd43d9093010e087cdf30fb189407cd273370d58900d0afb59f536f2e350782ed03ea19194814cf058a45100700c58b90316113406a803a5b2527226896ce35e41e81ddcc6c4d4935324b1ada35b9aa45b5177f else (if page < 37 then 0xcd58cd0d394ca095c3fb2fe8a890d48ce60daca9f103c2645e9c22418443b859d86c315dd76512a8a436b3432b4954a3101bc16063443fc121157d09601620d99a1108687f7578d681561d68c17dc29e163125e089c50f0d7ca5429e8630415823d29a45cf0ff527c2de81ae367d196 else 0x97512f2a0c21d49a14c563dc0743f354a95acc2e70aa016f05cc21b297059436c5162245821c2904bdd093528100fd71900f801c5aa82632900a66231c8c956d036d2fec01916457475aad6b7380423200540165ad03b73754dd637519d55a0058e2a9cd9936683450a64b424cf5898)) else (if page < 39 then 0x7ef1fa07d91ef67d59ee37b69f677d8df2f8061fc47e65eeb7e7dee77ed5ddc7679eab75e9e777ab9d727775d8375b9d71765ddac7a49deb0628174021936c432d58507dc33b68381f65cd49bf1391a73459d19205dc17044a01c1606916604303d12e45487354537c29b8be905c43d8 else (if page < 40 then 0x7dd9f847c79f147c65f6d7e49f5c804dfba7c55f437cedf7a7c49f407d05f547e21f3e7da1f527df1f4a7d4df167bd5ef07bb9f467eba00a7b6dffe7bbe0107bc5ee27e79f487d1df907dd20007e3dee17fedfc87c4df427d5def27bd1f6b7ea1f187c71f207d45f227c8dfb17d41faf else 0x806df3a7d35efb7d7df617d320067b0df4e7bddec68055fb87f91f607bf1f4b7df5f5e7d61eed7cf1f557b49f3f7b95f83))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x3f18e2381b0f41e111b11fc0d068e09f91039c601b46718c581c52c0b5bb044312749c148b1250f43247d408b5534096883b3692a26d07374a9168bb03c0b0490935c6e24d760dd5e1f1f1c51013701f else 0xd80871dd3e1410b0a0332a8d9066d251d3d0916b12a01a3c174e49801807628ae032c9194cf34ce59febd6a09100ea7428686442f15d754c87a4e91a12023a2453222244e055680780fc3a130204c0ab) else (if page < 3 then 0x35810152e9d02941da9b060380743c85a782a0a0328c631075098f70d2c55dd8c4cd9d3e30a63e3ea79e052295d21490e48154ab5b4d0e32c691a93b04c02000040044f0d8421cc51655511bc3e01569 else (if page < 4 then 0xaad409f0b3a149e0516e30d7a054a6198ed26964d298222c794adbc5e0276ccce1c12e64084a5c0e070592e24649d4eafd983b856354b2378160202bab04e57c211d05ca40304df5423c6cae1213ccb9 else 0x2b70b126088352f42a02847911349eb50)))
  (v >>> (10*(i%64))) &&& 1023
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x22a0876b40c11132b603a2610a93c4344cc82b434530b6841a1a79742ae1a71274259842000e96adf1e0d4eab736349eaf9478344ebe07b806c650741434d1341a5028c2da39168d else 0x1bc343c0586949d8463eae558cb43c3456e5418285ec486a452458173ccc70d16c361a3086c361aca86845bc2c2ab5890bd2608d0c7b4533a1a43869be1a4f824361a3986a221b0d) else (if page < 3 then 0x86c360f0d0843580dd86c34390d7e350450d8699a1b0d201dc24b186bd21b0d86c361ab086be84a240abc61a6a86c361a2104c34b90d628f61b0d76c361a4b3f4361ae286c35310d else (if page < 4 then 0x86c361a3f86c361aa3554361a2060c361b0d86b5de50d86c361b0d18c34c10d86c361a3486b4c26018685ced0d05afdab0d30c361b0d3139a1b0d49abc3f0d86aba1aad7bc361b0d else 0x869f0e50d48144d64963c361b025294e1a4186b921a2a7585a1b0d6dc2a1b0d86c35850d86c361b0d869421b0d86c361b0d86c361a3286a521b0d3d164190d0a4361b0d86874050d))) else (if page < 7 then (if page < 6 then 0x86c361b0d86bda1ae953820a90d86c361b0d86be21b0d38435010d86c361af086c361b0d6681a1b0d86c361b0d86c361b0d86a5d090d86b68370d86c35349d39c361b0d86c361afe else 0x86c361aea144361b0d86c361b0d73c34710d86c361b0d86c361a5d86c361b0d868661a4786c35490d86c361ad886c350b0d86c34aee3508fa1aa68699e1b0d86c361b0d86bba1b0d) else (if page < 8 then 0x86c361b0d86c361b0d86c361b0d86c34090d86c361b0d86c361b0d86c361b0d86c361a9e86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 9 then 0x86a821b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361a4a86c361b0d86c361b0d86c361b0d86ace1b0d86c361b0d86c361b0d86c361b0d86c361b0d86c34dd0d else 0x2f8ce1afd86c061ab286c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86b721b0386c361b0d)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x6cc34bd0d86c361ac3864352d0d86c361b0d86c361acf7fc361b0d2d4361b0d86c361b0d86a7e1b0d5c4361b0d70c3538ba86c361ac936c361b0d86c349b0d86c35f70d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c35790d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d4a9d21b0d86c361b0d86c34c90d86c35510d86c361b0d) else (if page < 13 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361a0386c361b0d86c361b0d86a8a1b0d86c361b0d86c361b0d else (if page < 14 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361a7f86c361b0d86c361b0d86c361ac686c361b0086c361b0d86bbe1a9b86c361b0d86c361abb else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d))) else (if page < 17 then (if page < 16 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d) else (if page < 18 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 19 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d) else (if page < 23 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 24 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d))) else (if page < 27 then (if page < 26 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d) else (if page < 28 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 29 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d) else (if page < 33 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 34 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d))) else (if page < 38 then (if page < 36 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 37 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d)) else (if page < 39 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else (if page < 40 then 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d else 0x86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d86c361b0d))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1520690148096a40d2029013e9014809c04bc80a404e025a905380a404f4e029013801e9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013e1020808403384042019008c101080640230404201d00cc201d00c80460808403e0198403e019008c64223b209902c80668413202100cc600b0038010006402c0140044c81640320099902c8084033320390108066640b201900acc80e40320159900c80540133202100c80566404201900bcc806402e0159904b806402f5c06e01900bd700c805c00fb806402e007ae01f00c805fe01900b801e6412a01900ad501a806402b54032015002ea01900a8016a8074032015d403a01900af4032015002c400a0030010004401c00c004440120030010004401c00c004440120050018004401c00c004440120050018008002200c00451010804401f0804401e00da204f008803e780bc02200f8f008803c00f3c02200f003de011007801fe011007801e24052019004c9014806401348064022009a4032009002d20110048016900c802400f48044012007,0xc750c460c170be90bbc0b8d0b5e0b2f0b020ad30aa50a780a4b0a1d09ef09c1099309660938090b08f508c608970833080407d507a607770748071906ea06bb068c065d062f060105d405a6057a054b051d04ef04c204940467043b03d70373030f02ab027d0250022201f401c50197016a013e010f00e100b40087005a002d0000) else (0x282119a08446020c104081068008002080f80780380180082800c002080f80780380180082800c0040010407803801800830410204101ee0820408203fc102080fc07b3f099e082fc08203f8103f810407f3e05f01f807e03a01b00b803d7e07f01f80befc0fe04101fdf810407e01ffe04101f807efc08203f017ff02080fc05f0407e02f00fdf810407e037fe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80be080fc076037f20390148066080e4052019e406a02900cf203701480666e12f9b84a66e1119b02d807c03801b80c804c0169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee03f01b809ff01b809c02fb80cc04e017ee03f01b80cff01b80cc04f35094cd423335088cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a02400a4cc24f2f094cbc2232e05700f806002f015009801d2e05701b806002f015009801d2e05701b807c03001780a801dbc05e027007ef01f80bc04ff80bc056027948466521119401a007003001480980480089402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a4048008,0xe020dec0dd60da60d420cde0c7a0c4b0c1c0bed0bd70ba80b790b150ae60ab70a880a5a0a2b09fd09cf09a009720944091608e808ba088c085e0830080307d607c007aa0794073006cc0668063a060d05e005b20585056f0559054304df047b0417040103eb03d50371030d02a9027b024d0220020a01f40190012c00c800640000)) else (if page < 3 then (0x6881840a204fc20510278047881840a204fa204f02480470814409e049a204f02680470814409e04da204f02681269e141a784470817c0a204fa703380dc05e028013c08c00ede04f025811f7814409e047a685269a141a684de9a135a684a69a111c205d0288136980cc036014009a04a0220032980cc036017009a04a0220032980cc03601700a004d0220032d813c09a04ba4850692137a484d692129a4846692111a401a00b00500248118088008a403200b00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008c9034812408b92051024811748144092047a204f024811f1c0ae047003e3813c08e007ae04f023801f1c092047003e3815c092047ae049023801e7812408e007ae04f024811f2418a049022d1026812408b8a05502280171409a045002e5026811400b8a0550268116a813408a005c5024811400b8a0550248116a812408a0059a0490228016a8134092045a084de82135a084be82129,0xbc30b940b660b380b0a0adc0aae0a800a520a3c0a2609f80994096609380922090c08f608e008ca08b40886082207be075a072c0716070006ea06d406be06a8064405e0057c051804b404850456042803fa03cb039c036e033f031002e202b402860257022901fa01cb019d016e0140011100e200b4008600580042002c00160000) else (if page < 4 then (0x1840ba04d00efd030817409bba06102e8157081740aa01dfa06102e8157081740aa04dba05b02a8137e81840ba05bc205d02d8137081740b6055f20590248067c81840b2019c20590248067c81640aa019b20550248067081640aa019f205902b8066c815c092019c205902b8066c815c0aa019ab8506ae135ab8466ae111ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05802b814808c016ab03580ec05e02c015c08c016ee05f02b805fb817c0ae047aa8506aa129aa8446a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01700b00550220053540ea05500aea81d40aa045ea0550228057540ba05500af502e815402baa05d02a8117a81740aa045d502c815402bd40b2055022f502a814c02b540a604500af502a814c08b53099db02b81540a7a20610288047440e2061028f10308144023a2061028812708144092011d10288134023a206102881370814409a011e20610288137440a204d024d10268124023840a204d024e8814409e011,0xc7d0c4f0c210bf20bc40b960b680b3a0b0c0ade0ab00a820a540a2609f809ca099c096e0940091208e408ce08b808a2088c082807c4076006fc06ce06a0068a0674065e05fa0596053204ce049f04700442041303e503b603880359032b02fd02cf02a1028b025d022e01ff01d101a201740145011600e800ba008b005d002f0000) else (0xfa07903a8157e81e40ea065ea07302a80d7e81d40e6055f207503980d6e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103601a00a0030fe06f02780bfbc0e206f027da42676807401e00e00690330190091e40d2049014f903881a4053a40ca049014f90348194053e40d2067014d842af610aad8429f610a6d84293610a0d8426b61094d8423361088c041c2081030d8010006102f01700b00500105801c006102f01700b00500105801c008003081780b80580105801c008003081780b00500105801c008003081700b00500107082040c205d81030817c0a3840be05d028ef81fc0be01fdf03f817c09ffc0be04f00fff02f815c03ffc0be057027ef81fc0be05bfe05f02d815ff81840be01fdf030817c09f840be04f00fff030817c09f840be05700fff030817c0af840be057027ff030817c0b7840be05b027e102f816c0af5d093f083740c205d8103e81840bb5c06e01f00c005d02d0150039ba05d02a8137e81740aa04ddd03e81840bbf40c205d00eee81840ba04d,0xca80c7a0c4c0c1e0bf00bc20bac0b480ae40a800a1c09ee09bf09a90945091708e908bb088d085f08490833081d080707f107db07c507af07990783075306ef068b062705c3055f0530050104d304a404750447041903eb03bc038e03600331030302d502a70279024b021d01ef01c101ab017c014d00e900ba008c005d002f0000)))) else (if page < 7 then (if page < 6 then (0x4081fc0fa0418103f81f40c30207f03e81e6fe179bf8586fe111bf03f810007f03b01b80bc03efe06f02f80fff81dc0be03ffe07703780fff81ec0ee03fbe8586fa14dbe8526fa141be84a6fa111be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfa0750368176f40fa03f01ec0e406a02d00ebf81f40f603bfe07d03d816ef2161bc855ef2149bc8506f2129bc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a40b3f208103c81a7e40f2075034c081e40ea069f903c81dc0d30207903b81a7c81dc0ea069bb84ceec0f603f01dc0e406602b00dbdc0fe07701bff03b815c06fee07903b80dfdc0f207702bf903b815c06ffc0f207701bff03c81dc0aff20f503c81d7d40ea05501af5032815406bea07d03a8157e81d40aa035fa0750328157d40f207501afa81e40ea055f207502a80d7e81e40ea035,0xcb70c880c590c2a0c140bfe0be80b840b560b280afa0acc0ab60aa00a8a0a740a5e0a4809e40980091c08b8088a082607f807ca07b4079e07880772075c0746073006cc0668060405a0053c04d804a9047a044b041c03ed03be0390037a031602e702b9028a025b022d01ff01d101a201730145011600e800ba008b005c002e0000) else (0x5b82bc14e027b7057829c10f6e0a9053821ebc1520a7043db82bc1520a7e0060028413c09c0480083841820a104cf08284132091c10508264123820a104e82668413a099048e0828413e099a104f8264123b00b8050026412c0940446c028013209604a0220031b20b904c80676413208900cdc8264112019d90508264033720a104c80668413208900cec826412a019b904c82540333209504480668413209500cec826412e019b904c825c0333209704480668413209700ccc825c12a019d705b826412f32097043805f5c132097043db826412e0879f04c825c10faa0b504c825754132095042da826412a085b504e826412b600a004882381180880086802c01400910460220021a20a104880473c15e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043e48264112009c9054826411392099048822724132089042e482641120878082040c20418103881840830104081e40830104081e40c3020790308106040fa061020c081f40f20418103e81e40c30104081fc0c30207f0308106040fe079020c081fc0f2061,0xc870c580c290bfa0bcb0b9c0b460b170ae80ab90a8a0a5b0a2c09fd09a70951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e90493043d040e03df03b003810352032302f402c5029602670238020801d901a90179014a011b00ec00bd008d005e002f0000)) else (if page < 8 then (0x19a0c504281179419a0c5042ea833418a085c9062821408bca0c90628217541920c5022ea832418a085e506a832418b9a0c90628117341920c5042f283341920c5d5066832418b0006082f81780b80580282000c105f02f01700b00204041820a1020c041820b9020c041820bf020e082fc1420418083fc1820bfff05f82bc07f7e0b705780fffc17e0b7057ff830417e03fff06082fc13f820bf05780fffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7f905c82a4133f20c105c8267e41720b504cdc82d4152099c105c82d4133f20b905b8266e416e0a904ce082e416e099b905b82d41337c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b82fc16e097f705b82cc12fee0bf05b82cefc16e0b304bde02e016a0b20520250069e80bc05c02d414809401a7a82f416a0b3f305b82d4167760b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bafc15e08f017d882bc11e02fe905c82a4053d20b105480a7a41520a7014f382dc14e027,0xdc10d920d630d340d050cd60ca70c780c490c1a0beb0bbc0b8d0b360adf0aaf0a7f0a4f0a2009f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505bf0569051304bd04670438040903da03ab035502ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000) else (if page < 9 then (0x7a83741aa0c5db06b83541a7e00e006883381980c8028708344122051d106482440a3e20d10648147c41a20c9048f08344192051e10688324123e20e106883274419a091028f0834419a051e10688334123a20cd06481474419a0c9048f8834419a0c9e10688334193c20d10678147841a20cf048e8833c192091f1068833c193c20d106783274419e0cd048f0834419e0cdd10678334193dc0d0067832818c08e0277703781a00cf063023809ddc0de067832818c08e02777837c19e0cbef068833c18fd80dc068033419408c0267603701a00cd0620230099d60db066832fac19e0cd065f403601a00c90630310111d00d8068032418c0c40246c03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20d10648227a41b20d1064f483641920c5d10648314093a20c90628227a41a20c9062f483641920c7e9068832418fd20c90638317641920c7062e8832418e0c5d7067831c10fce0d7067831f2418e087023f3832418e087d7064831c10fce0d7064831f3c1920c7023e7832418e087e7067832418fae0cf064831f4419a0c9062ea831410a045,0xdbb0d8c0d5d0d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08a7085107fb07cc079d074706f106c20693063d05e70591053b04e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf1077833c15ffe0f107782bffc1e20ef067f883bc1ce0afff07883bc1cfe20ef07582bfe01e00e90730390150068f907483240d3f20e906482a7c41d20c9034f883a41920a9f907883a4193d20e506482a7e41d20e5064f883a41ca0c9e90738324153f20e90738327c41d20e7064c001c20de06e03601a00a0e106f03701b00d00500182000e106f03701b00a00304001c20de06c03401400608003841b80d806802800c1fe0e106f817f841be0cf04fff83841be0cfff070837c1afc20df06b833f841be0db067fe83741aa05dfd06e835413bba0d50668177f41ba0d5066f0837413a05dfd07083740bbc20dd0668177841ba0cd04efe83841ba0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cddd06d835419bfa0e106e836f841ba0db066fc03801b20d606a03200b1f20d90648267e41c20d904cf08364192099d906a82640b3f20d906a8267641aa0c904cf083641aa099f906c835c133b20d70648267841b20d704cec835c1aa099de06c035c1a40c604b015bd81bc0d806b831812c056dc06c03541a40c404a0153d01b80d806a8348128054f406e03601aa0c404a0153741aa0c502aee835418a095,0xd980d690d3a0d0b0cdc0cad0c7e0c280bf90bca0b9b0b6c0b3d0b0e0adf0ab00a810a520a2309cc0976091f08c808710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c504960467041103e203b303840355032602f702c80299026a023b020c01b60160010a00b4005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107e83d41dbfe0fb07581effc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f10107c83640f30107c83d40f30107c83d41b3fc0f807b83c81cc0d603b7b839c16e077ff07b835c0effe0f706b82dffc1ee0e705bff83dc1ce0d7ff07b83cc16ff20f705b81dfe41ee0d705bfc83dc1ce0b7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7ff07c83dc1e70107e83e41ebf80f807a83c81c80d403a7e03e01ea0f207202d00e9ea0d505a81d7d41ca0d505afe83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afe83d41ca0d5f907a82d40ebf20f506a82d7e41ea0e505afc83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5f5079835416bfa0f507982d7f41ea0f306ac001e20ee07603a0160070f107703b01d00d005801c2000f107603a01a00b00384041e20e9038ff83bc15e06fff077833c15ffe0ef07382bfbc1d60cf057ff83bc1d60af,0xe400de90d920d3c0ce50cb50c860c570c280bf90bca0b730b1c0ac50a6f0a1809c109910961093108db08ac087d084e081f07f007c1079207630734070506d606a706780649061905c3056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d024e021f01c80172011b00eb00bc008d005e002f0000) else (0xf905482640f202900cfb82a41320770148067d415209903a80a4033e20a904c81c4052019df05482640be02900ceb82a413205701480675415209902a80a4033a20a904c8144052019cd054826409a02900ce482a413204901480671415209902280a4033820a904c8104052019bf054826407e02900cdb82a41320370148066cc15209901980a4033e20a704c81c404e019c9053826409202700ce0829c1320410138066d414e09901a809c0330104c8244102019008fe826412207d00c8047e413209103c8064023e209904881c4032011ef04c82440de019008f0826412206100c80475413209102a80640239a0990488134032011c904c8244092019008e3826412204700c8047141320910228064023820990488104032011bf04c824407e019008da826412203500c8046cc13209101980640235209904880a4032011a704c824404e019008fc826411e07900c803f0413208f020806401f5209904780a403200f8083f81f80f807803801010107083041030107c83041030107c83841030107c83841830107c83c41830107c83c41c30107e83041030107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41e30007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a03b01b80bc,0x106c10230fda0f910f480eff0eb60e6d0e240ddb0d920d490d000cb70c6e0c250bdc0b930b4a0b010ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de0595054c04f504c5049504650435040503d503a503750345031502e502b502850255022501f501c5019501650135010500ae00570000)) else (if page < 13 then (0x51802e4c0172008b008480040017fa0f904c81f40f2019f907882640f207100cfb83c41320770388067d41e209903a81c4033ee0e904c81dc0d2019ff07082640fe06100cfe838413207d0308067e41c209903c8184033ee0e104c81dc0c2019f107082640e206100cf483841320690308067e41aa09903c8154033f20d104c81e40a2019e106682640c204d00cfc83241320790248067dc19209903b8124033ea0c904c81d4092019f106482640e204900cf083241320610248067341920990268124033f20c704c81e408e019e106382640c204700cfc831413207902280678418a0990308114033fa0c104c81f4082019fb06082640f604100cfc83041320790208067dc18209903b8104033ea0c104c81d4082019f106082640e204100cf7830413206f0208067a41820990348104033c20c104c8184082019df06082640be04100cee830413205d02080675c18209902b8104033aa0c104c8154082019d306082640a604100ce8830413205102080673c18209902781040339a0c104c8134082019cb060826409604100ce4830413204902080671c18209902381040338a0c104c8114082019fd05f82640fa03f00cf882fc13207101f80678417e09903080fc033c20b704c818406e019c105b826408203700cfc82d413207901a80678416a09903080d4033aa0b504c815406a019c105a826408203500cfe82cc13207d01980671c16609902380cc033820b304c8104066019f905782640f202f00ce082bc1320410178066020a904c8204052019,0x118b11761161113f111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036d032402db02920249020001b7016e012500dc0093004a0000) else (if page < 14 then (0x6b028c0ada80a302a67028c09d980a302661828ed8146036b601b008ed0146034ae05180baa0146028fe04981fbf012607cf804981e3c0126070d6049815b50126054ce049813b3012604cb604980dad0126034ae04980baa0126028fe04801f8021f809003e0043e01200780087802400e0010d60480158021a809002a00433812004e008660240098010c3048004240086010b604800d80216809001a0042b812002e008540240050010a3048004240046010930480043f811607efe03f002ff011607cfc03e002fe0116078f803c002fc0116070f0038002f50116054d402a002f3811604ece027002f3011604ccc026002f0c0170c0176c08b01b5b00d80176808b01a5a00d00175c08b0175700b80175008b0145400a00174608b,0x8e708c508a30881085f084a0828080607e407c207a0077e075c073a071806f606d406b20690066e064c062a060805d905aa057b054c051d04ee04bf0490046e044c041d03ee03bf0390036e034c032a030802e602c402a20280025e023c021a01f801d601b401920170014e01390125010300e100bf009d007b0059003700150000) else (0x3c01900700247f030c0fdfc07e021fe030c0f9f807c021fc030c0f1f0078021f8030c0e1e0070021eb0158087a80c302a67030c09d980c30267803000e0040fe05b01f806df80b603e00dbe016c07801b7802d80e0036d605b015806da80b602a00db3816c04e01b6602d8098036c305b00dad8086036fe05a01f8069f80b403e00d3e016807801a7802d00e0034d405a01500699c0b402700d33016804c01a6182d00696804301a5b02d006c034fe05701f805df80ae03e00bbe015c0780177802b80e002ed6057015805da80ae02a00bb3815c04e0176602b809802ec305700bad815c0360175a02b806802efe05401f8051f80a803e00a3e01500780147802a00e0028d60540158051a80a802a00a33815004e0146602a0098028c305400a2d81500360145702a005c028fe05181fbf80fc023fc05181f3f00f8023f805181e3e00f0023f005181c3c00e0023,0xa6e0a3f0a1d09fb09d909b7099509730951092f090d08eb08c908a708780849081a07eb07bc078d075e072f070006de06bc068d065e062f060005d105a205730551052f050004d104a204730444041503e603b7038803660337030802d902aa027b024c021d01ee01bf0190016e013f011000ee00cc00aa00880066004400220000)))) else (if page < 17 then (if page < 16 then (0x6a029012ce023be03f00fdf00f803ff00f803ef807c02ff807c02f7403a015db02ddd80ee7c03f3a01db600bf802e3401b3403a00d9a00d002f401a0059a011006f402200d8803400b1c04e0079c02e0078e00f003ce00f003dc01e0078a015002d401a005a802400b0e00785002f002f02377eee36dec4358ff03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1e00e00380183f81ac07e02b7e03580f8056f806b01e00ade00d6038015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153581a805602a7f03380fc04efc06701f009df00ce03c013bc019c0700276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099ac0cc02b01335019805402667033009c04c,0x91b08fb08e808c708a60886086508450824080f07fa07e507d007bc07aa0795077407530734071306f406d506b40694067306530634061305f405d505c005ab059b0583056b0553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x51821e4c10f16087c3042d182164c10b1608587042fb03980cfb81cc067ec0ee073ea073019f703a81cfe81b409bb40ca04de206d026fd03881b7681ac09bf40da06bee067013e9033809fb81a40cfd40d2065f3039f581aed814c097ec0be05bbe05b025df02d814ee816c0974c0871c087f407a035fa04101ec101e8076080f406b0407a03bf603b019fb01f80eff01d80aff01d80cf8810406304062011c405201182031014c101880bfb40db7a03db1018ed006ed01efa00dda0259401be8097680c7d018e2025ac01b58097b01780ae9404b94052025a404a005,0x6e306ce06b906a4068f067a06650650063b061a05f905d805b70596057505540533051204f104d004af048e046d044c04370422040103e003bf039e037d036903550334031302f202d102b0028f026e024e022e020d01ec01cc01ab018a01750160014b01370123011000fc00e900d600c200af009c008900760056004100200000)) else (if page < 18 then (0x3ec1760b3bb05982afec17e0bbbf05d82cfc4162091f106082c704162091f105882a6c4152091c105882a7c41620afb10578247041620afed046de8237b414b4a08dbd052f682c6c411b7a0b1b1052d58236f4157560a5b1055f582bc157ca0b5052da829410b520a5042da82a414b660a3a7051d2828f7c17e09fdf04f823e7c12e08fbf050827e8413e08fdd04e82576817409e04e0248115b60bbbb04fdd8276cc1272e09395049e6823410b9a091046ce824411b2208d042c5802f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087c505282171412a085c5046821708144092045021810986087,0x796077407520730070e06ec06ca06a8068606640642062005fe05dc05c705b2059d05880573055e05490534051f050a04f504e004cb04a90487046504430421040c03f703e203c0039e037c035a0338031602cd02b802a3028e02790264024f022d020b01e901c701b20190016e014c012a010800e600c400a20080005e00150000) else (if page < 19 then (0x64830814409904902281130007f83e41ec0de06c030817c0b805a82880fc0789483200d005802801240880089a02d00e805501e00e006a02400cf8030415e0a303e4a015003801a80c00520260045801c008003081540a004d0100067f419a0bc058028c123fe0fd07d82781380920455801c008003081780aa0500107e83e41780b805180d3f41c20dd05d027812408ab005182200f2071034c001c20db06c0340140060f905c028c08203dd606701d80dc05e02c015c0a004f023005801de20c9058028c1320288003c41d00e106682c00e12805401a00700290130022000c105f02d4152040dc06803341940c402679834c167f60f3059fb83cc167ee0f3069fa83cc167ea0f3069fd83d41e7ee0f5079fe83b419bfa0ed072f883b419bfa0f1076f883b41cbfa0ed075f783ac157f60ef075fb839c18fde0e7063fb83bc1cfd20e7053f4839c18fee0e9073f783a41cfca0c5052fa839418bd20e5062fa83a41cbe40ea07303901840a2e7061f9839fac1cfca0c3fb06d832fec1b60d3fb06f836f7c1b60cbc7061e2830ff417a0b5bd05a8277f41820bdc105e82d6f41760b5,0xd0f0cb90c140bb00b3f0b030a9f0a2e09e5098f092b08e2088c084307ec07b0071906d00679062205d8058f056d054b0529050704e504c304a1047f045d043b041903f703d503b30391036f034d032b030902e702c502a30281025f023d021b01f901b0019b01860171015c013a011800f600d400bf00aa00880066004400220000) else (0x3d01780b805a82a4128034ff07b83a81c80d7061028ac00e004001f40c205502800800332805400e006e03001780a4048008a603300b80500268128089780b805182500697807c02000f207603a0154082019fd07d03d01d80e105e01f3a01700a90530220051e20e806c035419a0c90440122000f907b03a01920c104c81e2000ff07083701ae0a004c8183fc1f20c105f02f01600a004ce482ac1400910470042f80fc03e81e40d805c02a8106000fd070836019a0c90500183fc1c20df05d027012408ae806102e015e0a9051024811408801468033c15e0910460220021920c2054828812408a044f4036019e0cd064822010a0489483200d0058028012408c0088003f41f40f406e01f2500a803400d406002900c8022f20c004802000a004101c0080022008a0030010004101c00c004000dfd07083781b00d00500182200e10688324060020008803001140060020008203e01c00831814c096047022010f0006082d41600a004c8103c41c20990488230110010f1070828012208c0440043e015008003c81d00d005801a80c00520089483e010007903a01a00b00388003fc1820bc05c02bc081c20dd06a82e813c0920455f01f808003e81e80e805c8781c80d406603201080457c07e02000fa07a0360154079840a9051026412408a044c001c20de06c03341400608003fc1c20d80678334140060f607983781b00d706a82580addc0c705f02bc10e02ed506682901280880428013b01b80cf066831011804cb003800c205c02b81540a004f0107a02f01700b504c8214069e80b805a825011a0348003c41dc0e806801c2980c906282140d805c02a814009a00cfd07c83d41d40e6061028b5010807402e01600aa0440120050018008002fc83d41d40e606102d4145e40f107783901840af0517e83ec1d609e04e02481154806401a00c2057028013c092008d0050024411c0880087a03541780b805a8290132034f405c02d416409401a61028813209204882281134c07403601920c604401b00b8055028013409000c8003f41f20e806c02e016a078,0x17b2175c17061695162415cd1591152014ca1481141e13ba135612f312aa124611e2118c110f10b9106310000f9c0f520eee0e700e0c0db60d450cee0ca50c4e0bf80ba20b180ab40a5d0a0709b0095908f5089f084807e40781073806e2068c061b05c5057c053204b4045e03c70371031b02c50254020b01a8015f010900640000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x93445d06f017b3c188829014002401049b07601b31016982500296a0afe09c00e5540450210014004aa808a043002800dd041e40f003901c3a01c5c1cc066e2c6ed07201932f18d417403ad14661061010b44197c184042ed60fe03f76b07e01f3761b176d1acf591a2f1a18370617462e10d61a1037e21ddf1c367b48110008ed60f803c60024010006d028010407002000880233c1920af05002441100108003e41d00e106a82e00f0075dc068030c099b80b5050027413208ce106e03601ae0cf06682800c17c07e02000fe07d03a016c0ab4008003041780b8058028010003c01c00640233405a02540e803c01c00d4048019bc05c02d414809403e81e40eb5406a01f40e805802a8134092014a603300fa05b028013c09a044f0070836018c09603c81dc0e00379a03c016807403801540780380120067c019807d036f402e015208d04400a3e41e20cd06483041600709a02d00fa07901e00e006a03201274035c1aa0c9062022010e048bc03e010007d03c81a00b003500ce783081600a2050024812208c0450220021f20e806783341920c2051026412408a0247403601a00c9062021c091fe0f906f03601ae0c604b015aa80d403e81e40c2043f9078835419a0c90440122e00f004001f40e206802800c2c00e004001840b80500248104033e20c905002441180880087a02f016a0a904c825006940060020008203c01c00640237807c02000f20740388160070029d60689bc03e01e20e906482000f207602c00e3fc1c20dc06c0340140060a0030010004101f00f00600198003e41e20cd06482c00e140040010407c03c01800a4040019,0x12b81286123b121611e511b31174113510f610c410921060102e0ffc0fd70fb20f9a0f820f6a0f520f3a0f220f0a0ef30edc0eb80e930e160dc00d5c0d2d0ce40c810c1d0b850b140ab10a4009dc096c08ee08bf0876082007af074c06db065105c70571050e04c4046e040a0399034302ed0289021802000182012c00c800710000) else (0x7e83d01b00d506202500c205d026e2029012808c0440217fc1e40f107783901840a2f407682f01700b504a00d3c018c0b704c824411008703800bbe01e00e907303901920a80384001fe0c105e02dc1600a004cfa83501980c506102100aa04df50728250118088042f8033815c09704781c2680b403a00f00700350148053fc16e0b005782a811c0870177e83d41d40e606a8308145fe0fd07a03b01b80bc03e7802f017009904281e40ea07002af8024411e070017803fb41a00a00488220021fa0fb07883a41920c205102781380920457903c41d40e906483081457807c02000fe07903401840ae038fd06a82f01480a304c80d3f41f60e6072030814409e04e02481153208902400426e0d603b01780b0057029005ba01ae0d006783241320880246c03401920c304401235c1a00cf06483101320880246002b812607f01fde01f008003f81e40d005802b80e3f81ac06102f813e4010c0840084001fa0ef07603981c80dc06102f014407c8003f41f40ec06a82f00f9e80bc05b82d412808d01a6082f016e0b505782800813405a01f40aa03801a80900337b03901a80cc064021008ad207203501980c804201149c0e406a03301900840228881b007803001500900194103600f006002a01200328209e02f00f804001f00b003a2209c02e00f004001d00a003222086023009802c00e004001e82086023009802c00e004001e5e086023009802c00e004001ef2086023009802c00e004001e52086023009802c00e004001e32086023009802c00e004001ec2086023009802c00e004001e9a084022009002800c004001622084022009002800c004001692084022009002800c0040016aa084022009002800c00400166a084022009002800c004001682084022009002800c0040016f2084022009002800c00400166e084022009002800c004001652084022009002800c004001632084022009002800c0040016c2084022009002800c0040016060f8c18c046ee871e0bc05c00f0071b30cf415402a,0x17071697164e15f815a2153214cf146b140813bf1376131212af125912031193114a1101107710210fb00f5a0edd0eae0e4a0de70d9e0d3b0cff0c8e0c520c230b980b410aeb0a950a3109da0983092c08d5087e081a07b6075206ee068a062605c2055e04fa0496043203ce036a030602a2023e01da0176011200ae007c00310000)) else (if page < 23 then (0x31016a099048822010be00ee05f029811c0700177c83c01d009904401c0082031b003c01c00d604001c00c205c028013c041fa0f907802e013208503800d3801980c003c81840aa05002681100820380107b03c01700b205302580e0036b0038010007f03c81840ae04d0107e83e41e20e806802c00e1d80bc05a82c0154091042ff83f41e20ee07403400e1aa0c90520264118088042ff83f41ea0f1077830816a0a203e7b02f81700b7053026410e036a703380dc05e027813408c00ea605001980c004001700a004d0220104070020fd07a02e016a0a404a00d3a01a00c90618220091fc0c004001fc0ec05e027810407002f0107f83c41d80e806802c00e16007002000c205e02c0134041f00e004001e40e806803081540a004d01c0083fc1fa0f107783981c80c205a82880f96007001840ae0550278134041fe0fd07a03c417609e04e024811407cae0540104063ec0de06b832413208702b6102d811408604200db5c1a80d00660324184099044021c0aa04d0247f83f41e20d006102d41600a204f027012408a03e01c3f81f00e00600207f816c0ae02080fff815c04101f80dff81f00e606f03601ae0c605b02580ec056ff07e83c41a00cf05801c33818408a043021009da00b0048822c110010cf064829812c091044021f1816e0af04b0244110087ee05f02dc15e09104380baf015407c035010007903a017c0b805802b8154088038f005701c008203f00ff903981c80c205782ac145e0091047821c0e004ec605b82a413208e044021ef00f804001e40d006102b80e006fe00a704381c0052027e806c033c192091044021c0916007002000f206102b814009e020b0038010007903081540a004d0106082c40e0010cf06483081600a2050024812208a0440043f41e80e80728310149fe0fd07d83c41de0e4061028bfc1fa0fb07303901840a2e806c03401920a0048822010e04800868031c140091044021c0210007883b01d00c904881c2000ff07c83a01b00b704c81e2800c0030810407c03c01c00c3fc1f20f707503901840a28003c41d00c905002441100700087c83c81d40e90648308145ec0ee074039c18c0a6,0x189a185117fb1798170d16aa161315b0153f14e91493143d13e71377131412b0121811c2117910ef109910350f9e0f210ebd0e400e110dbb0d720cdb0c2a0bee0bb20b760aec0a960a4d0a0409ae095809020850080707b10768071206a1065805f50584051304e4045a041103ae035802db0285022e01ca01660110009f00490000) else (if page < 24 then (0x10007083781b00d001080640230007c83d01b00b805b82d412e09403c00d2000f906c03541700b705a826412e07801a7c83c01700a604b01c008203f01b00bffc1f20be05c02dc14c09601b7e03e01c80d405e02e016a09904281d0069b00d0064831011e0880438122000ff07c83dc1e40f107403901840b005101c2000f907403601aa0b803e81d406be20cd0500244110010ef06b033818e0c2043015c09fd00d0064831011e0880438123a01b00cd06483081440a004902441140480087f83e41bc0d7064826410e056f6078037819209904381c00add00d506683241320910440123a01aa0cf06482881320920488228110048f906b82f81700b7053026406d6007f03801a808003c81840ae0540268083e41e80bc05a826410a034bf03f810007f03701780ae04101bf803601a80d006783301100870380122500a803400f40700290047e83c41d00e106802c00e1fe0f107403841a00af0387683541920990440217c41d00d706783241320880247883a01b00cf064822010e048f107603a019e0c905781c3fc1e20e8068033c182070fd07883a01c20c904881c2680b403e81e4070035014805354148099046022010a045a603300fa061027813408800cbc03e010007903a01a00ae038d506482d4122088042ff83c41d80e106802c015e070d505e02e016a0b205200d2500a803401140700300148017f81980ae026010407ffc0b4057010407e034f407982e016e0b504a00d30815c08a043021005d4c06601b00b804f0268110019fe0ee05802bc1540a602080fc06f840b30450218109c00cc04001b00c205c02c013c09a0440100033fc1b40c105f827012408acd06482d4132088042c001fe0f907a036016e09903c7403541a00cd0648264110048e806b8340192099044021c091d00d806683241840b0051024812208a044012002160078038019c08003801840b80580107c03c01d20e406c03401920c405402200e0048d506803341920c604c8220091f00c004001e40e806802c01040780380180083c81e20e406102f81600af055029814402efd07c83c419a0c905801c2c00e004001840b805802780834017a0a004882200217807c02000fe07903a015c0aa038fd07c82d413208501a6c03501a00cc064830811e088043815409a048,0x1a0919a5191a188f181217af172516c2162a15b91570150d14aa141313b0134d12ea126011fd1172111c10ab102e0fd70f810f2b0ee20e7f0e1c0dc60d700d1a0cb60c600bfc0b980b4f0aec0a960a3209e909a0094a0901089d082d07f1075a070406bb065705f4059104ed046f03d8037502de025401fe019a015100e000970000) else (0xf606f035c1aa0c604b015b8183c00e10007083701b00cf0500183841b80bc04e826410b0007f83041780af04c8103a01b00d706a83401920c2051026412408a0245f010007d03d01e40d805c01ac001e20ee0760324160070ff06082d41600a004c8103a01ae0d006683241840a204c8248114048fd06e833417409e049022a000ff06082dc14009902054016807402800f0073f41f20c10580280132040cf06682c0140091044021e000fd07603841aa0b503e7083341820a004e8253401840af05102801240910450220021a00b005002441100850084001820be05c0280081820be05a82c01400990205f01f808003e81e40d805c01aff83f41f20f607403601aa078fd07c83d01d80dc06081f34015e0a004882301100878801840a004f02080c005e0110060022aa052019008a03401600a004f0268124014008e807083241880990488220091f20f10680324188099044012220090028012406002000880166c0b603f815c07c03801b8098033fe0f6078838419e0be03f7002400fa07903081600a004d0180080022008b003800fa07903081600a004d0105801c008003e81840b00500268083b81a20b005782a814c08602780b8023880b104a022010bc20d5066832418c09904401222208402200d4048019006002000b6c0a803b00f807003701800a404c02400b0023c016a09904402140e006102880478419a0b00500244110010f005e02e016409404281c00695502500a804501a007002f01480280110007883b01c20cf05781c2000f907883b01920910385f01f808003e81d00d805b01e55407a03701b00d506482280a803500c80540150007083781aa0d00500182aa044012008a028013c0600200088028011fc0f007783a818e06e027d5404500a402200a004d5404500a403200a004ea832414808c044021402bfe0fd07b03b81bc0be03f5e01f008003c81d80d005801aff83f41820bc05c02bc0817007802000e206e0340142000fd07a03b01b60bc03e440120050010004401c008b003800fa06102f01600a0020e806102e01600a90530290144099049022a980d106281840aa05002680f7cc17c0b805b829812c036,0x18ac1856183117da1791173a16a3163f15e81592150814b2145b141213bc1366130f12c6124911f311a9115310ef108c10360fe00f620ec80e650e020d9e0d2d0cd70c400bcf0b5e0ae10aa50a4209d1093a08ca087408110791073a06e3067f05e5058e050104ab045f041303bd0367030302ad025601ff01a8014400ba00560000)))) else (if page < 27 then (if page < 26 then (0x1e00d006782bc1180880380043fc1e00ef03801bc05fe00d506281c008a005fd07803701a00c404601c00999a0c906102d4144099049022810b0007e83e41ec0d505c02640f1880c2054828813209404902301140858802400c204d0180080022008ddc57f0610288084022f0057829c0e0029013c4012004f02680c004001100455408803c012008f03800c004000c0045000fe07d02080e006e03001050018007d03c810406002000cfb03c01bc0d806902580e0056c005a010407c03801a80c805202000a7f83c01c20a104c81c3d81e00de06c033c132087038015bc01c20dd06a81c0099d00e106c03341920c40440123fc1e00e106f81c00ad5501e00c905a82641140880380130014004a403200d0055028012408c008f9064830815e0a9051026412408a0146a83341520990440216200900278134060020008801ff41e40ed0730308145d00b505802a414c0990447803a01b00d006302640e00489403c01dc0be057823810e07001c00c005c0290120022980f006601c00d805c0278110019e00c803c81c00d20298003f41f40ec06e010407b0007f83e81ec0de05781fa800c003e81e40820380180083e41ea0ea07303541840a2cf064830816e0a6051026412408e045021ffc1f20e807083601700b703c7f83b81760b0057823805d760b805b82d414809401a5e01f008003e81e40ec05702a80e2aa044012008a0278124060020008802aaa022810c02f008803c0150007e83d81e00d805c02d40f0070a0030010004101a80c0052020a0030010007f02080dc052020ee07682f815e08e0175301e00cc03e81840a004d0220033541920c105a828013208800c50018008003f81040700370107403601aa0cd0648244110048b0038010007d03081780aa02000cc4012004d02480c00400110045f01f80f0064831410a0790380106f80fc07803300f207002a8107541920b104a022010bec0be05c02dc15209904380dbd81e00de06c031812c07002b5e01f008003e81e40ec05801c00d7f41f40f406e02c40f9fa0fa07a037014a07cf207503981aa0c5061028810b6007803801a808003c81c00c205002680835c1a00cf06483101840a204c8248114048,0x1901189e1855180c17a9173916d5165815f415a8155f14fb147b141713b3135012d3128a121a11d1116e1125109810340fb70f6e0f0a0ec10e6b0e080d560ce50c9c0c450bee0b8a0b340aaa0a4709f1099b092a08aa085107e0077c071806cf065e05fb0597053404c3045f03ee038a034102de027b020a01c101780115008a0000) else (0x7e83e41d80dc06082d40f96007002000c2057028013c0400198883141080550120064018008002c001e20ec074033c1600708003c41dc0e806683240e10007e83e81f20ec05a81f3a01b00d006482c0152091044021c09002800874036019a0c906302200914006001e40e204101a80c0041fa0f907603841b80b503e4d016803f01e00e006e035012005c0290007e83d01aa0cd05e01f3f81aa0b103f7403841b00cf064822010e0488003e41e80e806c02dc0f1fa0f907403601aa0c105c01e26812805a02a007e03c01c00dc06a0300148090028008f807803a41c80c705401a3d016e0b50588250069550220090045013c0600200088030014008f807803bc1d20e405401a3541a00c906302200f2069014fc032010007903a01a00b00500248110070008a804201a008803801800a402800c0040017f816c0ae03f010407f800a804802000d005002080e00600290100044011c20df06782e81380920454001f20f406c02fc1700b705981e2800c003e81840820380180082f81700b7059023c10e036ed4703f405e02dc16a0a404a00d3f41f20e106c033c19a0a00304a01e00a803801a008202400cec035419a0c90630244110048a804201a008803501800a403200c0040017a015e0a905002441100870140042bc140099048823010e0108882a00d003701800a40480089402a00d003701800a4048008a003f81e00c003801840820370148083f41f20f407403601820b503c75833c19a0c904602140990007e83e41d80bf05e02d413c09c04902280f9fe0fd07603701aa0b503e01d6c00e004001e40c20570278080023e00ef05781fc0e006fd006682c01400910438042000ff06082dc16a0a002050018007f030810406e0290104001f20f606c03541820b503c7403841ae0d0064822010e048f507802d40f20750386a02100e805c02c015408803d00a002000b00070836019e0a003e81740ab55011401900880280136007002000c205b02c0140041980b4e0db05100e804401ee106682c01400910470222500f005401c00d003d01c00238018007d03081600aa05002080e0060020d8060826412c0940440062c20a803400e00600290120023f41f40f406a833417807c,0x193318dd186c17fb17a4174d16f6165f160915a5154f14d1147a144b13e81391132e127c122611dd115010fa109710000f760f2d0e890e330dc20d5e0d080cf00c9a0c370bd30b700ae60a760a2009bc095808da087708210789072606b5066c061605bf055b04f70494044b03c1035d031102ad025401fe019a011000ba00560000)) else (if page < 28 then (0xfd07a81e40eb0007c83a01aa0b504c81e2900c803401840b004902200a4023500a7051021c052027f1064830815e0a2050024812208a0440043f41ba06102eea83241700b5050026412c088ff07c83d01d00d805c01e3f41aa0b505482640694007e83e41780b8058028010004101e00e0060020bc03e00fa07903401840b003801adf01f807d03c818409a035b803c00f207103601840920410187083241840af051028012409104502200217007801e40e206c0308140060029fd07083041700b005001033012006c02e014009a0440180080022008c00540240100068028010407003001480800320118003e41820b505802800812805401e409203501800a403310048018409204101480440190007e83d01b80b103e5f01f808003e81d00d806102680f2800c004001e40820350180082e00f003c81c40c204d014f403601a00c906203081440990490228091f00c004001e40d005802a810406a0300107c030010007f03c81a00b004101b8083d817c0b705a829812c036fd07a03a01ca0d506482d74015e091046022010e010b803c0100071034018409a030c905f02c015e0a6050024411c02e0085f82dc08203fb0038010006102b81540a004f0106683241600a004882200217007801fc0e206c030813c061f20f005a826410a07c03800d3f41c20d0066831011804c880184092041018004401c00c0044401a00b00500230110050018008002200c0044401200610268104060011004554045012403200a004d540a082a011406802800e00520200088030015800a804001a008203801a80c005202000455409402a011406802080c005202400c802bf41f20e10668324140060fd07c83a01b00c105a81e3e41aa0bc05c02d410a034e806c032418808f043812377169c1840a202d010807402200f7403841b00cd064822010a048cd06483081520a204a0248114085aa812805402280d003801b80c005200a0047083241820910460220021f60da059827813809204573832415e096048822010ffa0f4073039019a0b705a82cc13c09c04381f25208402681240480140040017f41f20f107403601aa0b803c46415003801800a404c0240045801c007d03081540a0049020808330169c1600af053028813c08e02080fc06e02e0116c033c19a0c9062022010e048,0x1a481a1919c219511908187e184f17ec1796174d16a8163715e0156f14e51474141e139412f01299123511d11187111610b2105b0fd10f470eca0e740e1e0dc80d640ce70cb80c470bf10b8d0b2a0ad40a6309cb0967091b088107f7076a071406be06680612059f053c04cc043f03e90393033d02a6024201df017b010a00630000) else (if page < 29 then (0x12702100880140060027f03e81ec0cc064021008803c01c0057c026412408a04481e0091da8ddfaa0cd05a8264110085ee06f034019e08b02757f0660133fc1a00af053028012208804380ba500a803401240700300148016500a803400e0060029011e7832415e0a604b022010ffa0ec07582d41600af04602166a05801c008003201600a0022000fd07a03b017e0bc04f027012408a03e4a016a09903400d406002900c8023fc1f20e806b832418209903c5802000fd07a03b01c00bc04001f00c205802800835c1aa0b805b82801320940447f83c419e0cd06082c00e17c06a830416a09904282000fa0790308134083c00c004001f40c205802801340820380180083c41b80d5066832412204cb003f41c00dd04001840b00500107f83041780b80580280081fa0f406c035418809403081740a9fe0fd06082f01700b70580103fc1fa0c105b82d41600a0ed06a83241840a204c824811408804353019807d02a8134092011da06082f413c0920454001fe0fd07603981b80c205e02d414407ccc04801f40aa04d02480c00400110044001e20ee07402f81600af05301c005de40ef07303901840ab0517403081700a9051028012409104500a0021aa0bc05c02d410a07501a6c02e014009904a023c1100878c8300150080034010407002900c8046920c005402000d004101c00c00520200045e01fa0f807a82000f206802c00e3f41c20d806a83401820a00307e83841b00cd0648304140060ff07883a01c20d005802bc0e17807c02000fe07d03c815c0aa038be03f00fa07902a8134083fe0fd07083601ae0d50500183fc1fa0e106f03601aa0a003052019006802c015409a0490088023a01c20d7067832413208802470833c1840b005102801240910450220021fe0e106082d41600af0500266800c0040010406e02f0100067fc1f20e807082dc132078fd07c83a01c20d805c02d40f1fc0c005702000fe07602b813c08202f0100047fc1f20e106c033c19a0a00305c02500f005402000e206802800e00600290044001fe0e106c033c1920a00307f83f41d80dc05e01f00f2075ff07e838419e0cd0500183d817c0b805b82bc13208701b67832416e0af04c822010f820bc05c02c014008103e81e7e41aa0bc05a8290132034,0x19d11987190b18b5189d1854180b17e61776171216bb16651602159e151314a2143f139a133712e1124911b2115c10eb109510250fc20f6c0eef0e980e4f0dc40d470cc90c730be90b930b300ab20a2709b6095308f0088d081c07c5076206ff068e062b05a1053e04da04840421038a0327028f022b01c80172010f00b900560000) else (0xbc05a82a413209403c81d40abc80dd06a03441900c506101540935c08604200bbb01a00cd062022c099c80d406603201840b504c822010a06802c015409a04901800800220088003fc1f40f607903c41c80c205f02880fdd80d0066830c11804ca403200ee06802f81600ae0500248022000ff07e83c81cc0e406e02f010a07cec06e033419208b02667832416e0a604c8248114087007e7021810804eddc5a706102880b404202080fc05e022fe07801c008203f017f503981aa0c205c02d41640a204a00d3dc16e07903bf3035819c0c80638308093fc08604201fbfc1f60f807a83981c80d406102880e9fa0b805a826410a07903a8156000ff07083701b00ba050027012408a0305c01e007d03881a00a004101878038414209904081e40839c0ae04f024011e08a008c001fa0f0070832418009904081e40c0051008f803381980700288047c019c0510268047f81f00e606b02f81700b7057826410e07601b7803a01c00d806603241880900440140091c00cc06001e40c205502801340820380100016800c0040010407003001280833010c0840267603541a008b0264b815c07f01800bc0540260077203501980c8062830809a049bc830010007902080d4060020ff06f81840bfe00c80308144023f00c004001f40f206802a810406002000cff83d81b00d7067832412c0569702b807c03001780a804c011003fe021810807cd404302100a9f80c2051024811408403e010800910067823c10e0300100044018008e106c02e016e09f04c8250111f80b504c822010a07c0260122f80fc04001f40f407401e0097f01a807d03c81600aa04d0220104029f80d403e81e40e805802a813409204100a7403601860880247802181080708083e01e00e10600207841be0d705d027012408aa082700fa05501e008003a0140067f83e81760b705a82c7c012408a04302100e15fc1fc07ef207503a41920c2054828a6411204801457e2aa824a6605a01d007803800a93816807401e00e002a66042011002800c004,0x172016bd164d161e15d514f01465141c139e132012d71267123811b8116f10f210c3106d103e0fc10f5e0ed30e6f0e190dc30d2b0ce20ca60c0f0b850aee0a8a0a5b0a1f09bb095808f408c5088907ff079c072b06fc06cd065d05ec0589052604c2044503bb037f0350030602b0023f01f601ad01880132010300de0094004a0000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0xa603300fa061028013408800ca603300fa055028013409200cf106c03501a00cc06483181840880420120089c00cc04001b00c205b028013c09a0200067f83f41e80f107303901840bc05101f3fc1fa0c905782a00e0028aa80b504c8244114088026812408a00afd07c83d01e20d806482e00f1540a4035019005f02e01600ae05502801240880140047c83c01d00e0066832414e09904902401140880420140091f20f005482640c2051008fc83c01d00cd064830814409904902280e004e0247803a01a00cf064826411007002b0123f815c08003f81e40c204f01b80bc04c011e006602000d806102e01600a004d02200800199a0b504c8244110085022f603ac1780b505802bc122085f906a82e016a0a004c8258111f808403e0013f41aa0cd06482d4132054fd06c035419a0c905a82640a9e00de064826410e07903b81c006ffe0fd078832415e070c004801f40f205002080e0040011006001e980cc03901b00cc064028013c09a04402100e804401e00e00300159808402e014009a04401e8050018008002f403841aa0cd06482641100488003fc1f20f107403601a00c205c02d414407803852019005702a814009e049022002218108043fd07c82d413208503e8067fc1fa0f907b83981c80b504381f3e41e00e106682d40f80708003fc1f40f6070835c15e07ea004b81e00c005701c0070037018008001c007bc832012006802c0140092020008802000fc80d4066032018a0c2024e002d810007f03c810406e026010005af00f805e02d415209904a02000f206802a81240713605b01fc0f204101b809802dfa0f007083601920b504a02140e0054fd07083601aa0c405a82500a9fe0fd078038419e0c904c81c00c1f00c004001f40f206802c01540820380180083c01c20c604c82580f207703800df841aa0b805a82801320960447f83f41cc0e1066830816a0a203e7f83f41c20dc068033c1320608c01600700270100064028008003d5406402d413209504501a00b0050024811004800c0050023c01c008103e8107f01e00e004081f0083fc0f007002040831005a82640a003501800800320110060023e41e00e105a81f00e004ce106682d413a099f607083601ae0cf04b015808ffa0d505c02d410a034f1072834019a0c906302d4110048a603300b8055026812404a011a803f816808203f0140072200e105082640a003000880300117c0b805b82c814c07903b80dbdc1e20ef07203081700b50578288128034,0x1c3c1bd81b741add1a5319d619801900189d17eb172d16d7163315b6152c1495143f13dc1379134a12f41291122111d8114e10750feb0f880ee30e720e500dfa0d8a0d340cd00c380bad0b570ada0a3509d1095408f1088107ea077a071706a7064405d3051204d6048d045103c60370033402d10288021801b4015e00ed008a0000) else (0xb40430210069f80f807803801820bc05c02c01400800205a8264051f00c804802000f207403401600a004901c00c002200c004001fc41c20a0048822010a010c105a82901400990498220083780b805a829012803b01b80cf0416a0a004c822010a07902c81278012008003f81840b005002780bc0400110047883301840a2050024811408803081440920108003841aa0d00668280132060d706a82e014009904a022010f0007883a01a00b003e81b7fc1e20ec074030415e070e806b832413208804381840a2011fe06601840be04f0267e83c41d80d506683041780b503e50010004101e00e006e03001780838414009104702200a2010e004802000f206102a814009a030010004400ff00b604001fc0f207402c00f8070037013005af00f804001e40d005501a8067341600a00488238110010f406c03541a40cd04a0153f41b80d506482d413208502a7f836c19e0cd064831811c04efd06682f016a0a004e8266800f806a02d815c08002a01040780300105b0288138092045021006c004bc03e0100079034015c06e0198003fc1fa0ec070830417e0b5050027813209204602280f95502200900450140092047018008002200ae806c033c19a0c9044021c0910007f83e41d40e806c03081700b505101e2aa0534114084022009002800c0050022000da06082f01700af050027012408aff07c83a01b00d706082e00f1d00d8064831811004d024011400b4c066017009e04d02200f6000fd07a03b017806102e8136aa024411e08a027803c015760b705802bc11c0870177a03701b60d706a8264128054b0038010006102d81600aa050027f8833c1840a2050024812208a0440043c41a00cf05402200fe04101f80a0021f00f007002040e0041fd07a036c1b00d706a82500a94e06701b80c2057028013c09200ef0061028813809204501c00b403a0110078039e00cc0308144093e00ae02080c7f01520a704201f006d980b0051028012208803881840a2010e806a833c19a0c904c8220091920b805a828013209604802200a8010fd06682d414009d04c8073341920b00488238110010d405b02b80a804101fd0018008002080f0070037017fe83341920b504c82400a8010e106682a41320910440042e01460990140042aa03e019008a04001e40ec06802c014009e04d02480e0014008,0x1a941a6519db19b918ee1898183517d2176216cb163415d0156d151614c0145014071397132612d0123911a2113e10e81092102f0fcc0f760eeb0e880e240d650cd80c750bea0b6a0aec0a890a1909c2095e090508af084c07db075e06e10698063505c4052d04f104c2047903fc0399031c02c60270022701c30160010a00ce0000)) else (if page < 33 then (0x6a02d00fa07903aea03300fa06102efa83a01ba0d806a83401920880247803601aa0c105c02c014009c04902281020790380183c01b00d5064822010e0700308144023e00c105082640e0010fd07c83041700b005002640f2019aa8110078024011407002800bc040019fc07802040f2061f007603701940c904601c0099ec0f005f02e015209904381c006d3405a00ec07003701a8090029d00d806783241880880246c035418809303e81840bb9809003881840a3fa0f906a833418207c8003c01c20d505002640e005102480472010806802b81400920440120050018008002de02680f805a026410007d03c81a006a02400cc001fa0ec06e02f00f207501af2835413208c0440216bf03a41920b50580280132092044021402174014409e04e008ad30270039550220090045014006002f0100064023e00b0050024411008703801380998c0af0548258122088043fe835414009d04c8246bf04401200870280124060020d602d015807401e00e0018009fe0f906c035c1aa0c606082e012c09503c015bf01c00df06e833013805ccf06682c01400910440043c01c00cc06402c014009104602200a0010f007003301900b0050024411008502800431014809d04c822010b0007f83681820b8050027012408a0207803841600a004402140e00510087603a81b80da06683101840c104c823011404c0208066680b403e81540820350120066ac0d602f01740b005702a811808a016f006603200fa07003401600aa0110047803201600a004401c00c2051f807803801820bc05c02c01400810380186980cc03601840aa0500268016980cc03601700aa0500268016c014009d04882381100109a02d00f207402080f006a02400a7f02fc1740b6057027bf81f00d603c01840bffe0fd06082e016e0b0050554048022810805002200d406002000c80440140058c01600700370100064028011003c600b003801b8080032014004001e4010805502801240600240100050022005ff07e83341820ba04f027012408a03e50010007f02080dc06a0300107f83f41820b805802bc141fa0f907603981b80c2060828813c09c04902280f9fe0f907a03601ae0c105c01e3fc1fa0c105f02e01600a0b0050022c110010aa8148088032012008a03401600a0049018008002200a00455406a022810807402e01600aa049012005002200a,0x1ae31aa71a6b19fb194a18cd188418141794175816f51685162115cb1575153914f0147213db134312df1296120911ca11a5112510b5105f10160fb00f4d0eb60e600e0a0d800cf60cad0c2f0bbf0b0e0aaa0a2c09af094c08c2085e07fa07a4073306ea06a1064b05a4053304c2043803bb03570301025d01fa01a4016800a70000) else (if page < 34 then (0x2220e806c0324188088043013c09002600b0038010007f907b83d41cc0d806b035019c0cc064830811408804302100aa04d02444410c057027809802c011004001ff01e00cc06001e40e005502080e0060020e906302a412c08e044021c0537906282100aa02900a0030010005cc0420130009fc0df06d035819c09e9a02d00f205502080d4052014cc045013000c004be03fc1f20e807083601a00cf05c02d410007d03c01b00aa03ca0821008802900a0044010005ff07802f814c08e038013805dfc0f1053023809c04101f80def208402a8124048014006002000bf20f0070833413207e038018009dd00d80680324186088cf06682bc1400910446702781380840270013f810807e00278026412e07000bf803a01c20d805c01e00ea07002a80d6900c806281a00b005502481180110007883b01c20d006782c010c084038010407f11043013c09202600b0044010007a003000fe04101a80a4041e00ee05802a814c08e03800bbfc1e20e8070833c0e1fa0f10708324152070fd07883a016c0b004302100e004101fde01f00f005b02000f2070034015c033fe0f107682c015e0a602080fc06f11043011806e02900c8038010007f806a826412a08603c530198050026812808803d0067f03dc1e40e606b02da900c803c81a00a004902200a4033fe0f907403841b00b804f025c12408603c005ac014a0a004b824411008700872830812408a04302133010e011006cd016807401f80f007003701a809c049920c704c822010e0560277e83e41d00e106c0354170078f406e03601aa0c302a4d016807d03c80d4052014fe05b024008203f0087c035417a09904402180f0048f806082a413208003c80a2000e106c034019a0bf05d02801380920450183841aa0b8050026412c088042c600b0038010006402800f004001f0415209903080a22009003081240820110060023c41a80a004401f40c205d00870033010007d03081600a004d0220080023b00d506182500fa06102efe83601aa0c304a0152000fd07c03b01c80dc06a02f016807c03a4001e20ec07402c00c2051008cb815c07f02780dc05e026008c001fe0da06082c013c09c04c821c08190068030816009a049012005001000580030417e0bc05c027808003f,0x19b61904181f17ae172416c11650162115d815741538146c140813a5134212d11261121811cf11861157111b109e102d0f950f240ecd0e6a0e210dd80d5b0cdd0c6d0bfc0bb30b4f0b060a9509fe099b0952092308a5084f07ec07a3074c070306a0064a05b2054f04de04a2043e03db035102fb02b2022701c3015f00e100640000) else (0xafe0b604e00dabf83c0184070f007481a4053e20e903480a2aa002800c004fe07b81e40efe00e903c81a7e41ea07d03afd82d81660328b0030013c41de06fafc0900086b02d812e08f01bec82640c2059f406a830817c0bc05c02d41600af04b825012408a01a00bbfc1f20f107403601840b805a82c01440780387c82f01740b805b02d414809404900d0065e00e004001fc0e206c030816009e03001068033c1840b005102801240910440042800c003c818408203e0180066980cc03601840b604f0268032c00e004001840b60580278136f00f804001e40e80490148066c00e004001840aa04d0248083841ae0d506783341400608003e41ce0d706482e00f1e20ec074033c15e09103876033c19a0ca06482140992805401a005202600880164c0a603300d805c02700343811c04e017007801e006f907083701a00c104c8182800c002080f806a02901070835416a0a004e8233f41e20e806803040e1ae0c9053026411c087ea06d03301960c20256e02f014009d04a0233981ac0ce063821808dcc0b6054029c10c026e406a03301900c50226a03301900c50420112a40d203901680a80539902c80e403a01b00cf3815c09e047821801dac0b604f025c10c016ce04f024011e0860074041fc0fc07c03801810107f03e01e00e00606e036018609402a6a8324156099042de02e014809301a7803841920c1049022010a070008708300152099014e602400d805c0278134088030008802000ffa0e104e826410b4806401a00b0049022009c010007900420040009ec0b7054826410e04101f80dbf016807903a8157e018007d03c81a00b005502080e00600208003841b00d005001740aa04dfd07c83c013208503800d2000f707903c41d00d006102c0144070,0x142413f213c0139113621330130112d212a3127412521230120b11cf11a010e2104b0fc10f370eba0e560df20d8e0d2a0cc60c700c190bc30b6d0b160abf0a680a1209bb0972092908e00897084e080507bc0773072a06e00696064d060405bb0571052704eb04af0473040303c7033d03010290026101fe01c2013800d4007e0000)))) else (if page < 38 then (if page < 36 then (0x3f41f20e606e03081780b405101f80f8034ff07e83e41d80e607203541840bc05101f3fc1fa0f907303701840bc05101f2800c0040010407603801b80c300108080022010407c038012008002800c0040017e41e20b80548290110028e106782bc1320910440216200a904c81840a004d01800a40320110045e01f007d03c81a00c205501c7f835c16e0b5057829812c036b0038010006102a814009a019008ca015e0a704380e00600290120023e41d00e106483181220880245540a6822810804401a806401800a0044400a004f018008002200c004001ff01c00cc04001f40e806102c014009a0440106a8324152099048822010b5502f208a042015409202900c80440155501f00a804502000f207402480bc0520190050023e015008003c81d80d005802480e0060029002d54094822810805502200a40320110050023d01780b50590290132034aa812805402280d003801b80a402200ae106782bc1400910460222ac0d603b01780b0057023009c00ffa0d5068033418808c0267e83cc1d80e105a829012807c01a4001f20f107403601a00c205c02c01440780386a02100a8004cc05a705d028813c05b0117e83e41d00e105a82640f1e20e106a02640d206102a6a030413206102a00a2f80fc06a03300e806102a0107a01840b705802a413209204502200515502500e104c82280d003801b80c005201100550018007d03c81040320118003ec1f00f107783901b80bc03e01e00c205fb0050024411808803881840a3d00e10648280132091044021c090010f8067833416e0b505782640f00489482100aa04d0120064018008002c600b005501a80a404001900b0023e018209903c0184051d20c903480a7c01d00e006c03541920a904c82140a0048afc1100480140060020006001f5419a0a404c822010a004ff07e83e41e80d806b82e00f1fa0dc067833418808c0266ee06102880b404201d008803c01cfd07c83d81d00d805c01e2640b203900fc06c0339401a008e03801800a4048007f805a02000f206802c0154082035014805384152099014f903681a80d30297903681ac0d30295a82a413203500cf902e816c0b4059f902e816c0b30197502cc15c0abafe0f806101e2bf83f018407c,0x197218e8185e17ee178a16e61690163a15af154b14e81477140613a3132312b2121b11c51145109e10070f7a0f240ea40e4e0ddd0d870d170c7f0c500bf70ba10b4b0b020a9e0a21098709300898083507b8074806d70666061d05ee056404fe04a8044503ef037c032602dc027801ee01bf01830147010b00cf0093006400320000) else (if page < 37 then (0x70032010006102e01600a004f02481180880200046d02e8142099049024411528054029c14408703400c00520240047f83e41c20d80678324140060aa812805402280f206801b80c005200a00455409402a011407903400bc0520190055c01e00b403c818409a034014ca41c008003081700b004f0104a015006d01c00c005202600450018008002080ec070030017ca01820b905a02640d004101a0022c00ff06f834410006102c0140041b807c02e81680a804c01d007803800aaa814806401a00c205802b81540a00490050022000ff07703841ae0be05b81fabf15502920a804802280d00610280124082030014808002200a00457e07883341840a2050026412408a0087c83c41d00b401a00a4013fa0f9078835415209903c7c83c41680990308144068011f107483841920b404c824410007003081600900340180043f41e80f107603701820bc03e4a418008002080e0060020006da02400f207103080d0041fe0fd07883a01a00cf0585002500c004001a008203801800a404c0200047603701aa0d006682140994007e82f410004101c00c00411102a8124048019006002000b29043011805e02900b00380100078003841ba0d506082e015e0a004f027012408aaa812806a83401920c6054022811007901780a403200aa604001c20d806a83401980a003e813c09a0440064001fa0f1074034016006faa8148094032015006802c014009203801800a40140089482180ae049013006401c008003ca016c0b405401a00820340180023f41c20c105f02e01600a0aa8111042813c08c037014806402200a0045581ac07f02c015c09e04601b805be41e20ec07403841920b00387f83e41e20e806c02dc132078f907883a01a00c9061030414409903c01c3f41f20e806c035418209903c68033c1840c105102641240910440042820a804800e0052026010004401c008afc0e80708324140099044021c090010e106783341820bd04f027012408a0265540a082a012006801c00a404001100500237c18e0ae047821801d1107802a00f20710308140070030014802298140066030010006102a814009a04402080e00416007002000f2071030815409a020aa80c0048022810005002080dc06002f0100064023fe0f906082f016e0a002055409402a00d004901c00c00520170050022c00e003e81e40c204d024808340152091047023010e010aa814806402280ae05002481180880190057583701a00cf0668230099320340146002b810007902080dc06002f015008001c007fd070832416808502600d3a01ae0cd06483081440990490244114048,0x1dab1d071cb11c331bd01b431ac31a5f19fb1997193318c2185117d4173a16d615fb157b152514cf146c13ae134b12e71291123b11a3114d10e9108510140f7c0ec80e230dcc0d180ca70c360be00b530ae20a7f0a1c0992092f08b2083407b4073706aa066105d6053104c0041903c3033602d2027c01ef0199017700e0008a0000) else (0x2aa03e019008a04001e40e806802c014009e04d02480e0014008e807203601a80d0066032418c0550268122c008003f81840b8058028013c0415501900a804501a00aa04f024810405201900880280110007603841b60d8068033414008c0267c83841b80d50678304140060fd07083741820bf05b82481157906282100aa02900c8030010005c105f81fc07fc20dc06c033c1920ba050027012408a0307f83e41d00d806082dc0f150090037014009e03e01c00dc06002f01480440115c0a804801b80a003e01c00c005e029013004401c0088882180ae04f0130064022008003c401800a804802000a004101c00c0052020008802000f55022208502b813c06e02900c8044014008a003000fa07102080e0041d00e106c03241840c1051024812208a0240043c416807101a7883a01c20d5066832410e048b404801e40e206101a0066aa04441920c7045021409e037014806402200a0045801c00ce05a01fc0c20580280104068020f106483081700b7054828812408a014554054022810806802a81340700300148064014008fd070834019a0c40488132aa033011408403e81b00aa050026809003200a0040017fc1fa0ec06e030413c09c04902280f955019808a04201b00b80550280134048019005002000b55005e0290138028009fe0f907403541820b805b81e2aa052019006802c01540a004f02480280116007f038016806102c014009e04101a0082c00e003f81840b005002781040416007001fc0fa06102b8140040019b0038010007f03081700ae02000cc001e20e806682440e15f8180090040018409a04101e00e0011f20c005a01e40c2034014d5401b806402e00a0027403601a00c906102c01440a004902441140480087f83f41f20e606e03081820a203e7c83d01d00d706482e016e078f907a03a01c20c906082e00f1f20f40748324168034aa811105702a011406801b80c005e029008802801155025c0ae01f00c005e0260128044014004aa812e05700f806002f015009802200a0027f83e41e80d806082dc0f1680340148026d013209101a6402d013209101a6482d014009904880d2000fd07c83d81d00d505c0266000f9074035c16e09903c57e07883a01aa0c9061028814009904902281100480085801c008003081780b605802a8083a019e0cd06482d013208802a0120069e20e806482d013208803f81840be04801a4a00d003801b80bc0520240046002a010004101c00c00520260100034011ee0b6054029c10c026a004882381100710308147341920c1050024411c088,0x1d1a1c4c1bc21b511a9d1a1f19bc195918e818b9182f17d9173516841613156114d4147d13e613b7135412fe125711cc114f10a810520f9e0f210e6d0e210dbe0d310ca60c350bc40b530b090a890a3309e7094308d30870080d07c4071d0690060305ad057e054f051304ca0466040f035b02ea026d01e3017f00f500ac00560000))) else (if page < 39 then (0x8003fc1f80e806c02640f807801b4001fe0e806c02b813207801b00ba8007f0308104078038018008003f2807f83e41b00c104c81e00e005602a01200600190046e03601aa0c4060826412807502a01040335f8aa8141054024011405002480e00600290100028011550150090040014008203e01e00e00520200088028010007ddc11107e03801840a203e81d00d806102e81600a004202080fc044020ddc0c205101f40c205d02100e804401efd07c83c01b00cd05c0264128085038006402bb00c205c028813e09904b02501240910457f03ec1e40f0075036817407001df803041320700144402000c105e02e016009903081340800300088022000f006082f017007002000d805d1008003041780b804c81840a00300088038018008fd07282e016a09401a57e0678334152091044021c0219809003e81840a004d02200c00400110046783241840b70530288132092048822810fc00c804001e40d006102b814009e0490100016c014009104402140c2051026ed02e814209e04c824812208a94813409203500c802000be20cd063824410e010aa815504501100480140060028010006b0815409202900c8044010005b0813409202400a002000b5502900c803401840aa04f024802801128070830013206801c00c00520240047f83f41c20d506802801320609a02d00fa07901c00d4048014afc0c804801a00c205702480e0052020004001e9209003401400700300148080022008003d7e054826410e06102a8124052019008802000bf80f407003601aa0cc06202e016a09904b02200b8054fc07c83801aa0cc064831016a0a904c822010e05c02a012008b0007c83c01d00d805b82640fc0780384a015006d03400e0052007e006402000d006102b814009e0490100022000f906082f816a0b00504a015007903400e006a030014801e000fd07783b01cc0dc06102d414407cb520c2051016808403a011007a5c0ae03700f805e0260077f83ec1ec0e8073831817e0a6e806b83541a00c9061028812408a0440123c41d00d706a833c1920880245e415009003400e0052020008802000f2808802a012006801c00c00520250100044010007ef07603a01a00cf06683241100850260123f81d80e806802b815009003f01e40e006102800c005202000c804400f920c405a8250122085f1074036019e0cd0648308144092045022009132025002d54047822802200f0057f030413207e03080a3801be0cf030817ee00fd07682000e206802800c3f41e80d806a833412808502a5801fa0d0066831011808003081600aa0500260082aa82a00511005702a012007f03400c005e0290100044010007aa80a804802280f2068030814006002f014806402200a,0x1ef01e7f1e0e1d9d1ceb1c611bad1aec1a04198418ed186317f317b7171216a115fc15b3154d14c3143913a2133f12dc1285123c11bc11581101108110030fa00f3c0ea20e170d7d0ccc0c010b830b2c0aa20a4b09da095c08f6089f083c07b2074f06d1062c05a204bd047403dd03bb036f032602ea02860223017e015900b40000) else (if page < 40 then (0x16007f83f41e20e006102f016e0b5058828810007c03081600a004101f8082c00ff07e83c41d00c205e02d41600a204001f00e006102c0140041e20b0051813805c0108883e01e20d0066830814409904901c00c204e02601040500190087882a013204e026010406202800850018004101b80d405e020f107402e01600af054822010807c038010407e028fc06102880f805a01d0078039fe0fd07883b81cc0e406f030817c0a203f6182640f807903a817406b0107883bc1840b005782a4132092048822805001900874030815e0a905102841320920450220050019ddc13406102d014407402d010807e03c01c00d404802200f0066c00e006703300fe06102c01400980410104d01f00e105802a413207d038015009803801700a00480190084441f009904001c00c2050024810406002800cde01f00f107603701820a804001e40d005801c00d40500199902080e4033f80ae03e00dc0520279a03f41f20f007403601820b404c81c008203c01c00900334007e83e41e00e006082c01400990380104078038014809c0411107c83a01820b404c81f00e00610280104068019b003801a80ce03f81840b00540280104041e00c8054026412007d038018409204101c00a4033fa0f907403041780b504c8104068019aaa0a204f02701200420110042500fd07c82d413208503400c00520190044601fe0fd07c83c01d00b504c81f00f007002c015405202000c80228013408c03fc1fa0f907803a01800b805a01e00e005802a810407002901000640112807e83e41e00a804c81c00d004901c00c00520198883c41d00b405482640f007003081040690007f83e41e80e806b82640f12808c02a00b005501c00d406002901000640100078003fc1e20eb07402c00e11807f83f01f20d805482640f807803801600aa0290100064011fe0fd07c83981aa0c205102740f9560a004d02300f406b03001680ae03c01d80c806102c010407003701a80a404e019004554094046015005801f80e006e03501800a404802000c8028011f80f9078835417c0bc04c81f006c0340174d016807402a81040700350148066680b403a015407803801a80a40334007c835015209903801840a804101c00a2800c0038818408203c01c0082aa83c00e10007c83c416c0a904c82280fc07c03800d80515502220c804c81600aa05002681240320170050022000ff07c83c41d00d806a83081700b005101e00e1e20e805802bc1520a704201f00e004101fdf01f20f106a83401600a904c824410007d03801b00a803c01700a00320108883e41aa0c005402640f0061024810407002800cc4413206102c810403328074830413204101a80c00520190044a01f20f006a8304132070034010406002900c8022800f006002d810007f0380104052020d804c81e00ac0540240104063f20c9051026412002e0140043e41b00c906082c013207803801840500108003fc1fa0f106481e00e002e0084a01e00c906102640f006802080c4033d00b404c80d00217007e03a41c00c9060826411007c03c01a00c20410087e83e41d00d806082640f005401a5c01fe0fd07c83701b00c105e026410007803881500a004802080c00330007e03c413207c03c0150090034,0x24a523b222d9229021b7214720f0204c1fe91f5f1f091e571dc01cf21c671b9b1b031a441a1519cc190d1841179c1711166d15f0158a14ff14261319127411e9118510e010890fbd0f4d0e330d650cdb0c6a0bf90b6e0b0a0ae50a4d09a609010877078406df06950617057204f40491042e03a4033302b5027901c7015700710000) else (0x12807a03a015007c03c01d40e006402a012007003501980c005e02901200640111108003fc1f00f407883a01aa0c905e02640f807803801840b004801e00e806a02000f0066220f806002d413207803081040520199403c41d20c901c00c00520240046ee0b003801840a204001840b0050026810807e03a0110080039bb81840a202f816808403f01d00880391106002640f00710308104052019fd07c83c41920b504c81e3e018408a04201e000911078030013207803081040520198883e01d00cf066832416a09903e01e009003d00c8022220e8068032418c088042015409002400c8030010005aaa0fe03f55505a00d2bf155419804cb003f01c008003e01840b005001f80e804001c9403e41e00e906481c007a0380148022220c004c81e00c204902080a40336007f03e01c00ce03c01840b00500208083f00f805a01d00780391106402640c204100cc441ec0c105b826412c080034010406c02901000640114007e83d01e20c105f02d414809904001040680300100067c01900c104c81840a204100ccd01fa0f807883a01aa0be054826410e07801e00e006c029012006400bf00f1074030413207e03c01840be041014809c0335502500a8034012408e03801800a4014008b003fc1fa0f107403701840be05e02dc16a0a204001f80f807003081600a0020,0xf550e550d2e0cb00c3f0b710af10a800a2a09e1097008be080c07e707c2079006f8067a0609057e053504eb0439037a03170231018d01000000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2588 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8220+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8220 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8220 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8220 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8220 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8220 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8220 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8220 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8220 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8220 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8220 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8220 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8220 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8220 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8220 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8220 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8220 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8220 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8220 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8220 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8220 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8220 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8220 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8220 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8220 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8220 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8220 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8220 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8220 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8220 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8220 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8220 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8220 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8220 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8220 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8220 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8220 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8220 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8220 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8220 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8220 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 28, refAt (2560+i.val) < 8220 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2588) : refAt (i) < 8220 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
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
    · by_cases hp30_35 : i < 2240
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
      · by_cases hp35_38 : i < 2432
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases hp38_39 : i < 2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hp39_40 : i < 2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8220, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2588) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8220, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2588
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77508c183a1c182e05e90413818dc281e139b00458091c27ba0067031e823d4022e07b5049f8167c18e2116b027f81e540ad60305007881edc1ea6073706148469c22760b0d023a81b3c002e12e9097381d7c280a03b3080d8090406d2036d031984b220ad713dd00458503c00da11a902f481a9c0d5206e703ba8460c1d0e0c17031e823d4022e07b5049f8167c09fe07950638824140e0e063709cd8091c00ce0b890319815e40afa0949049b82b6c22760461023a81e24047a097308da814a40f3d04ff863881b9c0eea1183074381aa40d4e04ff06bc81cdc234e0c28808bc01b40c7a06a708d481aa40dce077508c183a1c182e08270a078188c1cf6063709cd80b7c0116024709ee8019c107a030d03238045c2732143103a58205c100209030a1382e7c0f1201fd016b80ee40c7e099e808bc045c0dce06a9073d815ac0b160b89011f81e54178a0bcb080e4162e0dce06a9073d8055c03ee057f83c482e6c0f3d056b837381aa41cf6023b04fd807f40f3e07890297c126413d901178230811d4187607888036c503c01fa13dd0033801b4240e083909d58045c0e0e06a9037381dd40f5e072104bf813ac11e211bb03af84fd40e6e09dd01ac80f040f6a030d0507837dc0d9d03c183d78431c1ea60b43064e81eda022f0067007e84f7400da1207041c84eac281e04a3008b81c0c0d4a06e503b881c7c12fe0cd101e0813bc16f6073506a3803d427ea07b1018281d74233204f982a181eca022f0067007e84f7400da1207041c84eac1ff6140f09cd8029c048e0117018b816940b2e058b007a8271c141e04f9040682044103e08250133840c4063a0473029781c6c0e4a0fa509ce828640e320717029ec05cc2579052f8a07811cc240e0839016f803f427ba051189cf84eb2022f140f02748128c00ce00fd09ee801b4240e083909d58045c09f2030d06a38283c103e026704af80c7408e60b05086f80d64239104f9890381c8c0e1606e9035681de407820cd1096880a460e7213f503b04045e00ce00fd09ee801b4240e083909d58503c127e0c2501338351c022d0267840f820ac104a095f09c84045e00ce00fd09ee801b4240e083909d58503c014e00f5058480c14022e0725038781df40d6206eb01e08334425a20d4e808bc13a409461207041c83fec27ba0f5309168045c27ea0711037781b5c0d1203c103958099c13b2080508fa4045e0e26069109d3401b6281e0159007e84f7400ce082706a385054284a142b008b8128c09d2006d040b8204c102a080103ff803d416120317018280a442852074f07a9848b40e4e00d1039e40a4609d204a3038581ba40eee06ad03bc81d341d52138103dc825fc077a0ea3019a83d2422c201f5023a8099613320c368036c503c284a011702748128c285613dd007e8019c104e0d4709cd8022c00b20247003680ef42852070b037481ab40d56077908c083a1c182e007306fe81e8404ca030503dc84dfc22c213bb047584f6c010d02658a0785094022e006d0a1484f7401fa006704138351c09d2024709cd801cc1bfa07a1035581ab40dd2077908c083a1c182e03bd0251850ac011609c70148823c411d60087039c801a401b602648148c1de40e1604e90501847240f1604750236825ca00e7082706a380c5c0b4a058b0653803d4138e07b90410820ec106e0ca5006d8037c01c6141109d98085c251e07a08036c045c284a13dd007e8019c104e0d47003680c5c0b2e0ca703a6401b6281e1425008b813a4285613dd007e8019c104e0d4709cd8022c048e006d0039824fc0522138903938496411d60f5305e3848bc25a6074e8148c509400ce008b007e8503c27ba082706a3850ac022e006d0039824fc09d204a309cd80164219a113f014881c3c0efa06af03588507c0e760c1704758144409f204f504cb83dc41ac603c109da81d8a052300fd0033844fc1072008b0a0784f74104e0d470a12850ac022e006d0039813a40946139b00e88029c00b20f5309be84e340012026701e082744010e00b500568028c0a3e085309e084eda04cf04e907b8836240a3e09790398401ce09d204a3041384f740e1606e9035681aac0ef2118103a681ce41d0e10cd089f823ac182e07b909de80f6426fe04fd071f831c400e6093d004382c1c011f03c102b1401b6281e1425008b813a40946142b0a0a84f7401fa006704138351c011e10cd09fa801b404cb137f03dc4023e09d204a304138022c24ba0741037881a340db2068b09e185074010e097f0034801ac0e7a0a7301db848b41792056303a781d140a960305094582d6a00db093f0612813a4094608270053803f4011613dd041c84334227e13f500668099c00da076303d180edc1b11006d82748128c014e008b091681b6c0d2206f303a881a3c0dea0753035f81d6412fe0009092d8314c143209d10043814fc0eaa006d00358023c277207db08bf82ac41d0e0863042e845dc04ca002d055a80a3e0142027b84348029204cf093f0612813a4094600310050802940a3e027b014783dc40ad60d6301e081b6c0d220763035f814f4001209d10043801b404ca0267089484624115208ab05a74045e285614250a0a84f7401fa006704138351c281e139b00538022c0e0e06a7035481b9c0eea07b508c1824fc1d0e0c170a1981d2c107207ff065384334227e1431018b81edc161a0f53036781cdc27ea00d9006680374022e0031005080a440a5e08d7046a823c40afe008702b6801ac22ee07c303eb830cc1af60113058b81e2415f60d768297c2c340d9e0a4d06a181efc0eea0773038281c1c048e10890286835e408c2046d03ca81e240fb601f50120808542336051383f482aaa022f074b03ff81ed4127e06e70354839ec0eea0707005381e7c022e052f0289814a4147600a1057d800b418e20c910a134045e0f6a093f004581a9c0d5206e703ba8460c1d0e0c1703a581ffc28620b0d0367839ec0f3e049904f681e2403160f53039b8029c286a08dd04718428416d21427001684064280e00a100528045c286d) (ReplayFast.packedGroup 2 0x63f027f415ae1076083708cd413fe0b12090505268350c0f7e077503b981c140e0e00ef00758304c0a9e0e430134c1d2c0ffe13e6808bc124c120a064703d7829341a8607bf04138188c0dce06a9073d81dd40ee60705038384f7404d2026f04118205c1036086102bc828040f12063f06b881034265613e703a5403c60d4e006d08d481aa40dce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6370a0784e6c014e00fd0123809d427ba006700bd818a417120d0f011e8504c257a0633031a808640442058903d38045c0ad60a010075816141826056d02a78332c0af2) (ReplayFast.packedGroup 0 0x8bc46a4104e077503b981c140e0e))))
def a0 : List (Nat × Nat) := [(54,0x44418009903c0184082019), (57,0x2c014008083f01f20f106002640c205802080e0052020), (71,0x8003e41ec0e806c02a4132078), (120,0x8883e01e209903c0184082019), (139,0x6ee08883f41f00f0074030417809904001f00f0071030813c082019), (306,0xa6032416209404402140d805c02a814009a00c), (307,0x7c83c41920990480104062028), (308,0x6ee09a03e01840b405101e00e805a02100fc078038014808803c019), (317,0x13405a01d40e603c01c00d4048014), (327,0x9a02d00e603c01c00d4048014), (328,0x14007e030016c0ae03e010406a020), (480,0x14007e83e01920c005782a40f007002080e006e020), (636,0x1f20f707802dc0fc070), (648,0x2f814007c83c41a00b0054826412208003e81c00d806102a010407803801700a0032010), (649,0x4440b803c010007402800c), (663,0x7883a01aa0cd0648264110048), (670,0x16007001fc0c20580278134082020), (693,0x6ee06102880b404202080f404401e), (703,0x1f00e8068032413208803c0150098048)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x881013483a6c06a20e89022483ab4061a09fb011d818cc223902698079803bc00da06370a0784e6c048e02750033813a409e204ef03b881c54105a0315076a808ec04da0dc103198208c102e081b0522810b404d100f38a07803bc0946006d031b8188c2736008b0123809d427ba0067018280c64063e031b019082b4c1d12082b007980c540c7a023d0137813c41c1d026f831a818f405be00a7007e809d427ba04490756820f410be00f90137803ac0c7602f102c583b72089303bf09ee8166c24520da102b083aac1ffe051f09d8403ce281e006d031180c141d12031b018c803bc077e04a3005384f741d3204e9047a8169c0a3205610323848a41b42054f028f84f541d5600f309d740c1600da00ef01df818dc281e008b01238019c089204ff0182813a409e204ef035281a8c27521367069e8305c100207ff09cb829d40f3a0b7703d880c3413f503058a07801b401de0449027f8128c0c6e139b007e8091c27ba00670182818a411ea05188314c1c0c0e02076f063e81ec40f7e083d01868301c1a1e023b007c8080c0ff6119b00678032c0a4307b3097581d720a33006d007780efc281e04a3031b84e6c05be024700338169c140609eb02b08251c0c7e05190186827ec047611bd00fe814840df20bf108e481e3408ae13e4828cc169c140603bf025181c2c0f1611c9022b81e5c257a07b9073084e8c0f520b5103d040c160892006d007780efc281e04a303118029c0c8e059b0914846641b42056104a384f540a3e05190347823d4127e0b8b02a7831c41af203050498818a41cc20afb043b821fc0d0206fd087e81be20d1f083909ee84d9c0ffe13d882a7c01b400ce139b0123818dc0476063300778191c281e04a306d084f54107203bf02cd815840a3e119909148241409fe00a7007e84f741bda036901b68153c0ffe0aeb09ec800c4127e06a1037e81b8418e2093108054153e0946109709b384e3c237e0b8b08f581c5a09ff04a3040f820ac104e138e8224c01b401de03bf0a078128c0c6e062309cd8029c01fa0247013a84f7400ce082d018a818f4047a023b0319813fc0a9e026f0224824140b36122906d0815840a3e068f04b984e1427060839031481a4605e200f88347c03bc00da03bf0a078128c0b360561028f83684245200a709ee81a3c0f0607430018820e415d61097038b41a3e01de006d01df8503c0946059b02b0814640a3e119904a383684245209050323818f4062a082d03118029c01fa027509ee8019c128a0d710776815f4126a068f031484bac16260eef043f8258c12ee06f507ee82eaa0d1f0d71018a820b41b6e02f1010d803e42156083907ff8275c0e89062989ee81e8c261e13b103a74169610720aea8224c01b4062a063d0416809d40a9e026f031d813fc27360247031b8019c047a0635011d803bc077e140f02518188c05be00fd09ee81124107a09fb00fe803e401d607fb01788162c0e1a0a6503bd81e8c0f1a070f06a183e4c0f7e079909b884dbc158a1171006584aac0ec5058b841e80efc0b1e0df102c2845c40c8a02dc8224c01b4062a063d0416809d40a9e026f031d813fc27360247031b8019c047a0635007780efc281e04a30311805640e1606e9035681aac23020e8702c581e5c1442106703c58187c12e607a105ef80fcc0da20f5b0756834440fb6131306198102402aa0a9903a68189400660dfd022480f8c1c6d058b88ae8162a0a9f04ff09cd8091c00da0637003380c54047a00ef0a078188c10be086102a781e2c0e1606e90356828840f2e12bd02c5c08640f720e6103d44153e27ba00a70036803bc281e04a3003384e6c048e0637018a808ec0c6604ff04118205c1036085f02a7808f401fa082d007c81fec10c20d0f01df8188c120a0c510914846641b42051f02b6825ac0e86068d036c828841ae20745049a84af423fd056d805182bac105e0031001481a7c24cd054f890383fec212e07230628848a40a3e097908df413fe00da006709cd8091c0c6e0315011d818cc047a063d0416803bc281e00fd013a84f7409e204ef026f809b4181a0a1704118205c103600f90178809a40dda0723095684c3a04d300ef0a07813bc09e2006d031b8029c0116027509ee802040012004709c3831440a3e051d0078c2bac253900ef8a07801b40c46008b013a84f740d4e06a9037381dd4230611a9073d83a1c104e05e9060b803c40f5e0315008b803bc234e0e0e8077c01b400ce139b0123818dc01e207af018a8503c0c4606e70354839ec022e023b0319808f4149a0d4303df846a4104e077503b981c140e0e00fd013a803bc0f6a083d042f8280401d609fb09b8809bc0ff601fd03cf818fc0c76136f03c48126407d200cd06b8812140e6e09a7085e4045e0eea06e7038380654032e017b03678489c0f2900ef807881ebc281e006d031181b9c0d520e7b03ba81c1c022e0795007780654032e12270367403be022e07950036824140c8e00f103d780c540d4e11a9035481b9c0eea118307438305c149a0d4303df8209c0ee607050383818dc281e062309cd803f400b2024709ee8019c1a1e023d011d818cc01de00f9041c815ac0e96022503fa80ee4284607b7002981e240b12003304b981e7c0a5a0af902bc403be00ce139b0123801b40c6e00f103d780c540476023d06878045c0f2a0a4d06a181efc281e0623037381aa41cf6077503b981c140e0e027503fd803bc04d2058903db84074019e049302028466c1ae201ff03c4409a60ff600eb0319818d4120a064703d780c54149a0d4303df846a4104e077503b981c140e0e057904e98208c128a0943013781e240c7602f100ff81edc1826119b05898032c0aa2075e8077c4e6c048e00f103d780c5400da06370033808f40ff600ef011d8343c149a0d4303df846a40eea0773038281c1c281e0623005384f740c7e0269029681e7c12e601f903c48466c019600cd03af846bc0e6d026985268350c0f7e077503b981c140e0e0268808bc01b4120a0647007881ebc062a0a4d06a181efc022d) (ReplayFast.packedGroup 2 0x6d0311803bc01e6026d02518029c0892026f0182c06540312017b056183b041dd208f301b7840fa04df0ead0186820f400da00f30315803bc077e140f025180b7c1d3208f502d38280c1fce05610760818fc1ba5026d818c80c6c15a6019500c583a641d820269847a828aa01e7140f00778128c00da0637031184e6c014e02470033803cc10f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x117d00c5845a4163604ff81b78316a085b087f0204811242456079308be805cc02fa116903c382c6c0859044980ca8062402f607810363823cc085b036f0690409be281e) (ReplayFast.packedGroup 0 0x14660a321063047980dbc23650519843b848ac0f0e))))
def a1 : List (Nat × Nat) := [(119,0x4441f009903c0184082019), (120,0x9a02d00e803c01c00a4028009), (121,0x4441320780308140082019), (139,0x7c030413208803c01c40c2051), (308,0x1f20f10668324182070), (310,0x7c832418209904481840a2048), (311,0x2220e804c82181080780308104052019), (386,0x60826411008604201c40c2051), (534,0x7c83a01a00c9063830818209904381e00c2051), (548,0x68033818209904381c40c2051), (639,0x680304160099048822010a010), (652,0x1f20e806803301920c2060826411808804281e00c2051), (656,0xf907803a01b00c103f01e00e0036), (694,0x13406e035016807c03a01740b404c01f80f0070035014809003c019), (722,0x9a02d00e804101c00d4052014), (839,0x13407e83e41e00e806c0304168099038010406a019), (840,0x28008003f81bc0be04101e00e0060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x140f031180c3c273602c1012384f7400ce04f503b881c0c0d4a06e5035184ea40f0e0cf704bf8220c14ea0645098981f5c0f3a0d7b001782a640a2e062b0227808f404760793031a806a4163e02bb03d2819e60c820b4a828bc1dc40e0606a50372825fc18da043503d2810241a4a0792827ac03bc0c8606370a078188c061e139b012384f7400ce08f5027a8145c08c20941089d82d640f42070b037481ab40f72067903bc825fa0cf30ffb000480b04048e0b9f075683d6c1732131303eb800bc0f520a9905c2806a425710517847a8240c0df2076703c5824fc2276059f06bc811d40f0213fd095e81e3209eb0903024c813d413da078b049f844ec0b3e052d023a8397a09eb0903018c80c6c1d5a0ec1049f83f7a05bb00f307fd80024120603b90306820ac0c6e140f0311803bc061e139b007e84f7400ce083d007c813f405ba031901a880d7c06360f4504fa83a641d8202d3047a8118412820eab075f8143c16b203e9076e810e401b6090d049983bec174a04f5077140b7601fa006709ee803bc061e082b041e803e401d60ffb00048240c0772060d013b818dc281e062309cd80b7c0582008b012380c5409320339074d827d40b1602dd0043817740c8a08f504f681a640dba0697073983a1c0cf2088305398267c2236006b028b814cc171a072c833cc1d54061e0bc9019e81e041b8e017d058f84af40f0a055303c6419160c6e140f0311803bc061e0247003381a940dca078705cf82e6c07d20f930747818ac144e061583c982c7c0f4902dd81dc818341206033904fa8126401d60647041e83fec0c86062309ee8205c100a080101cd828e40a2e0533015d80b740c8206450175818540d4a06a309d4833520c530b9f053a418561d3609ed03c68164c1de9058b8a078126401fa006709ee803bc061e083d007c803ac04ee0637031184e6c01160247067380344019600d302d3827b40b160699036e81a5c1ce6078d0396817741d0e0fe5004382f34089105a7824c83a6c18fa070103b781e1c0f7e0f9309b782e520b1708f504f681e340e5a05930278413f603160c3e8278c13f41c7d0315807e8019c27ba00ef0187820ac107a00f9032383fec001202770321806fc01160a1b016981e7404de08f509898021c0bba0315030a8339c1f9207a3086083f92062b139b00778190c061e02c109ee80ee401fa00670415820f401f206a1037081bf40ed60647013781f0c11060ffb00048022c04ee1313004380c54057605dd03ce803ac0c6e140f012381d64067a0c0106e3813c40f4600db0398839ac0f1e051f80be84af209e308f5048180ee40b2613bd057981544069e091f0464828e2062b05dd007581904016a0b6503ac40b4e01fa006709ee803bc061e083d007c8191c04ee0643031b84e6c05be02c100458091c04fe01f7064c80aec13c609b501778205c10b6084b0322820cc10d60087016981ff4156d026f848180ee40c1a140f016f81a840dfa06e103b58471c133e0cf7031f846f201e700ef0187809dc0c8606370a078188c273602df01608091c27ba0067056981ae401e606bd01dc8240c04de110d02a78267c0c7e02b508d380984062a0647072c8389c0d91026f807981af401de030f013b81ae4104e11690a078188c15a606c3031b84e6c02b200fd004580164048e13dd003381f0c000e0ac3028c8469c04c2117d018a820f401f2026f002981f24005e07cb03648126413da0bc9073983dfc09cb0173036340c56163611690361845f4120606b7036081ad419de07bf06a18298c22760475022b84ff40d8e12bd0746409be007e00ef0187809dc0d7213dd00458209c0f860519013082c6c22d206c308be84c4c000e008702ee8503c234e0ac3007981af4077206b7031182b4c0c8602c10075802cc0d7e03a706008190404de062b089d82e6422021181036580f8c195e0f908137c03bc061e0277035c80984163611690361845f4281e11a7007981af4120603b9035b8188c15a6063709cd8091c00ce023b0319809bc2276110108c080f8c1be610928137c45a40d86117d035b81b040d6a0cef03df8350c061e0461022b839cc0d8e0c3d095e8298c28020e8c8079c1adc0d8606c1035a845a419de07bf06a1803bc061e0277035c8209c0c6e140f09cd8029c0116024709ee8019c0c1a00f303e18001c005a051909cc80984062a117c8079c03f400ce13dd007780c3c04ee06b90413820e401f2060d035b81b0c0d8206b508b4833bc0f7e0d43033c8503c0c460ad3031b84e6c014e02c100458091c221a026f08be82c6c01e611a7018a800cc006206c9024c827b407e60bcd0217839cc20ce0475061e82d5c0d8e023b05318087c0c660aff04828167c1d1a057d029482c5418e1031583ff820e4061e10a508108298c120a093f089d8167c20b204750729403ce0ffe060d041c8209c04ee064309ee803ca04ef064302f48427a04df082d0306820e40cf206c1035a8190c27ba06b903ff8098401e70081004280ad4056e132d0023809dc016a0e8100528181c232d00ef8a07803f4011613dd0033801b40c4600ef0251803cc0c56026d013782b3409d204f102778137c09ca138b0216821dc0f86051f018a806540312017b027f81b140d82067903638153c173e08a1041c834ac01f2091f042881ae4107200a7004584f741cda139903ff8000c008e00850740802940c0e082f0056844a209ff08f3027f4153e0d8a0b9f035e4147e0116006d00798503c0c4600ef0136809bc09d204f102778128c0c560acd09c5810b410e6087509ee84d9c22fa06a309d4834f4182e0c2903ff81cd40e9208e70617841d420a9042d8182821ec085a1367035184ea41a7a04498400829d2085b087b043f818ac27ba01950224810b40a3208f3081f83e520a33110d035c84c4c000e00808216c0dbc06d2036d035a81b040cf2110d035c84f3426260da48182c0c141d31026f8a07801b40c4600ef0079809b40c5604a3074d810bc0862042d028c809bc212e0685036a81bb41105051981f6822140a31) (ReplayFast.packedGroup 3 0xf8e061e11eb003384e6c04760645047a818cc16ae063504818188c058203e3023e812641792048d03d481e4427fa0ac48246c062c1a4a0b7103cb84ff40f31047d83d081e6c27fa0bda81f1c240c0c1a0643031184f7409260631020782d2c08660641015d818fc07c607a1049f8495207c70b4b020780cfc0926048d04a7823d4120603b9019c83fa408fa03f104c380e6c06d203e301b68238418e208af057d824c4072a0b3c8322c18cc120603b9030681dc40e0606a5037281ec40f3a097f0786812640672052d074c8261c0736048704708321c0c5a0955048983ec4231a03e307f4413d61ff6000900778190c0c6e))
def a2 : List (Nat × Nat) := [(119,0x22209903c0184082019), (121,0x8883041320900308104032010), (311,0x4441f80d406082d413206102a0104032004), (315,0x30415209904001e4082019), (361,0x2220c104c81f40cc064030815408404101800a4032008), (366,0x111074030416a09904801f40e00660320184082019), (386,0x78030413208804302100c2051), (394,0x4441d00d406082d413208803e81c00cc0640308104032011), (497,0x5802220e807003241840c105a8288132092045022010e07c03c81c00c20500268104032011), (534,0x128078030415009904402100d00610288104060019), (548,0xaa808a04200a404a00a), (582,0xb003c41d00e006703081780b5058028810007c03c81c00c205802b8134040011), (626,0x19c090030814409a010), (632,0x2000ff07883a017c0b005782980e002e), (634,0x8883a01820b504c81f00e00610260104032011), (638,0x38012007d03c81840b004d0180080022008), (639,0x340182099048822010a010), (651,0x16007803a01c00d0066832418809904382000f20700308120040011), (652,0x2500a804c824010806801c00c0032010), (655,0x16007001fc0c20580278104040011), (679,0x6482641200880428130068010), (709,0x11107403541820a204c82200fa070030813008203701800a4032008), (723,0x5801e00e807003541920a204c822010007d03801840b004c02400e804001e), (778,0x5801e00e006b033810007903801840a0020), (788,0x554066832416a0990450220014004), (802,0xf0064830416a09903e01c00c205d02a0134082019), (828,0x1bc0d7064830413208703b8158082019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d090d81d7204bb00ef016084f74061e139b03218027c056a00f30415809dc0c6e140f00458091c00ce064706f58100c23de1207000480204100a0801012e80ee412060a39019c809ba04bb107f03a081bc40d1a06d90345850740e86097f0101c468414e9009f8079803bc05ba03e301018481c04b6009e8101c4f740582139b0a07803bc061e06230321818e400ce0247031b8100c0406062b00ca805f405a60277002c8322c10aa009f074481a140d06130505cd83444237e040d064c4027e27ba02c109cd8503c01de030f03118190c0c7200670123818dc0806020303158065402fa02d304158002404ba009e8169c1be40ece078703a181a640dba078104bf8322c17960bc500cec1e14052a078c804fc03f400ce13dd007780c3c107a00f90323809dc0c8606370a078188c273602df00e88029c0582008b0123815b405a607ff05e080a0419160ab902c58021c008200290320815c40c0e00ad043681774225202a5004f8067403e20e8509bd81fec01b202a308a2818c40faa01cd0316844aa03e301f1011f8212c136902d38a078188c0e8206f1034681b640e7e074504bf80b4c2519056d841e8033c105e058b03a481d3c0e8a0489847a8396a04070067012384e6c01de06370201803f427ba030f0415820f401f20647031c809dc281e0623016f8029c1a1e023d011d827ec0ff6020302b68002404c2048904178162c0e8206f103a481a340db2074302b781d1a0b1707ff051441226281e0623007780c3c0c6e00670123827ec0ae213dd005380b7c04ee083d0323803f401f2139b0687808f40ff6023b0101815b40c8602c10742812240df2076703a1841f40d3206dd04bf81ffc05020c8b02c58028c0c0e05378436844a20913006709cd8091c0c6e00ef0187808ec0c66023d03fd827ec0c8e06430a078188c058213dd034f81a9c07d2106502d380c6406a2031b024281224211e0e99031f8252c08c20941029b83be4216105a784f681c0c0b4d06a7883f81e74057608f502308250405de0694834fc12640926079d03cd823d408c20941095d81a5616b207a282b8c19fc0cfa0899034a81a8c0d2e069f02b7c25fc0a5d056d89038319c0502082f041983a840145040380c5830f207c702dd031c803cc105600ef0187809dc0c6e140f031184e6c01fa024709ee8019c07c6063d00ca8494404c20d0f011e808ec10720e89034281a0c260a00f9068881fec0806062703ed847ac10c201ff08df8319c09320831076382ac407e61313053a4100e01de030f013b81c8c120a006709cd8091c0c6e023b031981bb40e2a06d503428503c0c460e89011e8190c0582005909ee81c5c128a040d02018113c0e320b1f095e81c74261e049302c4835c40afa040f02b8815bc110608a10819410360dda0715036a81a141d120b9b0636846fc0e3a0283001880aec038e005281f1c0b740c7200f30415803bc061e02770a078188c014e03e3020681a9c0ada074d03d881e2c0e1606e903568118412fe0b9b036081e820adb140f007780c3c04ee06a701f18188c014e00fd09ee8019c0ada0703035281b940f0e074904bf820e40ffe00f9035a82e6c0f3a06c18018843ba0d6b0749041c8251418fa07bf03b781c040e060905031b803bc061e140f09cd8029c048e13dd0033818ac089e0d0f011e808ec0f2607fb031984af427ce07b30354c162420b1056d84828503c01de030f013b81a9c07c6063709cd8029c01fa024709ee8019c11ea093f089d8167c08ea0461022b831c41a1e023d011d81be40e8607810319820e40ffe1059095e808840af2057d007c81e340ada0529058a41a9e26ce07170391813d608c2113a8206c18e405ba03e30079820ac01de030f013b818dc281e139b007e8091c27ba006700c5847ac1a1e023b00ff81034240e13670376846fc0e460839047a824fc0b3e0905007c83ec4157e0c710783814a4162a130e8206c019c27360247031b803bc061e00f300c5808ec03fe0633068782d5c23d60639016e80f8c1056140f0053803f427ba040d03a68460414c607a1038581ba40eee0709035681aac107207ff07438350c093200f903df81fec283213e7041780a1c184200a48206c03bc04b6006709cd8091c0c6e030f00798062c0476063308f580b740c72140f0482813d40f3a0747049f844ec0b3e1059022b8103209eb00ef012d803cc001207db00c58189c0c7202dd01f1818dc281e0623013a8126409ea1273038181a940dca06a309d481ffc12fe0ec7030f80fcc18660a74827ac241400ce139b0123818dc01de030f00c5808ec07c6140f047a824fc2276059f07d882afc08ae0c71031f814a4081a06f103a282c54257d040d89cd803bc0c86030f016084f740576064100048019c048e063700c5808ec03fe0d0f05ab820ac04ee00a7007e8022c107207ff007c8021c014607fb0177802d40c0e082f0436844a4054a0e850151834940d3503e3807780c3c04ee0643031b8503c273600a7012384f7400ce0917038a81dc40ef207410482824fc2276059f041c81ffc08ea0461011d81d9c0c6613ed00fa8422c14760499084640b760c7200f3031b803bc061e140f09cd8091c00ce0ffb01308096c04ba02dd027a8062c23d6023b031980f8c0ed60779024c814b4214d03e3830680ee412060247031b813d4031600ef0187847ac0d02140f003384e6c0476064501f1810340632031b075641a06117a08c105da81bf2091b0e9b024c81daa07c7140f027a8091c0c6e018b007780c3c23d6006709cd808ec0c8a040d035680f8a081b08f5011d8240c127e113b02cf84ff41f6204570296811f207c70067012384e6c281e00ef0311818dc0c1a04f500c580c3c23d6023b0322810340dd203e307564103611ea018b048180ee4061e099f019a8231c073a094d034081e84093203f30299810cc081a1067024681ea2081b08f5099081e5c257a040d03dc8247c0d43059309de41a0611ea0903089d83c3427fa0457023ec4f4c0f4503e38a07813d4048e063700c580f8c01dd) (ReplayFast.packedGroup 2 0x2b70320803cc10560277007e8022c00ce000904e88256c17a600f9005a809bc25ae1237093581d340e92140d0482823d40b3e0347051e409be27ba02c1007780c3c0c86139b004f80adc0116027700798002412b600fd0033820ac17a600f9005a803ac0102080104028274404ba0641015a818fc0772090304cf80e6c1eb6034501a88502c281a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11bf016e84d9c032a023d011d84c2c05de0633057284c3a05bb07230482824fc0b3e13df06b4837d40e2e02d380c5808ea04df025d09ee80b0401de030f032184e6c013e) (ReplayFast.packedGroup 0 0x9f8033803cc1056009f015a80adc0c7e025d01378481c0e46083907ea8241401f2))))
def a3 : List (Nat × Nat) := [(79,0x2f01700b005002220f8070030415009904802000f206102c0104070019), (206,0x1fc0d606601e40ee04c), (248,0x5f02c00fc07002000fa074030816c0b0020), (257,0x55406a83341480990450220014004), (361,0x16007002000c205c02c0134040011), (513,0x16007001f40f206102c0134040011), (574,0x5801fc0e006a03380c205802a0140082020), (580,0x1fe0f10678334182070), (582,0x3a01920c304c82200a8048), (634,0x3f41e20e80668324182070), (667,0x2640b203b80e806c033), (709,0x13405a01f40f203c01c00d4064029), (832,0x1780b805a828c0a8034), (842,0xf107603a01a80d005801f80e0054), (848,0x3fc1e20eb0740304160070), (852,0xff07e83b01b80c105e01e40ea035), (864,0x9a02d00f205502080d4052019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49902498127c16ae056d090b825cc16b2018b00b982cdc0af60b71037181bfc1f4e079082bdc1c3c0dd6115b03cc415b60f36021905b881e3c249e07a2816bc0b4c054a140f023980c74013e00ef018784e6c01fa02c100458091c00ce02d7086f82d740932049f08a881daa05af08f7023980c7427ba09c70274813b409d602b5015b81c541bfe08270653803d424921297040982f4c010a00090005802d4065e0acd03a98237c06aa0d408169c503c08e6031d004584f7406b602d704078204c1072120701698437c159a000b0a1840b4e06b2034f016b82084107209f5015284a6c26be120704098203c27360247007780c3c00ce037105ab803f427ba009f04e38503c0582008b0169813a409da04dd0a1880ad4056e000706ff80bbc1eee099f086c40b4e05ae0839094d8481c106e083b04098206c1042080f09cd8091c01de030f003380dc416ae035b01a380d3c06b202a5047b8503c08e600fd09ee8027c138e02c10045809d405a605f9033a8098403120273030d80adc010a123d0178819cc0bc200b502c38371c0ec502d384fa84a6c240e093f047b811cc063a030f05ac8143c16de02d302b68231c16da057181ce815be1272118482b6c0c3c16ae07fb02b681dec14ca070d076e8350c0f7e119b0a1784554042601830855810c20adb030f05ab82dc405de00db039980adc0d120bab013182e62085b00db03b140b4e127e08f70287827d42536135f04c881454133a099f04c380e5c12a610c502bd8370c1bea02d2816bc4e6c048e00ef01878019c06e20b5701ad80a94281e0473018e803f427ba009f04e380b04275600f502068437c05ad040d8413813a422f204eb015b82d3405de0f75039240b5e01de030f004f8019c27ba00fd007a82094104e13ab01ac80a94127e08f70a0780c74138e02d7043a81b5427e606d6816bc503c08e60067007e84f74013e13ab047b82d6401de030f050780d6401ea082707c180c74166e082501b88271c05ae0b4d059f84b440e5102d78033803f427ba009f09d58503c08e608f7028782d640a1a031d007780c3c141e0b37007a8209c2736024708a584fac0e32053d039240a96281e0473018e8027c01de030f00ac803f427ba006703bc81ab40e1606e9016b80a9406b2037101f1803d4104e0825039181ce409d609dc81f1c03f401de030f09ee8019c013e09c709cd8091c16ae07fb05318350c0f7e077908c081ba41d0e06ab038481ddc0e1606ad0a078022c101e0813041c820ec106e056b09038506422aa0213060b8060c0f2e07a90a1882f2a05af00fd007780c3c27ba0067004f8271c2736024705078062c0b9e083b041b85062054b0a6306a181efc0e120777037481c2c0ef211810356823dc138e032f092f831741f4e07e3039c81e5c104a00d9007a8206c01e7115702b54027e01de030f0a0784e6c01fa024709ee8019c0c460637013b8027c063a05c3047980dbc1b7210050079818e4054a063d0239844ec160a0b5d02c980f8c081a0173016b81c2c0dd20b1903cb40b5e00ce024709cd8503c01de030f0311818dc013e031d02e180dbc11e60db90802803cc0c7202a50239818f422760b5d01f184f7401fa027705828164c081a0157016f820f41bd208650151818fc05ad040d83c581c5c0df206dd041e8209c18ba0bb1007c40f8e047603e303c581be40dba0e730948841f207c70c3d058e846040e1606e9094881e82054b00f3031c8503c013e031d02e1823cc06de100506dc803bc061e0277031b8188c273600fd012384f7400ce025d05ab80a9405ba0d0f011d82c7403fe048d01f1820b404c20967090381b540e460b19041c824140e3200f9095e80884261e0c6702c482bcc0196071281f1c503c0c4600f3031c8027c063a00ef0187809dc0b86036f0479836e404ba0067031b8091c05ba0b1d024684e6c047601ff068780a9416ae1005007e84f740f621367038181b940ede0c7d032281c040f3a0905041382c640f7e1389082481e4c10721051095e8088401f20d9b03d98032c0b120af303ae40b7606de08f302e1818ac26aa030500c4805cc1652098a8152c03bc061e02770a078027c063a05c301b7823cc1b7200f3012e818dc273602df01238019c0c8e0de9061e8389c031201730903818ac26aa030503ce81e4c08120d54812ec1e1c04c207168079c503c013e031d02e180dbc11e60db9007780c3c04ee0643031b84e6c0582008b0123809d427ba0067015a818fc01e60deb090384a5c0546082701dc8240c133e0a2f02168378c187a07868079c03bc058213dd018784e6c0c8602b5031f8503c013e031d02e1823cc06de100506dc809dc01e60827012e80a94054602dd03c381a5c1ce6121b0a0d8305a05bb140f004f803bc058213dd018784e6c0c8602b5031f80974054600670123818dc054a023b01b784a5c01e60827013a82c741b8206448151c0dbc252e090301dc8267c063a05c30479840141b72062302398284c0546098a8152c027c06de140f012e84a5c120603b9007780b0427ba030f09cd8190c056a063f04cf803cc104e031d02e1823cc200a0db9013b8188c0116062b02168262c065e02a3846f826741fea11d501aa80ce411820acd044182244086e061f07bd4097601e6082709ee80b0401de030f032184e6c056e0641015a8219c281e009f018e8170c11e6036f0802836e404ee06370053803f4011602470033820e40c1a132d04e881ffc01f20007002380294010a10ed0303820bc015a1129042c82d5c054a07fb017780a8c04320213012e808ec0c56018909aa834f421b20f5b0137c24140b3e0b3b057981d5a04bb031d0802807fc27da0e85033f819f41632069a8079c4f74058200ef01878190c273602b7032080ad40c7e140f004f80c740b8608f301b7840141b720277031b8091c00ce1207036a81c540dda0723038b83f541632090505ab846fc0e32063500b982e24163e12bd031981c74261e0b4b072482b92013f00ef0187809dc0c86063709cd803f405820247013a84f74013d) (ReplayFast.packedGroup 2 0x30f00338503c054a059f05ab80b5c05a60473007e84f74013e09c7006d8087c0b12059282cfc199417850593818e81bec0e5e06df034e831740b92018b02e7847ac16e2078f099181e420b13031d02c4819540cca05d305e582dc41492073282c4c24fc11ee0473018e82f44178e0b71037782b240e66115b02e482f2a0adb093f047b811cc063a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x70d0358829941a8607bf02c982fb418ba12af02bd83fb40e760a15010a8209424da05a780ff8466a0b27006704e382d5c0ff60a0f00c58343c0ad5058989cd8091c01de) (ReplayFast.packedGroup 0 0x85611ee0473038781bac0ef6))))
def a4 : List (Nat × Nat) := [(79,0x2220c104c8184082019), (121,0x1bb82980cc06102880d8061027813408404101e808803c00c), (266,0x5802800fe07883a01c00d806483081800a0048822010007e030817c0b004d02080e003c019), (302,0x1e00cc05401e40d204c), (311,0x3fc1fa0f106803041600a004c81c009c036), (337,0xf407883241820990488104068019), (338,0x2220fc078826412207c0308134082019), (361,0x2220f1050826412207c0308134082019), (363,0x2220f1061826412207c0308134082019), (366,0x1e00c104c82441100610288134082019), (497,0x8883f01e20e004c82200f8061026810407a019), (518,0x2f00fd07883a419208003c81c00be05802080fc070031), (534,0x1fc0b602080fc06c02f), (694,0x16007e83c41d00d9064830814009904882000f206102c0134040019), (695,0x7782cc15c0ab), (696,0xef05e02e016a0ae0558290128034), (701,0x1fc0d006102c014009104401f809c010), (708,0x4441e20e804c82440fe07c0308134082019), (713,0x6ee0b005001c00c2060028810006102c013408404101c0088032011), (719,0xfd07883a01c20c904c82440c2019), (723,0x1bb81840a203081740b404d02100e804401e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20503c581de40d5a1181037481c8c0e7209d9092f813ac27d10205841383fec240e082b04088203401ce00ef01878503c05be00a709ee82ae426820c55001680814042a031f013981b140f0611df0879409ce281e00e704158209c1ff6080d09038029c27ba0ab9007780c3c05be0811062a80814042a04eb04128207c101e0157004f803f408c2094105ac81434224205110133408560d720717072a81c6a02af00e7004f803bc061e140f09cd8029c01fa02c109ee8019c093e066903298055c10720dd103088283c101a081f04138209415a60215013982ae4144a11c109f1827b40e2d027383c581b441f0a0722810ac13b409d60deb0391406260b22095d071581cb202af140f0329811b4093e00e7004f803bc061e00fd004584f7400ce120704138351c01ea078b03bc81ab42302070b037481aac0e9a0813040c833dc12fe0e87075683d6c182e1431021784b641af607a08073c03f401de030f09ee8019c013e09c70a0780564011600a3010a8039c0ef206d10356846040e1606e90355820ac141e018b04bf83a1c1ba20813041d820dc07c60d11090381994093e046d0329819742862042f032482d8403de13f1006c8037c02a3073905e781ee201cf00a3010a803f401de030f09ee8019c013e09c70a0784e6c02b202c10045824fc01ce06650236818640cba10c700ab809cc02a2082b0507837441036081309038002428620bd10475806240d5e141f06b384c640f46020f8813845da031300e702ce81994281e046d09ee8022c01de030f007e8019c013e0151041583744240e0a0f0409800242862099b092480b04273600a3010a8271c0c3201570139819740ca6049f049f8056405ae064905b08083c03ea0fb106ff8062205af04f7050f810bc0872035101ae80c6c121a09f507ff84d7c16a5015189ee80b042736140f007780c3c014602150073803f400ce009f04e38186402ae027303328431c0cba059d0329811b4093e093f00ac81b0c0d6606b7033d81b4c15a606b907a98209c194e06bb007a81af41c32081b040c831840d7e06c901d8807d4204a0151088680454066a11110752830dc1689027383328062c02e606d303638310421920667015f4055e01ce06650a078431c0b3a00ef0334824fc01460215007e80c3c27ba0067004f8271c273602c101238036c02ae02b7015a80bbc1bfe0273061380b5c048602f180c58139205af01ef00ff83ec41e0e029384138492204e70067035d82d340e22018b06ee4055e01ce066d007e803bc061e13dd00338027c138e00db032e81674281e065302368127c0cca093f00518085402b2066305e88207c11d60dd1035d81cac15920689037782ebc0316097f0630810bc23820649090c4039e127e00a3010a803f401de030f09ee8019c013e09c70a0784e6c0582008b0123809d416ae00e7006d8033c01aa02ef010f82dc405e20157015f80b5c056e027305e381b1c10560a0f00c58374424920813041d80a4a04e700fd007780c3c27ba0067004f8271c01b600a3010a8503c0d7606ef04158062c04e6026309f040b5e0cb602d70377809ca05af0597049f823ac178e050d036381d5c0f22047508f580edc0a92129503c740afe09d20a088149c2d5c042e0b71010f80bbc0ff6093f011d82c741bea0529016b80adc057e0597014983ec205af1207049f8098c09da025b013982f1c0ed2069d03c781d5c0d3606df03a2837bc1f9e0e83044181f140d8e037d000484514010d0273839582b240d12072f0399825fc179501578187809ca01cf00fd007780c3c27ba0067004f8271c2736024705ab81fec127e00a3010a8503c058200e706fa807bc03ea050b00ab80b5c105a052b02064055e27ba00fd007780c3c013e00a3010a8019c138e07fb00f78142c1bea093f04128055c0a57124907054142e0da602a5050740b5e127e0f53035d80b5c1056124905724103627ba082d06b780b4c240d02d7835d81cc41056052d06e881c9a02af01f500ab807bc1bea00fd007780c3c27ba0067004f8271c0ff6093f00518503c273602c100458091c104a0e19006e803d41ba21249090381034054a0587075b82b94197e02d30294803b40a1602d7095980aea01db091d007681d020a5308bd056b81bf20a17093f057280b5c0e8e073d029483b84162a0c12816bc24fc15ca052d0a0081d6205a70675050640a960efa070f03bd81c3414ca0e7902b540626127e05870572832fc13360937027b803b40e8206f1057381d1a01db051d0296814ac0ed606fd076d4039e16ae0b89011d811d403160189036181adc0da606c702c383adc1ea604fb035d8266c01ba04dd027184fba014700fd007780c3c27ba0067004f8271c273602df005380b04048e083d06a3807f410ca080d041382094240e0ffb0140837a418e600a3033b818740cd608330305821bc19160b570175802bc0ff600e70076844a2042b08f70a07811cc063a00fd007780c3c27ba0067004f8271c273602c1012380a94127e02d3016b8085409d204ed015a80adc1bfe056d02858036c05de0b570332816740b9e09f104df83fdc1f620b3704c5822740486017309fd8162410fa0323056e4162621a20b388285c4f7401fa00ef01878027c281e031d023980b4c0ada02a5016084e6c042a04e9027680ad41bfe02d7049f8022c048e0067028581994093e065302ce819740b9e09bf07fb815e4131608df0257816240f460b81076e4162609d604e3026e824fc11ee0473018782edc1eee0b4d04608374423aa12568285c0c3c08e6056d0274813b4056a0dff02718137411ee006705ab810341712023b00c5806240af60b3b037d83dda081b030f0274813b4056a0dff0275824fc00ce09c706fa83ec415ca050b035781ac4283e0725020683b0c1b49056d84108283c170d0215816b80b4c054a093f047b8503c08e6031d004f803bc061e139b007e8091c04ea13dd0033815b40b3e0589010a8161c16b2123d0139c20b4031208610139835bc0ba7026109034085600ce09c705ab81fec0429) (ReplayFast.packedGroup 3 0x1f1c3c2c1c3200db006e8371c040a055103d140bbe01de030f004f8019c27ba00fd007a820641026124906e88351c138e140f09cd80b0400b2024706bd800bc143e043506238014c06c2035501a68127c08220409005984d7c040a075b0139c34940ead020586de8371c18020ee102ac80aec1bfe0f7680abc039c01fa00ef018784f7400ce009f04e38503c2736008b01238055c040a0d47007a837440f1607790356846040e1606e9035581d3410260819041d820dc240e0cf702308250412fe0e870a0c83ab41eb60c170a18809cc1b4a026305cd81e841af60a1f021a80d6c0812125f016bc05f40f2d02738756823c419920f9705ac847a4167d020580738503c103e082b04138209412be))
def a5 : List (Nat × Nat) := [(81,0x44413207d0308134082019), (115,0x4441e20990308134082019), (118,0x7f83f41f60f506181d00a8034), (168,0xfc07883a01c20d003f01f00e002e), (171,0x8883f01e20990380184082019), (196,0xff07883a01c20d005801c009802e), (258,0x5e01fa0f807883981c80d606102f01700b705a829814409604001f00f205802080fc070036), (263,0xaa814c06601b00c20550280134014006), (266,0x7883701920a802a0130050010), (313,0x5801c00ce05b02000f206102b80d8040011), (329,0xa003f417a08002080e0052020), (338,0x1fc07e02d010407a01e), (351,0x17807883a419208003c81d80b0038), (361,0x5e01e209904001e40e807102c00e0052019), (363,0x1f80ce03e01840a2011), (375,0x8883f41e20e806b03401840b5053028813208804382100c2055024010406002700c8044010005), (376,0xce04801840a204d), (497,0x1780a003f41f00f106b03501a00cd06483181840c005e02e016e0b5053028812c08804001f00f205802a012008203f01c00bc040019), (518,0x1780a003c418009904001e40e807102c0104040019), (660,0x1fa0bc05182640a8034), (661,0x14007f83f41d80dc04001f00f207502080e0060020), (694,0x5001a00c005e82801220880400104070019), (745,0x9903c81c40d2034)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54f092881b1c1106110d028c83e1c000e05ff06bd80ad41b020355077f40026240e129b07c682cdc1b720b9f045980d3c06d600090005c17fc1c620a108004c0204010a000700488436c064e032b05d54000e01fa00ef018784f7400ce009f04e38503c273602c100458039c0016082d033a84eac25be061b06b784b6c081a082104098481c0ce205f9013080adc0102008503398000c000e000d000481784016a116d087682e7c1eb6110d047b836e412e2035901a780d1c06d6098706e38229c1f8d000b8073803bc061e140f09cd80b04048e006700ab824fc0016081f04158209c104a1207010282e2c042e04ed027583f540d7213f7010a80c74113e09c1018fc37d41711021780738055c127e000b04158503c103e082704128081408c20351007e803bc061e13dd00338027c138e031f010b40d461de6089f036140c7e10ea087d036a81b5c218a031f018cc0ed405df037704f74085e02ae093f00058207c281e00e704158209c104a020502308143416b2050f05e88019c048e139b007780c3c01fa13dd004f8271c05de0b8b04af825fc27f20b8906fa80c642376021705a040c66104e082b039280854019e00df00fc807b418cd02178413820ac103e11bb09f58428a040b0699038b81d9c0dba06c50396813ac08e60b0d09f58143a001701570073803f401de030f09ee8019c013e09c70a0784e6c0116024706a3803d41ba21249040982064240e000b034c81be40ece06dd034b839cc0e860e87060b850c40632075501d88081408ea046d022b808f4042e032187f081e02042f13ff09fe408160d2e1207034c81b741ce60e87060b81d0c042e0204818cc019c1a3a0e1903c683d4c0e59021781aa80ce4066a0783087983b04248e0d7b050f408160e860767037c8081411aa08eb01cd82ec40b0e0b6704cd408160e86135f03b381be4127e0b59028781e34176200d504c881d540a2a0bac8005c03bc061e00fd00338027c1ba2120709ee803d41026015709248351c127e00e704e38503c273602c1004581184001604e902768137409c604eb015f850c4056a0085005a8000c000e000d000484a741bfe116d05cf8443411ee089f07c6836e412e20ef3045980d64069e036b04c38229c174a0d8d07e34002e281e0461007780c3c01fa0067004f83744240e13dd007a8204c02ae124900738271c2736008b012380bbc0016031f01a880d7c06ba032104fa80204063202630485824340871000b80338091c2736140f007780c3c01fa13dd004f8271c01ce015701778118424920dd1049f80b0400160f5305ac8139411b208d5010283bcc173e0431043f822fc118206ef08ea8386401ba0dff028e82d24057603b107814002e281e0461007780c3c01fa0067004f8374402ae093f09ee8271c27360247000584e240e9e0baf047582f1c17a2051f03a24002e281e0461007780c3c01fa0067004f83744240e0157049f8039c0582000b05ae8437c1de6065b08a980d8406aa0dff04ce4002e281e0b9f09ee80b04273600ef0187803f400ce009f04e38055c1ba2124901238039c05de04f702308002c042e06ea827bc21dc10fe08bd045f823040dee070f03788475401c600d506ff81474169202bb01d8845d4075904e5807780c3c01fa0067004f83744240e000703e18503c08c213dd007a8206410260157049f8039c2736008b01238161c16b2099b095b8236411e204fb00408098c173604f7021881adc0dfa04e5037d413de240e000703e18091c2712074503a38139602fa0d7b0983410c601ce140f02308055c127e0b59046c83bcc11aa058704cd8019c048e139b007780c3c01fa13dd004f8271c05de124906e88351c00160b670453847520633093f018c80d740636097f088c83ffc042e08d505ac81baa05df0461049f83bb41bea04b505c4808fc0d3a130d05e3839d40d1204fb006d81ac2042f08a704528228c10fa093f00718035415920b49047580ec40756050f09af83c020017140f02308027c27ba00fd00338351c02ae093f007780c3c138e0cf700058220c11e20cc905ac80dec27420b408102c1184127e138903458507414ea03ed04508480c08820df505c4808ec047e074500c884a2c26360b6b03a74002e281e0461007780c3c01fa0067004f83744240e0cf7044180814000e000900058443407c608f706dc80d6c086102058a07833dc110607c50230803bc061e00fd00338027c1ba2120709ee803d4106e083b04098055c24920d47049f8271c273601d101608022c048e0087004081ff410ae0df90131831b4173602ef08e38144406c2035b01aa80d340946049f07c784d7c042e07e703f281a4c26520a77092f813940d360bc703438386401b600dd07e381abc1b8e055101024085e110607c5053a83a1c09ee091b010b8507c0b0e0557857d8266a042f07fd041b820ec01c600db006a8037c228a117f073f83a0c1b8e0841042181db4042e055700e7413de061e04f702c38436401aa020508bf413de127e006704cd8143409ee0b530475815660f5600db039941446281e046105cd833dc238e0c6d044181f1401de030f004f8019c27ba00fd007a820dc1076015709248351c138e139b01608091c0862042f098a822440822089501f580f8c0a1604e503c8813dc0b0e0511087280ec40ead04f784cd813dc16a60df5095c843620a23059702c384394040a0756827bc24fc09ed050b849f81674096a04f785608266a09cb017d069283ea4047a07fb082240f8e269e110c8177c503c08c200ef0187803f400ce009f06e88481c04c60b9b0636833dc110613dd007a820641026015709248351c138e139b017780f8c0862042f09a7835ec0d9103e3823082e6c0582005909ee80d8406b6035501a68128c17da135f0364835ec005e043500298104401660205035f40bbe281e0461007780c3c01fa0067004f83744240e026305cd831b419ee088300ab84f7424920d47049f8271c273602c1012380bbc2382079b069281e3c178e0bc90204828840e620f8b01b080d3407c5) (ReplayFast.packedGroup 3 0x130de300ca82b4c061e026101388065c02f60dcf040c8204c138e140f00458002411b6000b01a8800340cf606b3035b8153c24a206c70441844340a320f8702048001c070a14208006c05ec240e129b0477823a4173e0085004881bbc0e5e0efb06fc80c9c166a034709414002e105a0699083181b740d2e0e73047783a1c1b490009813a820b4000600ef0033803f427ba009f09d58206c1bce0d6f09038378c032a0ad301878098404e2019700bd8373c1032081304108271c281e139b01608022c00120699083181be40dba0697073981d0c1f2a0e8701a78002c1b49000985698481c04c202c100458251406a20009033d81acc0d6e))
def a6 : List (Nat × Nat) := [(1,0x2220f104c8184082019), (4,0xb805002220fd078030013207903881b00c204802080f407003401800a4040019), (375,0x3a01700b705782a4110028), (396,0x3a016e0af0548264110028), (399,0x16007e83801ba080030816009e020), (400,0x1fc0ce06601840be04c), (424,0x1d80d0066830c098010), (497,0x3c419a0c70438210020004), (645,0xfd07883a01cc0e4070834019a0c205e02880f8070), (683,0x2000ff07903c41d00e40680308144070), (684,0x1fc0d6057015808203f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78709ee803d4106e083b04e3831f40f7e070103b780704233600d9039a823a418ba1355023782dd2038306e5038181dc40d4a006704138329c0e920cf703c3825fc0d9a0bb903ce807d416fe03f900f484f7401ea081904098206c104206a309d48305c040a075d01d882b8c04e2073500358021c02b601c1013ac054c037b084d00de409c60f0e06cd040c8206c0d4a0771037281c0c11d20c5d052484d5408de024387bc81e4a040b06cd00338209c01ea0813035184ea40d4a0c1703b881b940e060e19003881cd4010e0c5d05248092c08de115503c940656015e06cd00f48019c010a0827065381d2427ba00f5041b820ec10320813040d8271c18fa07bf038081dc40ede0703010280d640762075d070c8034c01ae073502b5823a4064a019506df40816015e06cd00f48019c27ba00850413803d4106e083b040c8204c10360d4703d88329c0d4613a903528305c138e0c7d03df81dc40e0606e504bf81c040ede0205039a823a4064a0f8d03c38090c16320c5d04f281e4c08de047707bc850bc2336024b00708098623d203928121c1b340e6a0325047481d2418fa07bf03b881a940e0606e504bf81c040ede034f01a384d7c1b1e024308cd8038401a600df03ae81ecc1662037d0574830041c790243836680dac20a20367039a80c9411d2082703b781dc418fa07bf03de8297c14ba0a69038081c0c27ba006700ca847141b060fad03ae40816015e06cd00f48019c010a0827065381d2427ba00f5041b820ec1032081304e3831f40f7e06a5038081dc40ede06e503818386401ba00d903ae815ac067a07ef0102823540486034f0658849f2048706a309d481f1422ee087100f481a94182e0771038181b9412fe117d06f981e74005e01ed010b82a1c1aa201bb01318211c2446023e810bc1a8c275207c508bb81b34021a0113008d81e1c08c60be904c5406ee269a01ba8102c1fbc0eba033d035184ea40f8a1177043881b3410320813040d81a94182e0771038181b9412fe019509ac80ebc0f260395010281e74005e01ed093e836e40f0e011300b983d32040b097f024c80ce41be6136b09a9406560d4613a903e2845dc10e206cd03528305c18fa07bf03b881c0c0dca097f038081dbc1bf2088f004383e340496015b03c38455c235a019503c982f7c0f3900af83668019c010a0827065381d240d4a0771037281c0c118603bb047783014015e0e9901bc80dec0e6a0e1903ae402be00ce008504138329c0e9213dd06a381ec41bde079d01dd844540bda06cd00f4803d4106e083b040c8206c104209c7063e81efc0ee206a5038181b9412fe070103b7833dc16fe089b057181e1c0bd6015700fa82dd404a6025707d98054c037a018d03c98213413b60b2d08cd402160ee206a5038181b9412fe13dd00338481c0e3e0839007a8283c103e0f9905bd81b3413ba07af01ac80d4c1a6e0db9062e83a640f0e046f023b8226c23be0cf303ce8002e022a0b748004c4f7400ce02470160803f4014e139b0a07803bc061e009f04e38000c00120703037281dc40d4a097f00058481c1ff6071f041c83744141e080d040f83e640d9a0cd10057845cc13ba008501ac80d4c1a6e0c5d074c8109c02f7089b0679402be10720771035281c0c0dca097f09d481a8c27ba0c1107ea81e7423be0e99053a80c9406f2002d089c802940f4a00af014d8442c0eb90085836681c7c0ee206a5038181b9412fe09dd01ac80d841a6e0db9062e83a640f0e046f023b846941905000b80018002418fa07bf0a0781dc40d4a07030372825fc0e0213a903b781a8c01fa00ef018784f7400ce009f04e384e6c02b202c100458091c104e0c1706a3803d41ba207b1040d8204c1032083b041b81d240016008500488065402f6015700c58127c2322008700cb81f141aca117703c98409c22ae079d08cd8034c01be075d03d980ec4067a0cdf06f94065e093e074903b781dc418fa07bf03de8297c14ba0a69035281c0c0dca097f038084ea40d460e99053980cd4118e1111003883cbc20a2075d00fa80ec419620ea50121822bc0ff60d0c80cac194c0306142e8048c209c1ba2074909ee803d410260821035184ea40d4a0c1708bd8505c01220d3d015a83a6407760d1704cf405ee0d9a0813041381dc40d4a07030372825fc22fa13a903518055c08de037109118317414e60735003584644010d0157841b820ec18fa07bf03b881a940e0606e504bf81c040ede0b570a1781fec02d6018d02b581e4c04260f668042c002c01de030f004f8019c27ba00fd0413803d4102600030004831f40f7e06a5038081dc40ede06e503818271c281e139b00458091c0ca205ef032e834f416ae059308d381fec0d9a120102b58084c0f49000b80018002401de030f007e8019c013e082706e881d2427ba00f5041b820ec10320813035184ea40d4a0c17063e81efc0e02077108be81dbc0dca070304e38503c273602c100458091c0f0e0cf7074c829d400161169004280244001a05ed005ac098c1cdd00918413837440e9213dd007a8204c0d4613a903528305c138e117b0a0b834f4249a02b702f380eec0bfa00b50835402160332045f0687850b40479000d89d481a8c0d4a0a75074c81dc40e0606e504bf8091c1736079d06bd8287c093e05168005c000c001213a9035181a940dca070303b8803bc061e00fd00338027c104e0dd103a48503c0f0e0cf7053a83a6427ba00f5040c8204c1a8e07b1060b825fc01160247044f8118c00160d3d08d38098c1736079d06bd8287c1b66043501ad8145c161d000b823184ea40d4606a5037281c0c0ee20749067b829d41d320c1704bf817b41bde08ef02dd81e741f1a0db906bd8224406b604368004c000c013e00ef0a07803f40116027509ee8019c105a13ab096f835bc1036081309038379c1bc60dcf0130805ec032a0ad3000481e2c0ef206ad08c081c2c0dd206ab036881d340f2e0e87067b8220c26ba0da48004c09d4105a000300778019c01fa13dd004f84eac10360de706b780024240d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf80f48019c010a0827065381d2427ba00f5040c8204c103606a309d481a94182e09c703b881c0c0dca097f0366802bc032a0e990539833dc16fe0bb9044d81e1c07f2079d00fa8070406e20b7505d18060c031a079300ab8276c049607350102c01ac010d01c183b881a940e0606e504bf81b3400ce0827065381d241772079d05bf80fe419ee) (ReplayFast.packedGroup 1 0x3ce164207f70129803cc0f25000b83a481dc40d4a07030372825fc19ee0c2f078681e1c003e0f0503ce8002c16fd))))
def a7 : List (Nat × Nat) := [(4,0x11104c8184082019), (5,0x8803f41e00c906002e014209904281e40e006102080e00680300100044018008), (6,0x4441e00e8068033419209904202000f2070030812004802000c8044018008), (66,0xa003c01d00c906002641000700308104050019), (72,0xbc05002500f0074832418009904001e40e005802080a4040019), (87,0x14007803a01920c004c82000f20700308104032010), (90,0x9402a00f204901c00c0052005), (121,0x37705841e00e806c03301920c2051024411008703801b00c204d024010808203f01e808801e00c), (189,0x1880c205482881320940490244114085), (203,0xb003f41e00e1064826410c08003801840b005002680fc074034014809c04001c), (221,0xaa80d404501700b005502901100480140060028010006), (222,0x15406a01d00b805b02c0154096044), (258,0x12805400e006002f0148090010007), (267,0x1e00e80648280110087038015408a010), (289,0xf0070033819808003801b00c205b028013404000c), (304,0x12805f02c015e0aa047021c07003001700a4048008), (314,0x1540a6035019807403601700b605802a813408800c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e503b881a940e0609850022800cc009213a9035181f0414ea089b08ef82ee4179a0b69082b81c7c253608dd04028209c1072004700668092c0eba0029008183c5a0053083900148209c0f5a06e503b881a940e06098500258011400920c7d03df81c040ede0ca700b58170c02df0db903c34040e0f5a0317018680c3c1f460103078c8146c2781016b807c8032c285d010383d681dc40e06030d07d183c6409be11fc8066c3974076603b707d1803d2008f071f041381eb4008e00330024834f4010e11a7003881d741cba03b301db83e8c01090095838f8209c0f5a079303b881c0c049e010100b784af4010e07b3003881f5400ea006b03ae81cd407aa03910284814140a020169048f8088c0432054d03d280d0c1351003780b080404049e0771035281c0c0dca097f08be84ea40d4613dd003381f140382009508bb81b3404260793012b800dc0066002d002581f24005e07cb03a481e7417c2078700b9832840f62052d06e282424019a122305c482d5c1afa12bd02628088c0f4a07b305a582b94127609fc8066c1d240f62090902968019c06b2037101cd82e24257a08e1026282b940f650037836681a8c275207c508bb84c4c10e20105007f8093c18fa07bf03b881a940e0606e504bf81c040ede00cd01b580d9c06e20103054881f8c103207dd03ef841440f0e0b97023182f84240201b906b88236c11ae042f03ce81e9402d6041101f58078419320b89002981ec403da01fb001b82b541b3604430644815f40fda053b093e81ebc087e0dff048f814541461010383b881a940e0606e504bf8040c02e6047703c38059607de042e8081c1a8c275207c508bb81dc40d4a07030372825fc1afa01b903d281e1c081e0fb48066c1b340d4613a903e2845dc26260871012781dc40d4a07030372825fc22fa0b11091182f9c04e100958033807040202021303c98095c0536082703b881a940e0606e504bf8293c0d9a06a309d481f1422ee131304388040c01fe024f063e81efc0e02076f09ee80d8406b60355024c8124c22ca049f03ce81e941712002f010b82d4403ee01f9010c835f403da01fb053c8014c1522078703d8811ac006e07e3040e8202c10320db904a281104170e0c5d04c58466c226a044304668235414f6041b039a80c8c065207ed053e80334115e0a81004a8243c14a20165053f82a0c14ae0a53052a82a12053706cd035184ea40f8a1177098981dc40d4a07030372825fc240e071f001680a6c06c2035b071d40a6e0d9a071f047781a8c275207c508bb821c4049e06a503b881b940e060d7305cb811bc04e3047703c3835f40fbe097303d282a440f3a0cfb05134095e0d4613a903e2845dc26260871008280b1c049e0c7d03df81c040ee2076f038184f7400ce01e70329805dc1afa023d068784af40f4a0221011181ecc0926040f019f82d2c143a055302aa81ebc0eba02b70131804dc240e0ffb001682a4420d207dd08cd4084e0d9a06a309d481f1422ee131303b881a940e0606e504bf81164064e098b01ac80d1c06b60b350590836ac0bbe0213038f828b42419021389ee8209c0bda008680e0c1a8c275207c508bb84c4c10e20771035281c0c0dca097f00048019c10560d1103eb80704212a0cf106ac8007c0f0e0793023283e4c0812079d021a800bc02360a9080e0c07040f5e06a309d481f1422ee07d70352834442626087103b881c0c0dca097f02e48084c0f26045905ef810240f3a04350017817141521021382e781a8c275207c508bb81f5c0d4a0d11041584c4c0202024f03b881c0c0dca097f000484f7400ce0d2500be81e94004a0c4d020780cfc065207350825827140e3e01cf82dc8021a038306a309d481f1422ee07d70352834441056131300808093c0ee207030372825fc001213dd00338128c015e05cf02e482c840f26017d0012831340652073506be81e94081e1139019f8412c23d2071e80dcc1dc40d4a07030372825fc1936120103ce836ec0f4900af841581a940ee213a9037281c0c0d4610950678835641ed207868042c1dc40d4a07030372825fc22fa13a903518002427ba006704e380214104e0c1706a3803d4194e07b1040c81d24015e07af025181474170603bd074c837c40f6600e3006d803540e6a075d019e838140f26019506ac845a2032b073501be81ecc166208e9019282ccc1a46018d81c9803ce11960c1a8057c019c010a0827065381d2427ba00f5040c8204c0d4613a903528305c18fa07bf03b881c0c0dca097f038081dbc001201e90057803cc1d320a73067b830bc0f0e001f0012847c40b9e07cf02c98055e049600868079c03cc015e01e9003380214104e0ca703a484f7401ea0837041d8206410360d4703d881a8c275206a5060b8271c18fa07bf03b881c0c0dca097f038081dbc001207c508bb8055c0f0e0dad00c58173c0b9200250762850bc0fee079d0129815ac17be018388ab81e4a02af06a309d481f1422ee01e9041d82064102606a5060b8209c18fa07bf03b881c0c0dca097f038081dbc00ce0f8f08288055c0b7605cf02e48227c08c60be109008313c0f3a07a5039a800bc1dce01ed00cd8084c0376023f02e28092c04ae0259021a834f40372041301538073a02af06a309d481f1422ee0871040c8204c18fa07bf03b881a940e0606e504bf81c040ede000900338425400460d59000f81fdc0f26046507f1815ac1f260fbf020481e940f3a049f021a8084c005e011b00f682a1c047d00f380578019c27ba00850413803d41032081306a381ec4194e06a309d481a94182e0771038181b9412fe000901ac80d6c00160e99007981e1c02ae109506ac83efc0f25015789d481a8c0d4a0a75074c80d6c0ee207030372825fc065a05cf02e482f84085e0b99059081e7407de07a503c9800bc150e0d248079c019c27ba000900428209c0d4613a903528305c194e0d4703d8803d4103200af01ac8002c1d32035b00f48206c138e0c7d03df81dc40e0606e504bf81c040ede0dad00c58172c0b9e05c90012803cc0b25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7d03df81c040ee2076f0381800bc0f960f5903c383d8c03de064502b58040e01a609c68014c1e740f5a06e503b881a940e06098500258011400660049063e81efc0e0213a903b781a8c005211770539800b40f9207cb07f48481c0e9203b901de80ec4104e0d4703d783e8c0eba07b108ac803d41eb200d3040d81e1c0ad6004780f783d8a0053) (ReplayFast.packedGroup 1 0x3f301db001e806e402e600530124808f41a1e01c1810e815aa03731177053a82ee423450173841c81d24107a07b1040c8206c0f5a))))
def a8 : List (Nat × Nat) := [(20,0x5001e00e006b83241600a004c82440e00540280104032015), (27,0xa083c01d00c904c821c1000700308104032008), (35,0x70033010006c030816c0b0050026811004000c), (66,0x5001e00e806483001320800380184082019), (74,0x14107803901c00d806a83381600aa05402640e005802801040700240100038010007), (87,0x2200f907803a019209904801c00c20410100044018008), (102,0xa003c01c00d706a82dc14009904a02200e004101e00e0060020), (121,0x7f03c01de0c705782ac0dc04f), (129,0xa0030010004101c00dc04001f), (171,0xb082a00700300148098048008), (178,0x7403601a00cd0648220090045), (181,0x37705802800e0061028810006102c014009a04202080f0070037018008804001c), (183,0xf006482c014009104401c0098010), (185,0x2800f0070035419209904001c00b005002080f4070037010006402a005), (193,0x2980f006703300e006c030816c09a00c), (198,0x7f03c01de0c705f02c015e0a604701b809e02e), (202,0x3f81e00be05b825812208804381c009e02e), (220,0xafc55408803541920b504502200a00300100030014004), (224,0x1bb81840a2030817c0b4057021010407a022), (231,0x9402a014e09904880e00600290120064022008), (252,0x37715f8aa814008803c01c00d5064830816a0a204c822811008003801840ae050021010407a03801b80c004402000c8030014008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31d001b805cc0052060d041c82a2c15260a0100438029401d605dd0303802b42272075d01d983512063b07ad018680c3c1f461229078c403360b8606e503b881a940e060985047980dbc1b720787035184ea4000a07c508bb81f7c2626040f04388124c16320793031184d9c182e082702f484f740c5e002f096782d1c0226117b0237818ac150e0fbb0549810cc0f5a0af106018019c177a0973078c80c3c1f460d2d09ec400160b8606e503b881a940e060985047980dbc1b720787058c84ea40d460e990539813fc11361117031580cc40f5a05b5000280334077e031d018683c5c1e321007080680c8e07a21126818ec1eb403c2006702e181b940ee206a503818261409fe062b03c381a8c27521367060b8209c0bd213dd04b9805ac0e920b83048182dfc17b2052703d88187c23c1016b812580924277d00cd83d68019c26ce07af07d1805ac163a00b90126818340d810005837281dc40d4a070304c28170c1d32111703d68019c06de08f3044d80cc40b6a04ff031584ea40d460a73024982c6426ce0c170413817a427ba079d088d82ee4066e0b69082b81d24100a0839000281ebc1f4601e9004a800a4019a0a01000381d72000b077101b7823cc0dca07030352826140b860b1903c984ea40d460a73074c81e7407e606230249800140866012d05dc81d24066e111703d68019c1136033102da84d9c182e0827032180efc1cc20365072e81ecc1e2e10d703ae8403c00e20aa68002c1b940ee206a50381826140f3a0bb903a4820e411360b69040280cdc0b86111703d68019c09fe062b0249823cc06de0db903c381a8c27521367060b8209c27ba117b09cc805ac011a00ab00808190c077e0029006680d940142075d086b818fc00a61009078b80012054f077109b38209c0d4613a903528305c0f5a0221036680dbc163606e503818261404e2077f058c81e4c092602dd0033817a427ba0e99053a84b3c067e040f098981f7c0f3a00810125802ac020202c5001482a2c19f604370153807a40f5e03bf07ae80a6c0e9207b3078b820e4201e00a5050081d740c0e00eb02a480eaa054f040f019f8124c0c6207ad003384f74257a07b3014d81ebc1f4602b70934819e205370631032180efc208603648138c0b7406de0827060b808840c4e05e909ee8079c0c46103b053a806be1cde010b04bd405ae0ee21367041381a8c275206a5060b81eb4044206cd01b782c6c0dca070304c282c640f260493016e8002400ce05e909ee81ebc1f4601e900b581d740766034301b280cdc0066033503ce8464c0e91016b83d68209c18fa07bf035281c040ee213a903b781c0c0d461277012580404035e016b010ec07fc171100b983d781d24120603b9035184ea40d4a1207060b8209c0ee206e50381845ec04c6077f04bf802cc0f0e021d01a380cfc068a10d701a183a6414e6075d04cf830ac00e20d170303845bc129a1187047c823f4017207ad011081b3416360bb9044d82db407ce0aef02bb814e20443000902e1836b20173075d037281dc40d4a070303bf825fc27ba0e1f088b81e4c0b8600630666802f401760f31005c803440f660641039a816541e79021d83a48481c22f607af0131802cc0f0e077f024981b940ee206a50381825fc077206a309d48305c104e117d010e80dcc1e4a036503ce800cc066a0e99053a834642446131303ef8044c00c60a9904e4408760e92120708bd81ebc04c600b303c381dfc092606e503b881a940e06097f01dc81a8c27520c170413845f40f5a0fa300338002402e60e99019a80d9406de01f98678845a202e707ad00048019c0e9200b303c381dfc092606e503b881a940e06097f01dc81a8c27521207060b8209c22fa07c504388103c173211770219818ac262607df030f8084c06de0df301b281e7400660a8704b9402ce0efe0493037281dc40d4a070304bf833dc1ae2040f074c401460c860bdd01ef84a4a000f074900038021c015a00b3073380292000f008d0055835ac00a5000589ee8012c03c2116500f3807a403b6005103ce81ebc272607a5007a803e426ce03bf006a81ecc26f2058f02a08402401560d1b031f82bac0e910001824c81eb40dca0771035281c0c12fe117d09d481a8c101e0813040c820f4107207b1090381d241bde052d000081f0414e6000500038002403f2021303d28103c067e0173009b806bc03d207af01de83d74233e036f0697404de000e07c3012582a1c1a7a0137067d807be234e043280d7c2064101e07ad037281dc40d4a070304bf831f40f7e070103b7808f41a1e056b0069808840ff209c703c98009411e601a781b782c6202e70005035184ea40ee2117d035281b940e06097f04078204c10320839090381d24107a07b106f780004009601728002c1a94275206a303b8845f40dca070304bf8203c10260819041c8481c0e92083d03d8837bc000207c1053980ce40a5a081b0410812640f5a0c7d03df81c040ede000503e381f2c043a021301238022c010e0069039a8069c035e0f5903c3807bc0ad600d304e38341407720c9f047380f7422c501a783b8845f422d207ad011d8069c1eb20ddf03c34000622ee0a7500dc801c41772008b00438000422d10005841c81d240672083d03d8814b41bde1207040c8204c101e049903d681b940ee206a50381825fc22fa13a9035181f040f860a73010e845a40426000501238022c153200870040804dc19f60b2308d38367420ce01ab089c82de40f250257810c81e92035701ab07274087610720749019c820f40f62052d0903820ec1032081b0410812640f5a06e503b881a940e06097f03b7831f40f7e07bd052f8297414d20701010b8271c1a3a00d1006981ecc0e6a056b047480c94043a0363082480cec1126024386c184142043b07ef039a823a40f6207ad035281b9406d60367093e825bc19660d0102838090c0f0d021781b78327a0427116900028007a03f3083903a48481c103207ad037281dc40d4a070304bf831f40f7e070108be84ea40ede06a300048305c03f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e909ee8124c000a07c504388103c22ee131303ef803340f3a0029031b84b7408de117b0717810dc010207b1030f8056c1516123f001980f841fd10029806681e740b8606e503b881a940e060985047980dbc1b720787035184ea4000a07c508bb81f7c2626033f04388124c0c461367060b8209c0bd213dd03d680a9c00ce02dd08bd8289c0c3e) (ReplayFast.packedGroup 1 0x14c1ec415da089100ad810dc0c3e0d39091f81d2407c20df28002c170c0dca0771035281c0c130a08f301b7836e40f0e0b1903c98188c0d4613a909b38305c104e))))
def a9 : List (Nat × Nat) := [(0,0x2800f0070035419209904001c00a004101e80e006e020), (2,0xf006b832418209904881c0082019), (3,0x7802d015007002c00fc07803801b80c00520240100064028008), (20,0x4a41f80f007083601aa0d006703301920c105702a0140099047822010e08403801a009e04d024010406002900c8030010005), (40,0x3e41d00d706082e016e0a604c810406c019), (89,0x7803a01ae0cd05a82640e0048), (92,0x1f00f006b83041320700348104068019), (155,0xb083c01b00d50648318150088038010405202400c8050018005), (181,0xb082a00b005501c00d40600290100064010007), (211,0x6783241840c105802881320920488228110010), (213,0xfd07a03601aa0c404a01840ba045), (215,0x6402a00d0058028013409203801800a4010005), (247,0x6c032418c0c404401a4090029), (252,0x2bf044012006102680c0040008), (265,0x57e08802400a00300148080018005), (267,0x6a83241820b504c8244110018), (270,0x16007002000c2058027813404001d), (272,0xc104c818409a0410180064022008), (289,0xcc00b0057829814409e04e023808203f01b80b804401c), (299,0x1e00d603801840be04f), (312,0x55407803801820b004c8244114088034018409a04902080a403200a), (333,0xff07c83601ae0d5063030414009904b0220082019), (398,0x1e00e807003601aa0c104c82040e0041), (401,0x7f83381820bf057023c10c00e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x985000281e1c185a07ad00f38019c113e032f0235840fc0f260fd302da84d9c0bd213dd005080334077e117b001384af41b0a07b303d88163c200e03d101e382414128a100d06358449c23f6057d04488223c0a7e13248013c4d9c019a117b09ee817a4000208f301b78170c0dca0771035281c0c130a000503c3830b4207e0793044f80cbc08d600a1001484a640ffe06a309d48305c104e024b01268093c004e00868014c00040efe08f301b78170c0dca0771035281c0c130a000503c3830b40f5a01e700338227c065e046b081f81e4c1fa606a309d484d9c182e082702f484f740c1a03b90481800a40f3a00a10066845ec279e07b1041e83c6c03ee0d8501278280401d609e703d98036c0e6a0325074c829cc16fe0123030f849fa019b13dd09b3817a4000208f301b78170c0dca0771035281c0c130a000503c3830b4207e0793044f80cbc08d600a103bf81eb403ce0067035184ea4182e0827096080944028e0d8509e281ec20143077f03d68079c00ce06a309d481a94182e082703d783e8c04c612c1012880514028e02c9050a8484422a601ad0029400a60dca0771035281c0c130a089f0197811ac207e0793061681eb40efe0339073b83a64000e0fe903d783e8c0f4a02630998400160002077f02e180dbc11e606e503b881a940e060985035184ea426ce0c1709ee800140f3a0029040081ffc14ea0749027f8226c0772090306cf83c340c560a23071c81ebc0f62079307f88098c1c0612fe8014c00140f3a0627000081dfc0b86036f047981b940ee206a50381826140d4613a909b38305c27ba002908bb829d409fe089b0315840f40c6e0497005081d240772090306cf83dcc227a0e3903d7841e41fe2026306a9402860002077f038180dbc0b8606a5037281dc4130a08f3044d8288c0f260123027f818ac0d4613a909b38305c104e05e9005081ebc1bb201eb0131827520143000103bf81c0c06de05c3035281b940ee2098504798226c1446079300918125c066205b5027f818ac0f8a06a309d484d9c182e03bf02d48426c21ae08b7057680284028e0aa1003881d74068603c903d280f9c241600ad846e82efa01430603086b816a4077e0643000081dfc0f26012303e280dbc11e606a309d481a9426ce0c170413817a427ba06e5004384e640bba007102b1842d40eba0051032080e940f6607a501f380774045608d100b9825820053000503ce8189c0002077f037281dc40d4a070304c281a8c27521367060b8209c0bd213dd03e081f0c0fbe010b0539800a42532083909a884e6423ca002d06ec82a4c0f5e00a101df8126c0c7e0d6102b081ec40b5207ad016e832820053000103bf8170c06de08f3037281dc40d4a070304c281a8c27521367060b8209c0bd213dd030680ee41206033907f481e9403ba000703d78098c01020147009e804e4024200288003c380421660f5c8002c189c0002077f02e180dbc11e606e503b881a940e060985035184ea426ce0c170413817a427ba062f008480014000e07c303ef800bc235a12cf054883eec1526008708bd8098c0f5e002703068240c279e07b10103828bc1efa0ba90014c18ac22b607928013c000406de08f309b384f7425320ab9041c81ec427b204a103d68019c27ad0007800081dfc03c605c301b7823cc0dca0771035281c0c130a06a309d484d9c182e082702f484f7422ee0a75027f8226c0c560a23081e81e4c0246013f00a3805241a7a00870131801ac00e207af039a81d74077e05a901e4848d4265e07b1055c84a62000b077f037281dc40d4a070304c284d9c275206a3040081ffc14ea074901dc8240c16fe099f049283aea000305c301b7823cc0dca0771035281c0c130a136709d481a8c16320db903c981e1c000a07a5000081e74000e0817040a820040ffe0a7503a4813fc222e0b7f031581eb400ce01f505a88094c13310007800281e940002079d00ec8170c0dca0771035281c0c130a08f301b7836e40f0e0b1903c981a8c27521367060b8209c0bd213dd0003845dc14ea07c5001d804ac09fe089b088b80cc40f5a05b500338086416a2024901258095404b2016b054e8014c1a7a0b6300e481d240bba006b0038800cc22f6063b032080ee412060b7f039a81d74185603f7020c80f24072e0b01059580e42000f000103ce800140f4a05c3037281dc40d4a070304c2823cc06de0db903c382c640f260623035184ea426ce0c170413817a427ba07c103e181f7c005e0113053984b3c150e117b08d881eb400ce0b508000c00140f4a05c3037281dc40d4a070304c2823cc06de0db903c382c640f2606a309d484d9c182e082702f484f740ede0c7d03df81ef414be0a5d053481c040932002903d68019c001202dd00ed802b422f6031d06be809240496024f00668021c0bba000701dc82ee41be60e99053a80cf4111a0341019d81d7420460053003480004004e0735012182802000f077101b7823cc0dca07030352826140b860b1903c9800a40f5a006706dc81e1c05ba000503d28126426ce00ad08bd80c741afa024b02f48209c0d4613a9060b84f74001200cd00438177404aa024f01268086403b60749041c8280401d602a703e081f7c005a0a73009b80294000e0895030381d74065703b301d740a9e0bba079309b381a94275206a308bb829d4025607cf00358446c16c6073500b9c18ec072100cd835281dc422fa13a9035182054100207ff0066402b60f5a00090033812640d4613a9035284d9c182e082702f481dc422fa00ad018e835f404960d3d04e882054100200cd80dc81d22015b06a309d481a9426ce0c170413817a427ba00ad012580b34272e1399069e81ebc1f460bbb03a4820140c7e03b9048182622015b07ad010c8076c00ce07710381835f4180e024107d183c5c1e320633026f84ab20053049902e181b940ee206a503818261411e6036f06dc81e1c16320793031181a8c27521367060b8209c0bd213dd031b8445c1b2612dd023783a6414ea07e308bd838bc18ba098b0989800a40101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a309d484d9c182e0827095e81ecc019a117b09cc8051c131a013b03d2818840246029b009bc0cfc14e500cd847981b940ee206a503818261406de05c3000281e1c207e079306168227c065e046b03d68019c0002077f00f384af40f66002703ce8126c077e0643018e83edc01430d7d03d24009e0002077f047980dbc0b8606e503b881a940e06) (ReplayFast.packedGroup 0 0x19b032f0235840fc0f26))))
def a10 : List (Nat × Nat) := [(0,0x78032418209904881c0082019), (2,0x7803041320910380134082019), (3,0xf906a82f01700b50580280132091044021c068010), (19,0x7803041320910380154082019), (20,0x78030416a09904881c0082019), (80,0x5801e00e006b02000e0061028013c040019), (86,0x35417a099046022010a045), (102,0x16007c83c01c00d806a83341900c105802801320910460228110070030816009204101a8080032010), (155,0x15501ae09904b8228014006), (405,0x6082f816e0b2053026412c036)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef09b38209c0d4613a903528305c0ee2117d0000845a400c6064303118096409be117b03d6816a406e606e50381825fc093603bf02f48187c07e603e9021183a6414ea078708a0842bc19d6047f0240834e40f2612a704c38159c06ca0fe907068254417f610b8812cc1eb40dca0771035281c0c12fe049b01df83d2c2552078703ed8272420f611408129c00140b5200ef031181b940ee206a50381825fc093603bf032181a8c27521367060b8209c0bd213dd00458029c272e117b06fe8291c0ac60749057581ffc005a008708bb829d40f8a07d5003880fcc0eba1067021984a4c03bb05470899403be000a049b01df8190c0ee2117d0000845a400c606a309d481a9426ce0c170413817a427ba0c7d03df81c040ede070303bf80774011600a700e8803bc272e07ad08bd80dcc0b5210a906fe8291c0ac6105f03d881d240c82083d03ff82bac010e00410025800b422ee07d5003881d7425260cb503d2807240f660227011680bfc27ce137280eec1dfc000a077108be8000422d20063035184ea40d4a1367060b8209c0bd213dd06568325c0f260787006684f4402cf106103d8403360f5a03730014c12b425e9000583b8845f400021169003184d9c104e05e909ee81ebc019a000501238092c005201670129807740efd00cd83b8845f400021169003181a8c275206a509b38305c104e05e9024c81274092e077f03d68098c0012140909308400a000b07af03b8845f400021169003181a8c275206a509b38305c104e05e909ee80014019a016703e1845dc04a6077f00f58098c04ab133d091d4094e0d4613a900b381f0c22ee03370438803340ee2117d0000845a400c606a509b38305c104e06e50381825fc0c4603f3088d8324404a6042f0833810cc0f260621060e84b54013e075d03d680ecc06e60e5d084d81e9422660beb086b843ec0702006b061c81cd204a7077108be8000422d206a309d481a9426ce0c170413817a427ba117b09cc8020423a6095b061481d24100a075d02ee81cd40772090301cd80f240a660d5701c84059e019a07af03b8845f400021169003181a8c275206a509b38305c104e05e909ee81b940e060e99053a84c4c0fae0d3d00438007c22f6026302ee8016405ea00fd00538056403a2009f03bf81eb412fe0d6501b983d2c0f2607870129810cc0c3e1019054c81d24017200410025809340f4a033d03ae801a40532073504738386c0f66030301158035417ae01c905008059c21750253837281dc40d4a070309b38098c0efe097f0989845f400021169003181a8c27520c17041384f74081e089503d28077c049a0749041c800b420420053005280ab4007a0607007c81d7401d6032a8126c0dcc07720f248066c1ebc0ee2117d0000845a426ce05e9035284ea40d46062b006683a6414ea1313069e845ec04c60cc703bf8222c08120b9b0766403360f5e00cd004f81eb406e6062b071781ec40616077108be8000422d20063035184ea40d4a1367060b8209c0bd213dd037281c0c049900cd831581dc422fa000108b48018c0d4613a9035284d9c182e082702f484f740dca0703001480334049b01dd03bf825fc07e604370217824b427320af503a482484048703b900f3c240c133d01dd835184ea40f86117703d781dc422fa1169035284d9c182e026306ec84c7c0e92115300d6c0ee402e70903071c403360f5e077108be8000422d20063035184ea40d4a1367060b8209c0bd20e99053a84c4c0fae0d3d06748356404c601ad03bf400160f5e077108be8000422d20063035184ea40d4a1367060b8209c0bd213dd004580b1405c20029000281d24077209030066833a41ab2001f03c9818ac02e60e99053a806b40efe0eb500c2807ac04c607ad03c38476406e604ad08a78281c0f4a01db814a81eca035b062b03c981dc422fa000108b484d9c0bd206a5037281c0c12fe06230204841dc086e0cc705c881eb407e20af5048c824a40896044d026381894226d017383a48240c077207af09b3817a40d4a0771037281c0c1e1a099f071c814cc22a6077f04bf83254172610668066c1d240f5e06a503b884ea40dca0703035181f5c0fb60a7503c3833dc1c72115303bf400a60f5e077108be8000422d20063035184ea40d4a1367060b8209c061e0fa3018180c2c1da607b303d88388c005204cd0028c18ac004f0c1d03c9400160c1a07af03b8845f400021169035184ea40d4a1367060b8209c0dca07030002818ac004e002903d6808842812078704bf82514097e1077092583a620053063701b9838ba004f07ff017080b14015607af09ee81a940ee213a9037281c0c0d4607b105e080a0420b6002d08a9845ec14ea077f04bf83254085d000589ee81dc422fa000108b48018c1072010109b38209c01f200eb00558022c0d4613a903528305c003e0c09060e841c40fae07db02da81fdc0f260735053a81e1c066e03fb0002818dc06e6045102568492c12ae04d902238328a000b083909b381ffc0c1a062f03b8845f400021169003184f7418fa07bf038081dbc0e0607ad00f48343c047613e7031984dda000306a309d481a9426ce0c170413817a427ba0771037281c0c130a08f301b78170c0002077f000281e1c113e0c2d081f80cbc0f5a079302358019c03ce0029094c8009c0f3a005103d783e8c1bb2026309988092c028e02c504de81e94047a0a15085b804ec056e063f0247818d40c66061f031081904090a0345063f40146004e079d0000800a42532083909b381ffc0efe08f301b78170c0dca0771035281c0c130a000503c3830b40f5a01e700338227c065e046b081f81e4c1fa605b5035184ea4182e082702f484f740c8603bf024d803340496024d01278095404b21399004381a3c063a05dd03d8803e402e607b3010f8339c01b6075d002881cd40f4a0325009083e7c14e602ed08e7405ce0b1e12c305f7842b40eb900cd801381e7409360001001484a640efe08f301b78170c0dca0771035281c0c130a000503c3830b40f5a01e700338227c0199) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x259807781eb406e6000502d480b740f0e0623032181dc422fa000108b48018c0d4613a9035284d9c182e082702f4809640502117b015340b7608be0fea8153c1eb40b520373037281dc40d4a070304bf8126c077e117d08b484d9c275206a303ed833ac1392079308a0810dc183e0e0d0267812c4081207b30921829cc05371303039a40a06000a) (ReplayFast.packedGroup 1 0xa3042f05108014204a700ef00028126c0c86062f035184ea40d4a1367060b84f740f5a025900458094c107a08390a0b84e140f61))))
def a11 : List (Nat × Nat) := [(0,0x3c018209904881c0082019), (2,0x7c03c01aa0c104c81c0082019), (19,0x55408803c019c09004501c00a00300100044014008), (20,0x7c83841aa0cf0668304140060), (40,0xaa811007c83c01d00d806683241880c206082881320920480228110070024010406002000c8044014008), (102,0xf9078035419e0cd06082640e0060), (119,0x7803541900c104c81c0082019), (179,0x3e41e00d506683040f8070), (185,0x3541820b805a82140ea034), (214,0x3541820b504c82140ea034), (237,0x1fc0f003c81dc0e0057), (238,0x7c83dc1ac0ce06382dc10c046), (243,0x3d01820b805a826410a034), (289,0x1e80c105a826410a034), (294,0x3841aa0c105a826412c088), (297,0x7803541820990380180082019), (298,0x554094032015009003401600a004901c00c00520200088028010007), (333,0x2200f005702a012007f03801a00600290100044010007), (366,0x8003841aa0cd0648280132060)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ae805cc03ec275206a30352829d4063a117703e28009c013e07ad00ac8022c000a079d03b8845f40002116909b38305c104e05e909ee81b940e0600eb03ae801c4007212e109198021c219e07a503108205c102a07ff03bf802e4198e097f06cc82ddc0c56043303c381ec405d7020704cc403ae0ee2117d0000845a40d4613a908bb8004c0f8a0027004f81eb40136008b035284d9c182e082702f484f74057a073500358021c10120099075e8025c01d607b3031d8165424c612e503d240af601f613a9035181a9414ea031d00138027c0f5a0373016f8029c000a079d09b384f7411ce03c9091a81ec4107a02a703d7816a40ac2132f031f81d240ffe0a308153c1a940ee206e503818098c1926077f04bf80a9a01f713a9035181a9414ea117700138027c0f5a0373016f803f40582008b000281e740ee2117d0000845a400c61367060b8209c0bd213dd069e830a413a211d305e984ccc100a073503a481d7411ce03c901dc8240c066a0d4101f38386c246a063f007d816a40f6607b104d8828040f5e02eb015e40c76004e009f03d680dcc0116000503b8845f400021169035184ea40d4a1367060b8209c0bd213dd08bd84e641a7a0c2908e981d24100a073503ae80ee41206033501ce8239c07920d4104a680f9c246a063f0490816a40a7102a786cc81dfa004f000503ce81dc422fa000108b48018c0d4613a9035284d9c182e082702f484f740dca0703001381e4c195a0c1d06ac833ac04b2077f031581f8c102a07d703c381eb412fe049f053a80fb41b320cf706d9845ec0e9207b1069e803be01560ab88013c00140f3a077108be8000422d206a309d481a9426ce0c170413817a427ba06e503818009c0f5a00ef03bf825fc093e0455015381f040f86002f03eb829cc08120d65021b845ec0c3e0d508153c009c0f5a00ef03bf81154093e06e503b881a940e06097f01b9845f400021169003181a8c27521367060b8209c22ee07c5015380efc0b52114101768135412ca07db02678132400460e45000881f340e6a08e707dc80f9c116203c9089280d92054f13a9035181a9414ea1177001381eb401de077f022a8127c0dca07710381825fc000a079d08be8000422d2006309b38305c104e05e909ee81ebc03ca02a703c381f6c0046001103e681f3c0e6a08e7018e8256c010e117b040281ffc085e0cc703a48221c07ee0885020380ee41206039d05718267c129a0bf50665839a4123d031d800281e7403ca07ad01b981dc422fa000108b48018c0d4613a9035284d9c182e06e5004680b8423560c9303a4824140b42111101dc80bd612ca0fb88153c1ebc0f5a077f024f81b940ee206a50381825fc06e6136704138275c1c5a0cf708bd81ec40e9211090185826f201df002703d681dc422fa000108b48018c0d4613a9035284d9c182e082702f484f74192e07870228803bc054e07c308bb80bb40f5e0263098e834f205db07ad03c38114406e6077108be8000422d20063035184ea40d4a1367060b8209c0bd213dd037280efc094205a90708834fc228209ad04b281ecc0f6204b70267820f405fe122107dc81cd4002200db003584894140102a7800281e7403c607ad03b8845f40002116909b38209c0bd213dd035284ea40d460a750989800bc1cde117b013181ebc077e04a102d4845040ac204b9031f8400201df000503ce81dc422fa000108b481a8c275206a509b38305c01de0a75007cc043423ad00ef81708009c0f5a077108be8000422d206a309d481a9426ce0c1704138018c192e0787022880dcc000a079d03e1845dc01de003b03e681e9400460491026482904103a09ad04e5812e40b5207b104f181eba01df02c50080802340f5a0451000281e7403c6037303b8845f400021169003181a8c275206a509b38305c104e13dd03728014c2356003303a48317c0772090304cf830ac0c7e00ef0250816a41c220f3f04d6825940f66083d06a583ee405fe039505a0803e201df07ad03d78454c0606030b03d9838240f610027800281e740ee2117d0000845a400c606a309d481a9426ce0c170413817a427ba01e1001381dfc28120dd709e883024208e0fc1040a81ec41d320a7303e681f3c010e008d00a3846ac19a60749013182e0c0f5d002789b38209c0d4613a903528305c0ee2117d0000845a404420787000281e7403c206370031817a427ba06e50381825fc0c46044f001381ebc1f4600ef064081e94054e0e99053a8094c08120d81001780234058a043501ad80d5400a6117b001e80ad415b20fd508f781d740c7e07b303a481ec41ab60e4a8153c4d9c104e06a309d481a94182e077108be8000422d2022103c3800140f3a01e1003184f740dca070303e1833dc22ee0749001d800c41cce10ee8129c1b940ee206a50381825fc275206a3074c829d408121313021a845ec010100ef837281dc40d4a070304bf84d9c104e06a309d48305c22fa000108b4808840f0e000503ce8078400c605e909ee8187c07da11d7074c829d408121313001781f5c010e0a8906748177400a60051801f82712004f062309b38209c0d4613a903528305c0ee2117d0000845a404420787000281e7403c2006302f481b940e060a2108bd8009c0c3e03ed08eb829d426260d3c8013c1a940ee2070303728288422f604a30227825fc0d4613a9060b832041b0207a5074c829cc00760cf703a482744011a11aa8002c1dc422fa000108b48018c0d4613a9035284d9c182e0827037281c0c0c5e0005032180efc093600ef04bf8188c04a60009031b808840f0e03e90028845ec09be139701258009c04b2079306c0832041d3207a5019b82f34229208a10925810f4239a04c10581832e40f620fd101868253c257205670140c163c0f65025980be83072004f1367041381a8c275206a5060b81dc422fa000108b48094c044207870004803bc00c6062b02278009a00a300ef09b38209c0d4613a903528305c0ee2117d0000845a404a6022103c380fa400120623037281c0c12fe0005024d8018c00a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77108be8000422d2000503ce8009c013e07ad0196845dc01d60071003581d74057a07348196c022c0d4613a903528305c0ee206e5038181f0c2626002f03eb802041af60a990923845ec0226077f03c3825fc093e0cd8805cc03ac004e009f03d684d9c01f600b90195c1284093e0cc103d7403ae004e00a7000281e7426ce03b901df81d240d82) (ReplayFast.packedGroup 0 0x2bd839a8239c057a033b84658140c2262038e8198c1a8c275213dd09b3817a4104e))))
def a12 : List (Nat × Nat) := [(2,0x3c01aa0c104c81c0082019), (19,0x4401e00c104c81c0082019), (40,0x63029813208e044021c032017), (92,0x7803041320700278104032004), (117,0x3c01820b904c81c0082019), (119,0x9482d00fa05501c00d4048019), (124,0x2aa04a411408402a81240520190088028010005), (125,0x7803041320700340104032004), (297,0x4a01e00d006783241880a804c82100e004801c00c0052008), (300,0x1550220090045018409e0300100044014008), (320,0x2020f907803040fc070), (339,0x2f80fc07803a01c20d804c82140f20700348154082029), (350,0xf007583981b00cf06082e015009904702180e00410170098032004), (373,0x2980c906282140fa06c02a814009a00c), (374,0x3e41e00cf06082640e00600260104032007), (378,0x10007083601a00c105e02e015e0a004e0248114060), (398,0x7803a418209904281c0082019), (405,0x3c01c20d904c81c00d2029), (406,0x111078038415009903801540700300148064022005), (408,0x780360182099038010404e019), (413,0x3ac1cc0cf05b02c015e0a8047021805c026)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13a903528305c004e13dd03b881b940e0600850127803fc058e01c30171800dc1d320a73001d846ac0e920cf7061781e1c192606cd05ab807d41db21317008a82cba024f00fb03bf8127c0f5a0067024981e9409460fa3024c81e7400ae035501b081a8c275206a5060b8209c004e13dd063e81efc0e02077103b781c0c1a0e07b100938070422f600850127800dc12e6023b06be83a640f0e01fb03c98228406cf03ed08ce407060f5e06a309d481a94182e082706d380c741a7a074901428201416bd01278125804041a1e096d00e0803d201f7005701af80d5406b606a309d481a94182e0827001384f7401f6079d024c8125c0936048f03d683e8c0f5e07a500338098c1b4e031d03a48345c024e0a7507378476404960101014c80a541a8e00f503ae81ecc0f62082106a08356c11c2102b069380cae1bea0a148093c1d24092e07ad00338126c1f46005701af80d84004e13dd0786839dc0f62078707cd8395a01f7005701af80d6c0d4613a903528305c104e002709ee81dc40dca0703007d81b340656026303d781284092a07ad03d28019c024e07b106a38341c0326017700998317413160793039a82b8406ce0327001d80dae00d60aa68093c0cac04c607af025081eb400ce049503d28128c01f606cd002b80d7c06b60361035184ea40d4a0c17041384f740ee206e503818049c0e6a0c5d04748064c06c607c1001d8049414ea0b77044d846ac02d60a2300a28074c0f26120b010c840bc1341036383d680d6c0dca06cd01af81dc40d4a0703039a83174032608e901a681a8c27520c1708bb829cc2626002f0192834d406f60fd30469847a408f6038f022282712024f032b013181ebc094207ad0033812540f4a04a3007d81b3400ae035f01a680d6c06c206a309d481a94182e0827001384f7406d6098b00c980ddc22ee0a7303e184c4c005e010d01bd8021c00d2006f05fc82714024e036281bdc04340f86014706c583d1c0f0e0379822981e4a06ef049503d28015c06c206a309d481a94182e07c1001d801ac14ea0b7703ff8361c2355036b81958098c0f5e04a103d68019c092a07a5007d81b3400ae0361035184ea40d4a0c17057080d9c0f8207c5001d8049400d60a75054f846ac16ed0367807d81b340656026303d78128c094207ad024a81e9406a6005701a680d840d4613a903528305c104e002709ee845dc14e607c30989800bc021a032704478021c0f2600690090805dc17f20363809f80534152e0819058440d4e15c206a309d481a94182e014701a081f14064e117703c98043402ee0f4681a0c305c06a5032b807d81b3400ae035f01ad81a8c275206a5060b8209c004e13dd0195812840946049503d681e9400ce034103d884f14028e1347093281e4c03260f9b086e8262c0e6a0ae1019380d4e14e603458035848e2068307ad03668209c0d4a077109d481b940e0606a306a38341c020201930614831740e69032b807d81b3400ae035f01ad81a8c275206a5060b81dc40dca070303d780cac00ce004503d68125c068207b10185809fc1d3a11db03c381cd408ce0c5c81a0c0cac00ce07ad024881e94093e07af007d8015c06b6082709ee81a94275206a301a2829d406820e6f03d980b1406060ac681a2c12440f4a049f002b80d7c06aa035b035184ea40d4a0c1703e1845dc024a034500a3804f40276010f061b840d2068b049f024b81b3406be035501ad80d840d4613a903528305c0ee206e5038180d4a065707af007d81b3400ae035f01aa80d6c06c206a309d481a94182e0827001384f740ee206e503818441c0f62032b018783e8c0606049702488127c0f6607a501a081f0c22ee003b009280d1406a70dd9061481d240e6a135f05bf8317408ce0f3681a2c015c06be06a309d481a94182e008d00a3846ac027a0749008782dfa068306a309d481a94182e0a750967804341cde078700a383824027a0331809081e4a065713dd041381ebc00ae0027088381ec406c206a309d481a94182e0dcb03a482424063a0ae3053a800bc021a0e6f092983542063b033103d7403ee00ae0361035184ea40d4a0c1704138009c27ba0063007d81ebc04c6110703d880bb414ea031d001881d241db2032b0198c2e3c056a02c5068440cae06c2031d001884f7401f60827003181ebc00ae002701318441c0f62035503a484d7c275206a303528305c05da0a75078680d7c06b60771018783e8c0606049f03d984be40f260e09077b81e1a063b06a309d484f74104e06a5060b803ec0f5e02630176845dc00c60057001380cac1f46031d071a83c7c250d032b835184ea427ba082703528305c01f607af013180bb422ee0063002b8009c220e07b101ad81244093e07a5097c800ec0f26005300a2838d41c42030f018181e1c1c1207b2818ec1ebc04c60063035184ea40d4a0c1704138009c27ba07ad07d1800241b620e35084c40bb60f86002f03eb80af6021a0d50807dc018c06be034d035184ea40d4a0c17041384f74094204a3024a81eb41d6a07a50004803ec0f8207c30989800bc0fae010d0622829cc1b6211d7054b80ca4010e120b05918171c138900fb84138015c004e13dd02508018c0f5a04a3075a8341c0f62049503d280d3406c206a309d481a94182e1177053a800ec16ee07ff041c846ac011a00ff00438283c00ea0071003583c5c01d7075d039a802e607aa0bf68013c4f740ee2117d09b3817a4104e000108b4800140f3a0027004f81eb4065a00fb019584f7426ce05e9041381dc422fa000108b4800140f3a0027004f81eb4065a00b903c984ea40d4606a5053a80c7401f6117700ac8022c182e03310043803ac0ffe026303a481ebc1b4202ed03d88189c1c8d00eb819884f7426ce05e9041381dc422fa000108b4800140f3a0027004f81eb4065a00b903c984ea40d4606a5053a80c7422ee07c500758016400c60c17037281c0c0efe097f022a82b3c20ce0cc703d282224110e03f702038188403b2003b08d581d241206039d04cf82534123e0aa902da800440579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6a309d481a94182e0827001384f7401f6077f024c8127c0946049303ce81eb41f4607af03d28019c024e117b0215810a41b4e0f29018e81d240f620285076c80704133a0a7509678092c011a02c5067c800bc056e01fb0029808fe038e023e8093c049c01f6077f024f81eb400ce049303d28128c0f5e0fa3024c81e7400ae035f01aa80d840d46) (ReplayFast.packedGroup 1 0x93c021400ee0385021481084024e0cf7098b8415403830cf103c34049e0d4613a903528305c1d320a7504e2800bc151e0ce90089816ec02dd00fb802b80d5406c2))))
def a13 : List (Nat × Nat) := [(19,0x1e00c104c81c0082019), (92,0x7f83e41700b7057829812c036), (117,0xff07c83c01700a604b01c006c02e), (125,0x7803641500990380104052019), (147,0x2bf05e428011007803641920c206002d41520a2050026412c094049022811008003801840aa04101800a404e0240100064018008), (224,0x2200f006602400e00610180080022008), (287,0x2c00e004001dc0c205c02c015c040017), (350,0x5402100d005502480e006002900a0030010005), (374,0x2a00d005502480e006002900c8044010005), (398,0x1f00f006002a010007403801a00b004101c00c0040008), (405,0x2c00fd07003741000610280124082019), (408,0x1e00ce038015c092047), (416,0x155025208a043015c09202f014806401c00a), (418,0x25208602b812405e02900c8038010007), (425,0x129078032012208f03801840ae05502480bc052019), (433,0x7803801b20c804c81c00ae05502480e006002e0148064020006), (435,0x7e837019e0cd064823010a04c), (437,0x141043011805e02900b0038010007), (444,0x1e00d106682440e004e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13a9035181a9401f60a75046280b8c0dca07710381826bc1b2e078700cf81d241422021984ce82424192a0afc80cfc4ea40d4606a5007d829d40f5e0027088a81eb403d206e503b881c0c135e0c17041384f7422fa0dcb041c81e7423be12b4807dc002c020a02c70080803fc049e07af0013844540f5a01e9000481a8c275206a5060b8209c27ba07c10989829cc006e117b01c380e0c070a0089015b817f4033e0347007d81d241072002d00528014c0bc600b105b94067e0d4a13a9035181f0414e607af03d6807a40dca07710381826bc182e016f00f6816ec1632019f03c981e1c16ae05f7010c82f8a03db07af035281dc422fa13a9037281c0c0d4611690674835642272079303d2832dc2185019f82dd836e202df07d703ef805bc0d9900fb800580404104e06a309d481a94182e0027088a81eb40f820a73001b845ec1cc613dd0989802240f5e02c700f480adc10b202b50433817f40bf6038501c3817b40dca07710381826bc00fa034f05088261c104209090483824040f621107013e81e74033e00fb03eb81f7c0d9a0787069d8072e11220f8c80cfc1e740f5a039704aa81d741fa2048707aa81e1c04021040807dc178c068e04e701c181384070e06a509d481a8c14e6024f088a81eb40dca07710381826bc0e02076f0745829c4230e084f053781794191e0ab30536822d4228a0a6101ba8414c0f760b35052c8282c0f260a5b053382e2414d602d50048c201c155d000b83d78009c222a07ad00f481b940ee207030352826bc00fa06a309d48305c104e13dd063e81efc0e02076f06a38329c01ea09c703d881d2410420813040c837bc0776079d007d817b4010a117b027080e140122034f050883bfc0a2a02b507458332c059a02c3016280224001607c103e1800bc21ea0a8f05398014c022607f303c3815ac1b0201ed05ca4002e0e920009035184ea40d4a0c1704138009c27ba1177053a801ac0016073507af81b3201230027088a81eb427ba0827065381d2401ea08210409820641a8e07b106f781e7401f6008501c2800240dca0771038181a94135e06a309d48305c22fa0091053a841540b760c2f000f40246004e111503d684f74104e0ca703a4803d410420813040c8351c0f620def03ce803ec010a05ed041b820ec138e07af00f481b940ee207030352826bc00fa06a309d48305c0e0207c10017829cc024e0113008d81e1c1b020793004880b3405860b890029807b40fe60fcb07ce402460f5a00270042845ec0f5e01e909ee80ad4012201a909384049e0f860827001384f7401ea0819040981a8c275206a5060b82a2c151e0090807dc1ebc0f5a01e9037281dc40e0606a504d781a8c27520c1708be81dfc04c600fb01a780cd41d320a75008684cec1e3a06cd0477840aa01f707af03bf8098c118607ad00f481b940ee207030352826bc0d4613a9060b83ccc059a02c5016480df200ff10d3057e401f6104e002709ee803ec222a07ad0033801f40f3a049b07d1801fc1a8e0ca703d8802a61bde0748803fc4ea40d4606a509ee80d6c06be00fb0013844540f5a0067003e81e740932077f024d81ebc04c60fa3024781e9406f60a7509898015c069a035501b08305c104e024f008080b1c029a008907e280ad4056e007703ae817ec0bfa03a701d48179c0bc6007f00168462c19c1007f83bf81eb40e920def06ad81ec420560ef10603401f6004e00fb088a81eb400ce005701af80d5406b606a309d481a94182e0771037281c0c024e117b0054801f40f5e026303bf8124c010a07a50127803fc006e0e9905398365c0076078708d582c740e920c2f0366823bc26a9007d8054803ec024e007f0013844540f5a0067002b80d7c06b606a309d481a94182e082709ee8128c092a077f03d2801f414ea0381001780434029a09cd054b401f6092a07a5025181dfc015200fb0093801f4004e111503d68019c00ae035f01ad80d840d4613a903528305c104e13dd03e1821c422ee003b00928067c01fe0aa708d5816cc16ee07b10683817c41d6a098b03664067e004e00fb088a81eb400ce0361041384f741a8e0ca705bb81ec2015300fb0093801fc22f60027088a81eb400ce005701af80d6c06c206a309d481a94182e13dd030080c3c1f460f17078d8128c092a07b103bf81e9406a6038103e182ddc22ee083900188462c007601250029802a403a60a3102fd815a40a8a01c900e5808dc033e120a81c0c1dfc0be607ad035184ea40d4a0c1703b8845f40dca0703074c829d40f8a002f008684cec0d9a08ef081583d1c0f26103f051181e1c0fc601f509a484d3406c70f6f012040d4e004e00fb088a83c6c0f620f1707d181eb4061e012708bd8019c00ae0361035184ea40d4a0c1709ee80514029a014909e484f1a024f0027007d844540f5a0067002b80d7c069a035b01b081a8c275206a5060b8209c27ba077108be8049c1f460f1b0251812540f62077f03d280e041d320a7503e284c4c005e010d099d8420c0d9a036303c3823bc1fa6102b01a98223c24ca105d09448053410320bf9058440e060efe06a309d481a94182e077108be81f0c16ee11770018800ec267e0053047780514205612648093c009c01f6111503d68019c00ae035f01aa81a8c275206a5060b8209c27ba012703d28124c092a077f03d783acc1b9607b103a48242411860eff079982e3c059a02c501648204c1032037d88a881e1c06ee07c30450845dc15fa1195086940dde14ea002f08714049e004e00fb088a81eb400ce005701af80d6c0d4613a903528305c27ba077108be8049c0946077f01bd83a6414ea1313001784cec210606cd03c3823bc26ba102b01bb40dee0efe07ad035184ea40d4a0c1703b8845f40dca070303e1845dc267e089b0477816ec20560a2301bbc4cc40f250127807d817d40be60027088a81eb400120067002b80d7c069a035501ad81a8c275206a5060b8209c27ba077108be81b940e0607af0759812941b9607b103a4824241dfe0b8f05dd8204c103202c501638049c0111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c704d7801f4104e13dd02f9843e403ea0b1d076c82e240be207930567810bc0f4a05eb059740b0e0d4a06e5038181dc4046e0d9703c38009c222a07ad04d781a8c27520c1709ee845f40e9207ff041c84ad423be079d013ec0a0c14610237819b800cc066a079d087781d22033f07af0013844540f5a01e909ee8002c058e117b015a817ec070e) (ReplayFast.packedGroup 1 0x67e0d4606a5007d829d4058603bb0013844540f5a01e9012781b940e060771011b8365c0f0e0b5700cf817b40386))))
def a14 : List (Nat × Nat) := [(5,0x5001f00f0054826410007002080a4040019), (62,0x3c01b20990380104052019), (63,0x148064029012808c04402140d005802a812408c008), (72,0xa081b007803b01800bc04800c), (84,0x3f41e00d505482640e0034), (125,0x7c03c01920a904c82000e00410148080032005), (147,0xa003c01d20c904c82000f207002c01100820290100064028005), (183,0x7803241600a004401c001a005), (207,0x2aa05042680f8078032415209904001e40e005502080a4040019), (229,0x66832418e0b0048822010e010), (246,0x17808803e01e00c9053026412008704001c00d00300100064018008), (268,0x5f01e80f006482f41700b5052025011008503c81c0082034), (283,0x2680f004c825410a0790380104052019), (318,0x4d01e00b403c81c00aa03c01c00d4048019), (353,0x13407803241680a904c82141000790380104052019), (433,0x1600aa05201c00d406401840b805802b81540a00490220080028008), (443,0x15502f208a042015409202400c8030014008)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d00d98336c09090187835184ea40d4a0c1700058009c27ba082703d78098c1b4e0749019a8231c03d6031d068b801dc00fa0cbb007a81ec410420d0900c383504011a01b5080a81d7203d3010100a68064e221e095a80c3c1d24066a08c703d7807ac0f5a0027048483c3426120d4101ac81e1c0eba018706e4804c6268607b2806ec1a8c275206a5060b8002c004e13dd041381ebc0efe026306d381d2403d6031d068b801dc0f5a007d03e081f0c23b20e6f053980404028e0cbb007a8271c0f620819008883544027a002f009881e740f2604af022e83c840f66117506e48036c01c6075d039a80ec41c0d0077800581ebc00fa06a309d481a94182e0827001384f7418fa07bf038081dc422fa076f037281c0c001201e9003b81f040f8613130539803740efe026306d380c7401020749068b8092c0202014706a3803d40f620821040c808d4130a01c7008883544027a10b70017804c403260f9b03ce81e4c128a04bf06b480c9c15ca098b01b88447a0223010b0086804440f0e079d019c80b26097e048480e3c206400120eb502e7836c41a1e01c6811ac375c22d100dd835284ea40d46007703e0829cc262600090005801f4182e0827001384f740ee2117d037281c0c12fe0235007a8021422f6081900408037422d2021300fc8375c02fe0786806ec009c104e000b003b84c4c0d4a13a9035181f0414e60235065381d24182e13dd0042845ec010207af00f4803740587024b04138009c27ba00f5040c81b940ee206a50381825fc0012007d035184ea4182e0c7d03df81c040ede05c902e78164c0f0e017f068780094038f023d03fc815aa02ff06a509d481a8c0f820a7303e18305c20ee017d03ce81e4c23ae0153808d8360201bb13dd03d78009c00160077098981a94275206a303e0829cc046a008508bd807a4182e0827004080b14056e09c7007a81b940ee2070304bf831f40f7e070103b78054c08c6089f06e181cd41c3200d9006e81d740ad6033d01d883b84075607ef06e380e54111e127d04c54054e004e000b003b84c4c0d4a13a9035181f0414e602350042845ec104e13dd007a820dc10760d4703d88271c0dca07710381825fc0f5e01e9003e8305c18fa07bf038081dbc0f0e07df00bf81e740672015301fa8042c0f96052d05d983cb40356024b004680b1416ae142f05c48014c056e01c7023b8093e21560436811ac1a8c275206a5060b80404006e117b069e4054e0f0e06a309d481a94182e0827001384f7418fa07bf038081dc40ede070306a3803d4138e008503d8820841036083b041b845ec0a5a008101258056c03060b570a17808d40ff601530424815aa030707b1037281dc40d4a070304bf80dc4095e046f00cf82b7c0e6a0ae50772405fe0fbe131303e181a8c275206a5060b8209c004e13dd00178044c259e0a9108bd8021200ef07af00f4800240016007d035184ea40d4a0c1704138009c27ba077108be81b940e061177053a81f1400ee117b013181dfc12fe0085012780404058e010500b08070c05c60237004a81d2419ee018303c3807e4262e0bb901fb8325407f2079d076c807d402fe02c300db80dc408de019f002084bf413160735032682b8406d502c383ce807d40dca0771035281c0c0efe097f03d782d5c163a0b890597811dc053b0f6703c94067e12fe037106f2405fe185e05cf08f540256004e077f00428040401fe06e503b881a940e06097f0004801f40d4613a9060b8209c27ba117d03ff8021c0fa607cf08d581e74192203f30833810bc0f26017f004a84b8c22d1009583bf81b940ee206a50381825fc07e61067088d8226c18921057004a4060e27ba06a309d481a94182e00fb01ac81b940ee2070304bf8209c004e117d067b80ec40f0e075d095a801c4262e0bb9004384a1c0f3a08170404807d413320c2f023b831741316073505708481201f708270409820e4010e07490038802960762075c803bc4ea40d4606a5053a845dc0f5e01e900048002c00fa0c1704138009c27ba0c7d03df81c040ee2076f03818369c063a0749068b8231c066a007706a3803d4138e0821040d820641a12039b06a08092c011a014700ad80b140696035d03ae80adc1b92003905928386401a607b3002981cd40ad600fb014e8029201f707b109d481a8c0d4a0a7503b881dfc01f609a50450825140f3a0afd057284d1c036203fd077e81e4c1bf60cfe807dc4ea40d4606a5053a845dc0ee2117d03c38455c1f3607930687847cc234500a583d281a940ee206e50381833dc1d62018303c3401de275206a30352829d40e9203350463845dc0f5e01e9060b8209c004e13dd03b881b940e0600ff00808053412b60d9503e981f540eba005301d883504133a090903d88441c0f3a007704bf8305200ef06a309d481a94182e082709ee81dc40dca070303bf848ec27a2013d07cd826141ec1000b83d781a8c275206a5060b8209c004e13dd03b881b940e06111504d781eb403d2000b007f80404058e010500a6803ec0efe0263015b817f4033e074903ff820e41b96008903ce801dc005a1177053a84654199e0f9b009d401de00ee074903ff81a8c275206a5060b8029400a605e30058800fc0eba03b501d44067e27ba07af000580b1c004e111503d6807a401f6077f013180adc0bfa115302fd80534020a024f037281dc40e0606a504d7801f40d4613a9060b845f4231608c301dd8067c1d320a75016184544268e133b03c381e4c26ba06cc8161c0eec2316077f0131844540f5a06e503b881c0c0d4a09af08be81e741bde033903d8827fc130e120f0483824040bc6078707e882554230e05e5019e8323c06ca08b501ba822bc0b76135d025583eac0f2607a500bbc05dc26ad019f83d78098c0f5a01e904138009c27ba07c3011b8267c121207b108838483c0f3a09a503c3403ee001601050013844540f5a0009037281dc40e0606a504d781ebc0d4613a9060b8209c22fa00fb053a808dc1b2e078701618067c0f3a0bb900fc4067e0f5e000b008284ea4033d) (ReplayFast.packedGroup 2 0x7af03bf8098c1b4e074900f580c741a2e007703d6801f401ba1177053a8231c066a011d03ce83ca40f620909076c835040696075d093b800e4011a014701628014c056e01b10519804a60252013c808ec1a8c275206a5060b8002c004e13dd041381ebc0efe026306d381d2401ba0a75019a845dc03d6031d068b801dc0f5a007d00c3807a40802))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13b004580404197600f503d882064022211770091804942346079303d280dc4030f045b009ec13241395011d8413838ca01bb06a309d481a94182e000b001384f74104e) (ReplayFast.packedGroup 0 0x277))))
def a15 : List (Nat × Nat) := [(5,0x1f00f0054826410007002080a4040019), (59,0x1f00f004c82000e006102080a4040019), (74,0xf007402a013209404282000e006102c01200820350148080032007), (82,0x1e00b905a82640e0036), (110,0x3e01e00c804c82000e005102080a4040019), (125,0x9403c01720a804c81c008203d01c00a4010007), (136,0x1fa0f4078036016a099038012408a005), (142,0x2920c005402000d004101c00a4040008), (148,0x148064031c0d00580248110010007), (152,0x1fa0f007083541a00a004c81f80e0060), (157,0x15f8aa814809483d01e00e106c03201800b504c82000f207003401800b005002481140820380180080014008), (158,0x7e83841b00d7068033c140060), (169,0x1b00cf066832411008702a812008a005), (187,0x38019008003c81a00c20570278124040005), (191,0x2520f006c033419208803801840a20480148064022005), (193,0xf407803841aa0c905e026412207c038010407e010), (195,0x7e83841b00d70678280122060), (201,0xa404a01900a8034016009204401c00a4010007), (207,0x1c20c906102bc1440990490244114010), (227,0x6ee0b003c01900c20510264122080030816009204202080f40600220100064022008), (244,0x5041900a8034016009204401c00a4010007), (282,0x2bf0440120061024810405200c), (295,0x1b00d00648310132088043815809c048), (334,0x1e00e80680324132088038015809c048), (353,0xa004a41e00c904c824410007003081600820290100064022005), (356,0x7e83d01b00d50668310128054)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d50038801ac00ea07cf04f981d741b7a0ee1065883a94074e096901a380d0c25da11330891824cc16f900d980d8804440dca0771035281c0c01ba097f003b81eb4001607af003e81a8c27520c17041381e74036a020b03e081f0c26260a7300f581024112a0413044b8103c1e96079303d281e1c03be07df006c80dc408de0c490588833ec02aa00fd00eb82a44004a00330020800b4002e036503a481cd407620e7103ae848c40f650155837281dc40d4a070304bf81eb4104e002709ee832ec194e07b103a484d0c1be607b301d884e5201b3078703ef84c4c0f82079d03d6801f40d4613a903528305c104e002709ee831f40f7e070103b8845f40ede070308b48084c14960d4d0045803f402b2025b0043832ec194e00f504e381ec40e92083b025780ce41e5a0cfb05b08036402a9020b80da81e7403620111037281dc40d4a0703006e825fc00ee07ad03d7801f40d4613a9060b8209c004e13dd08be845dc14ea033701f9807b41b321067062481e1c0f26116903ed830741ea200fd03d88329c1e5e074880f6c037422f6041f00a0406d60f3a01b1008881b940ee206a503818037412fe007703d68002c00fa06a309d48305c104e002709ee845f4036a0a7501f9810cc086e117b02378353422d101b58088803740dca0771035281c0c12fe007703d681e74186a078700d88002c0f5e007d035184ea4182e0827001384f7418fa07bf0380845f40ede07c103e184c4c0fbe0a7300da8331c0866046f067d845a404260a4b06ef83534011600fd00ac82a64096607f1012d8021c197600f504e380554164600d98422815ac041600d3006c80844228901b5835284ea40d4607c105398044401ba06e503b881c0c12fe007703d6830d40f0e07df0989806c4001607af003e8305c104e002709ee845f422f60da7004081d24011601010109832ec138e03710237815b40f620437029684d0c1246018303d9813cc004a05c1006d824bc1252032905be406c6022206e503b881a940e0600dd04bf801dc0f5a000b03d7801f40d4613a9060b8209c004e13dd0238806c40f8213130539806d40f3a02190663810dc17220d55049181e1c010204f303ef8022c020202c50497807b4197609c701b881ec4268607b3006a8036c15ee075c810cc1e7408e206e503b881a940e06097f02048224403d60f4b03c383b2c0d9a037104c5407ae0f3a007d035184ea40d4a0c1704138009c27ba117b020e8369c01020749008080ce419760f2d03d8406d60d4a13a90351806c40f820a73006e801dc0f5a047100888002c0f5e01270207806d2024f002f00f284c4c0dca0771035281c0c12fe007d035184ea4182e082709ee8331c086e117b008d802040202012680dac1e940f5e01e5035284ea40d4601b103e0829cc262607c3006e801dc0f5a000b060b8209c004e13dd03b881c0c082201b508bd8369c010212cf079481d24058a078703d880adc1e4601da80dac03740d4a13a90351806c40f820a73020481e4c0f4a002f03d78079400ee07ad02388044400fa0c1704138009c27ba0a1f008d807ac043207b300da82e141d720748810cc1a94275206a303e0829cc0f5a0471050f8046c262607c3037281dc40e06097f08be8337c140e1223024181f5c02ea0995025c81e1a03d701b1035284ea40d4607c105398037400fa007703d6811c402220a1f008d810240f260411037281dc40e06097f03d7845f40506027f03a481ec4036a0cdf07918488c02ea078680dac03740d4a13a9035181f0414e6040903c981044082607a5001781ebc03ca07c3003b81eb4182e002709ee81dc40dca070303d980a5404560b5b039a806d4007a075d01d883b2407ae09c708748074e033e06cc80dac014c036701d300e4406c601ba007703d6811c4022206e503b881a940e06097f03d7801f4104e002709ee831f40f7e070109d481dbc0d461177053a81f140282117b06cc810bc198e078701f982224110e079d00f2843e403620acf020583cac0f4a07b3001d80a54036609f306ff80a0c0e92090906a081d7400e20f3480d9c0b1c059601c9007a8271c0ff6022702b5406c60f5a06a503b884ea40dca0703035181e4c1d9606cd01b883f6c18ba09cb07d78487202830111037281dc40d4a0703006e825fc001607af003e81a8c27520c1704138009c27ba0da703a4805041a2e031d00f28077c0f3a07a501f9814cc18ea017186ae810da028306a309d481a94182e000b001384f74104e0da703a480cd4118e06e503b881c0c01ba097f03d7805041b2a0bd303ae803d407620d41017180862028306a309d481a94182e000b001384f74104e0da703a480cd4118e00dd003b81eb40f5e007d008080b14197600f503d8820841e5e099f06a08079406b2075d04e5837241f8a0135866b81eca022306e503b881a940e0600dd04bf801dc0f5a000b03d781a8c27520c1704138009c27ba026300f58369c063a0749068b804d402221177053a80cd419ee078700c2805c40d9a019f03c980dc41fb60735058c82b8424ea0d5b004e8040402770f3b03ae40446022206a309d481a94182e002709ee8209c04c60da703a4801f40f860e6f0080832ec01ea09c703d88208410320d51001781e741eae078700c28060c0d99013583d78002c01ba06a309d481a94182e002709ee8209c04c60da703a4807ac063a0d1700888047400ee07ad003e81dc422fa01410a018022c020202c5065d803d4138e02b70410820640cb2012303e18084c1aa205c900178060c0f39012383a481a94275206a308bb829d40246012504cf81e4c0f4a034b0787404460d4613a903528305c004e13dd04138098c1b4e0749037281dc40e06097f08be8047c026a011105e982ecc01ea0a7505bf84dd20223007d04138009c27ba06a503b8845f4275206a3004580404197600f503d88206402221177053a804e616fe11a2806ec01dc0f5a000b03d7801f40d4613a903528305c104e002709ee81dc422fa077f0131807ac1b4e031d03a48345c01ba011d091d804ec0271) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7703d68002c0d4613a903528305c104e13dd03b8845f422d200a7053a81f5c065a001e8053c4f74104e01b1000581a8c275206a5060b8009c0ee2117d08b48353422f609cf006c804440dca0703006e825fc00ee07ad03d7801f40f86087106cc845dc21f212e308888022c01fa00a70653803d4138e1249011b81d24102600fb04638021c15c6) (ReplayFast.packedGroup 0 0x2ab0e7104698227c0f66039303c38038c022611f68053c03640362))))
def a16 : List (Nat × Nat) := [(83,0x3e01e00c704c824010007002080a4040019), (108,0x1f00f004c82000e005402080a4040019), (110,0x1f00f0064026410007002080a4040019), (136,0x1f00f004c82000e004902080a4040019), (145,0xf607a03c01c20d805e02640e004902380d0032004), (147,0x7803401920c6054026410007903801540900410148080032005), (154,0x1e00e106f81f80e0056), (156,0x2bf04401880b504c822010a0500180080018007), (157,0xa004b81e00c005b02b80e0038018008001c007), (160,0x7c03c01a009904282000e006802080a4040019), (170,0xf006803001600af053028012208e046822010e08404001c00aa04101c00b804802000a0030010005), (184,0x7c03c01d20e406c03401920c405402200d0048), (216,0x1f00f004c82000e005102080a4040019), (217,0x8c83580ec05e02c015c08c016), (233,0x3c01c20c906102bc14409904902280e0010), (246,0x7c03c01d20c704c821410007002080a4040019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d03ae80edc1616129308cc843540f6607a502a582bac0456012100aac07540391014d841c81ffc104e11f908cd807cc029e09f700ad805741abd00a7801384f741f1200db099a81d72014b06e503b881a940e0606cd04c281dfc2362046f08f38067c1396098b039a82b842439009588bd8002c0d4a0771037281c0c056602af01558198404c6077f004a81eb4014a00a7039a80524029a006300e9405360f62000b035184ea40d4a0c1704138009c27ba0c7d03df81c040ee2076f03818329c01ea09c703a48440c10260819079f829d40f0e002f008983454151201f3002981fcc0ad5014983d881a8c275206a5060b80414021e07490881829d42626002f07898049e0fbe011305484043e0c2606c0804ac1dfc001605ff035184ea40d4a0c1704138009c27ba0771037281c0c00ce00850082800dc1d320a73011b802540e920b83067b843e2014f000b030281b940ee206a5038181dfc12fe007d08be802940f6200a708b48018c0ee2117d003e8002c0efe06e5035281c0c12fe0605005281ec4014e1169035184ea4182e0827001384f74021e0cdf03d98036c138e00fd08388197c198e012703c38288418da013183c98384c0f49012783ed83b2c0046040906554043e0ee2117d003e8002c0efe06e5035281c0c12fe0605005281ec4014e116902cc819a40bfe06a309d48305c104e002709ee8368c0f0e07db00878197c13921215007e80cb40eba0ca7053a80edc16ed010f83b8845f422d207db037281a940e06077f04bf817fc0cc213a903518331c085e110503278192c021e07c50204845dc1d96032d01094043e182e0a73003580044004601bf055480104036d00a7833480dc40baa046f08f38488c131609cb02db84872014b06e503b881a940e06077f04bf801f40d4613a9060b8209c004e13dd08be819dc014a10f906728366408be0e99053a810bc005e011b087481b3406e212228052c19dc0dca0771035281c0c0efe097f03308018c008a0055036682f9c18920787032583a7a0017007d035184ea40d4a0c1709ee81dc40dca070303d78002c00c6006700228013c00aa06cd03d682614232200a700cf811bc014a073504c582b8411220e99090e8226c18b609cb046a81ec416d2079d013f8476c0156117b062482f9c07f20e9f03c3402ae137612748053c002c00ce07ad08c881b940ee206a503818018c0d9a098500278017400c207af035184ea4182e0827001384f740e02076f03bf8098c014e047902338116c0f0e079307c08312c25fe086700a380534029201630172834f412b60c2906ca82f4c13a20e6f040b8205410060859039a81d74140a0749053a833b411d203b106de8345c1ee6023705bf8267c130e0f4f046882424072e00cf01c88324c0f6605050280832140f3900a783d781dfc04c6000b003381eb4232206e503b881a940e06006303668261400aa005d0030801f40d4613a9060b8209c004e13dd063e81efc0e02076f04c582b7c18ba0b87039a8476c24ea010109368466c0fde00a703ce80a140506027f03a481ec413e209cb0088822e4021e01230897844b4124e01268053c1c0418fa07bf03b781c0c0ee2000b003080174004e082709ee8018c0d9a06e503528261400aa0c5d039a84ea40f5e06a3003381eb423220263093a8040424da119b03f78013c058a02b7060b8476c170e00430022801f401560749019c814d4014e083d07c481d74157a0d5b01974029e0e9213a9035181a940f5a1191013181b340dca077103818261418ba0735093a8262c15c20b87056f8305c0f6209f104e584d0c1172117500918029c0f0e00dd83e184c4c1b1500ab83d681ebc004e08390512828140f6200db0098402960016006703d6846440dca0771035281c0c00c606cd04c280154009e07af04138009c27ba13a903518067c08de073504c582e1c01ba079d06aa8490401560101016280adc056a00a503a481ffc1072105b01438060c140900a5837281dc40d4a070304c282ee41d32088d0793802941e4900dd80058018c00aa06cd037281dc40d4a070304c28019c0f5a046f04c58067c0e6a0ae105c382b7c2322004300278011400ba006103d7801f40d4613a9060b8209c004e13dd063e81efc0e02076f006e845ec24ea01010162849b41faa02b508cd81d24050a027f03f781ec413e209cb045c8044402460787096782224024f111106c88475202470f110616822bc11aa011f847f8475202231191037281dc40d4a070304c281a8c27520c1705bf84b3c01c312cd03c3403760f5a119103d781a8c275206a5060b81b94198e043b01318476c023e1275032b80a0c04fe02c503a481ec413e202b704e5824440cb208b9005381f040f86131305398362c1aa2088d03c3805bc1e4e0f11046a81d74115e00d981ca84752014f06a309d481a94182e11770091801de0f8a12448005c01f40d4613a903528305c104e002709ee831f40f7e070103b8845f40ede06e503818002c00ee07ad006e825fc022201b1006c8029c024e045502378117c0f261169052581e1c183a0d4d03ed8022c01fa016d00ac80cb422f600f504e38260c22ee081300f981f140026008702b581f5400d6007503f581fec01be00e1039a8448c02d207b300a0c142416f90127805380364022200dd000581ebc00fa06a509d481a8c198e012708bd8050414e900a7806c804440dca0771035281c0c01ba097f003b81eb40f5e007d04138009c27ba00a701b8811bc02aa098b062e822440e6a0e990570807b41b32121d04e5843e202ab00dd003b81eb4014e046f01b88036403620111037281dc40d4a070304bf8002c00fa06a309d48305c104e002709ee831f40f7e070103b7805540f8601ed044d8366422ee0c4903c380fe40fb601b5007e8056401ea09c705b0807cc0412056b05038037c0f6501b58012836bc002208e9039a4055608de0371037281dc40d4a070304bf81a8c27520c1704138009c27ba0e99053a81024112e08910989800bc0fae032d03c980094002e07350627823a402a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa8908a88347401b600e3002981e1c0eba0735001f8227c0a920b3102a382ccc1b860445076f40296012a117b0005801f40d4613a903528305c104e002709ee831f40f7e070103b881dbc0dca070308c88470c0b320749041c8329c00620a0f05028018400ce005d002780154008606cd04c280294014e0735062e811e408ce045b03c381e4c0212) (ReplayFast.packedGroup 1 0x486194e00f504e381dfc0e9211030409820640a3a03bd074c829d4046a119906f8800bc021a0a8704c28071c0f66))))
def a17 : List (Nat × Nat) := [(5,0x7c03c01320800380104052019), (59,0x94811805e02900b0038010007), (74,0x1e009904001e40e006902a8104052019), (82,0xa003f41e00e104c82000e006902a8104052019), (83,0x5002000f907803a01b009904001e00e004101f80f005e019), (85,0xaa80f8054022810007903a01a00b003801780a403200a), (108,0x7a02f01760b705a8290132034), (110,0x4a413204d0248050010005), (112,0x7e83c01c20d006202440e004c), (135,0x13407c82640f205502080d4052019), (136,0x3f41e00e1068031016a09904881c00d005501c00c0052019), (143,0x7d83d01780bb05a8290132034), (144,0xddc57e2aa05002200fd07c83c01d00e006c03201840c0051026412408a04001e00e006102c015408404101c00c00520220100064014008), (145,0x7d83d01c20da06682f016a0a004f02641240910450220068010), (147,0xa082100aa04d0120050010005), (152,0x1fc0f006b03381800ae04001fc0ec07002080bc040011), (160,0xff07802f815e0a604701c00de02e), (164,0xa083e41e00e104c81f00f207002a8104052019), (166,0xddc14006603081800b40540288100055028013c09a044021010407e03801b80d405202200f0070028008), (170,0x9a83580ec05e02c015c08c016), (218,0x4401e00d0050024411808803801400600200088030010007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75d01d8830641cc6002709a28201410020a75019a832c42322095b08bb81f3c1852073501bf82054102e0bd3003181dc40dca070309e581ec401fe098501b88226c23a207930082800d400490105837281dc40d4a070304c282dfc0b8a0371019a83fec00fa075d01d880d940baa006300138031c105200fd00ac8283c01ee05ab017f8170417fa07b302a180eb412fa039904ef83c4418f204bd0661403fe275206a3035283fec004e0c1904148031c014a13450400829d4279607b108dc81d7407620e63040280cd41962119104ad845dc0f9e0c29039a80dfc102a081705e9801f400c60771037281c0c0046121f00ac8283c01ee0cbb02d580bfc1b7a07b305ee82e740a8607a506e380eb412fa01d901a480e6413be04cd0788831e4097a103903c981e1c205a00f581fc82ea201c7006300048173c004500a5803183fec018e06a309d481a941832082903d68037c001200a5053a84c4c0fae008102dd83dac003d00df87d18002a014b07ad00f08018c0d4613a903528305c104e002709ee84f2c0f620d07004ac30bc06360eb48019c018c0202007d035184ea40d4a0c1704138009c27ba0771037281c0c232200cf00198369c243e0c29069e81d24130a0371044d81cd4102a11d106d4801ee0f26003587658037a006706a309d484f74104e007d00318033c0f86117708c8803f401fe000b03528305c004e0771037281c0c22f60095001980294238603bd046380cd40f62007b03f58003c006a0aad007a846ac01c607e303ed84a1c0f0e0071078881d741c2e0cb103d9822bc045a023301178129c0f4a079301a18152408a20565024584824082a09928071c45ec0d4613a9006781f0c22ee08710082803f40d4a0c1700118009401c604790553804cc0b8e0cc6807ac1a940ee206e503818076403c607a503bf802cc12fe0e1f03c38036e0fb60ecb00124033e232200fd008081a8c275206a5060b83a6414ea13130017843a40fae0081008d8043422f6077f0058c2724143d00a588c880414020200ff003e81a8c275206a5060b8209c004e13dd03a4802940ffe0031067080edc010e0a3103ae801c401621177002981f0c034a10e8803dc00cc00aa02e30082803f4020e0101007f8025422f6000b003e81a8c275206a5060b8209c27ba0771037281c0c019600db00678261400f60a750017843a40236010d062481dfa00f705d701b881b940ee206a5038182614232206a309d48305c18fa07bf038081dbc01c60087040b81ffc1362074901de80cd401a6036503d98435c1c2e007b03ae820d4017500e3835184ea40f861177037281dc40d4a070304c28305c00d6007103e781cd40eba002508f980edc0f260ecb00528037e02f20787067b81dfa01b7005500658464405c60105004a845ec0016007d035184ea40d4a0c1704138009c27ba070103b881dbc0dca0703040e81f5c0fb6128708bb829d40f0e0857003881d74076e0e17005281ecc23860cf704d881dfc04be0e7c8067c032c232202e3007e804040d4613a903528305c18fa07bf038081dc40ede070300118007c1ab20793022e8033c22ee0a7503e78021c102e07ff03a48440c077a09b10875803560f6600d3816880b3c233500cf808081a8c275206a5060b81f0c005e10e9008d8043400bb025303bf400ce2322005501718041401fa0101004a845ec0016007d035184ea40d4a0c17041384f7418fa07bf038081dc422fa076f03818019c006611690031801740f6600df006a8033c0eba03b700528470c0f6200cb08cd80b3c147e09b10144809e4103a085b0011833a41ab2126f0068c215c136607cf08a14032e0fd207d9001583a4a014b074903ff843541461005d83b8845f40016117b004a8019c0066116900318464400aa02e300828040401fe007d035184ea40d4a0c17041384f741c2e075d00698032c00ba007b870b81d740b1a1191035184ea40d4a0c17063e81efc0e02077103b781c0c238603bd03d8837c40ac6052702a081e9403b2003d0029800bc0056117708cd801c424de0c228033c034401b6006183ae8385c0f65003381b881b940ee206a503818261400aa02e300eb8070c02c2010500808025422f6000b003e8209c27ba0c7d03df81c042752076f035181cd400c207b3006f8035401c600cf03ae80edc00ce074908e181ec4014a0063003d800cc0082004b0017800ac06ca1177053a8466c068611f3051f81e940f2601a30113804ac0399007b88bd80254001613dd0413801f400aa010100828070c00ce074908e181ec4232202e3035184ea40d4a0c170013831f40f7e070103b881dbc0e06007b09438021c102e09b101678466c014f07e90749401ee0eba03b7047480dc40dca0771035281c0c130a00ff035184ea4182e007b01bf82f740f4a01d90029800fc0fa6036508bb829cc066a012701928342c0f0d00a583d88037c11d20371037281dc40d4a070304c28067c18ba0c2d009081dfc08f2078703f083df200cf075d01db823a406e206e503b881a940e06098508c881a8c27520c1703ff800c421aa008705758176c238605bf030782f740f62019f061681e940efe078700ec828da00c31191003e81a8c275206a5060b8209c27ba0e1702c681d7402b6005d83a481ffc00620d5e802ac025422f6000b003e81a8c275206a5060b8209c004e13dd063e81efc0e02077103b781b940e0600a503d8820f401ea0a0f05028018400ce005d0022801540d9a07ad04c284644024207b3070b816340eba00a7039a8067c11d20c5d03bf830b41c3a047900ad81e1c0f26074900848053202b70735047481d7401ae0771038180ef40ac60fbd029f8232c0a02038d05d380c9419da11308090c1b940ee206a5038181b34130a07b1041e831f40f7e070103b78036c019e073508cd8067c11d20c5d016781dfc185a0e1d023c81e1c145e07930084826c405ce0a348052c025422f6000b003e81a8c275206a5060b8209c004e13dd063e81efc0e02077108be81dbc0dca0703005281eb400ce000900f0802140241) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x792801ac3fec00fa006300138031c0d4613a9035283064105206e50731802942322134508dc8256c100a0815040081d7422ee0a7501d881f3c066a0cb10071800d40f5e000b018980794220e0303076981ec40f66111104ef8272c135a04d703c3825a4031e0ea5001280c6c028600ff871081dfa006b06a307fd820a4018e06a509d4802942372) (ReplayFast.packedGroup 1 0x121800580c4c03ca1107018780c0c1da607b103d9802940efe00ff097c804260f0e010584d581e4a014b06a309d481a9418320829070683b3c23c6))))
def a18 : List (Nat × Nat) := [(25,0xa083c01c209904001c00aa04101e00a4032011), (26,0x2500f005a82640e006802a8104032011), (42,0x2800f004c82000e006902a8104052019), (46,0x2500f0068033c1880a804c82100e004801c00c0052008), (48,0xf907803a01c209903f01e00e0036), (51,0x1f20f00740384132078038010407e02f), (61,0x7803381840b5051026412408a04281c00a2011), (74,0x7802d413208503801840a2011), (82,0x8804001fe0fd07803841b00c9060028013208103c81c00c00290100044018007), (83,0xa081f40aa03c010007402800c), (88,0x11007403841b00c9062021c0900300100044018008), (101,0xa081f40aa03c0100074032011), (103,0x2820f0070836013208403801540700300148080032011), (104,0x4701c80d4069032013808402e013808803c00f), (105,0xddc0c205101fc0fa07b021008803c01c), (106,0x37703f81e00c205101f40f6070021008803c01c), (109,0x110078033809a030010004401c008), (111,0x7c03c01c00990380104052019), (113,0x1c209903081040600190088038018008), (122,0x2980cc064831410a06c02e013c09a00c), (127,0x2900f006401c00d005802a8134022008), (130,0x2000ff07803841b00cd05001c00c004e), (132,0x2000ff07803841b00a0038018009c04c), (144,0xaa814808803e01e00e106c030015009904501e40e006802a810407003001480800320110060028010007), (173,0x10007f83e41e00e806c02d816a0a804c82440f007002080fc05c029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb68020c1ecc0062066b00f080194002a076501b980ee41bc208e7039a8168418b208f3046c8236c1ff61191048181a8c275206a5060c820a40ee2117d03728290c1ada057d06ea81ebc11f6053101808476c0efe004103ae80f2c115e09150488841b409b6018b00fc807d408aa0247097d81e4a008307b3018081cd40c2e0069080f83d9411760793022a8136a0063001503b280dcc07720de1047381cd40b420c5904798236411b60ffb08c881a940dca002b00208290c00610041800a81d9406e603b902d0831641bc208e7039a81b940d4a08d9001581ecc01ca08f307fd84644096a04bb00208272c25e6075d003a8030c0eba006903c38063c232206a309d481a941832003503c9811540efe0063002a401d6052e02a106544018e0efe01e3035284ea40d46004309d2841c200ab0829005b830c402be0f088020c12d40f0e0735007281a8c275206a5060c820a40dca08bb04b480f0c0eba00c30034800d40f2604c903d28310c053e003d0060830c4101208010950400d610520175013584ba2006307b3007281684120606a309d481a9418320829026b8134c18f608bb03c98060404d60231001880f0c0eba00c30974400c60f6606a50372822bc1d2a091103d2816040afa051d03d78032405f60295017980be41c51002b82d080dcc07a203c704b48290c1dad0015835184ea40d4a0ffb060c81dc40dca070300638009c00c6007d001a802bc002a07af000583a5c03ca0263018580c0c061e0ed3015681dfc0f6207b304bf827841d9e078703ed801540f86033508bb8029400b2002b080b8014c0eba003f01d880d92005700cf07fd8009c00c6007d000a8002c015e0e9703d780c3c061607b10769800d404c6077f04f081e1c0fb6030303d981a8c275200c700f280ab41d9e005503e1845dc014a0159007e8022c222203350463838340f2606e503b881a940e06097f08c8845ec183200410018800ac20a200d703d28132c13d20e250254812ec00ea03f900d082bf4086608e5096a8472c0eba118f01a18154c19c5007583c381a8c275206a507fd8306410520c7d03df81c040ee2076f03818377c13ee0fb3040b8053c01ee00870773801c400ea073503ae803a6068611ec806bc1a8c275207c308bb84444066a08c70438824240f6606a507fd830640dca12e1087d81d7400d603b10752832c40e6a036501ce825bc13be03a3065e4033e1ff600270031801f4002a000b005783a5c0f5e030f018581ec41da60035013181dfc13c2078703ed80c0c0f6606a309d48031c03ca02ad0767801540f861177005280744037e0e0d03c981b940ee206a50381825fc0552117b02e682dfc08de05c508828272c198e01b7026581344025a00410033c07240f49005583ed846440d4613a90352830641052077108be829d42626002f01968084c022609c902e682a540067110500db400561ff600af08c8800d422f6007d00318009c018e06a309d481a941832082903b881c0c077a0033002a816ac05620563070a81ec4107a02ff007b81ecc00ce0cdf070b83ef40a82073503ae8056c0f4a050101ec80764007a0015074c829d42626002f03eb80cb400a60ce9004683312002b07a503ae81a8c275206a507fd83064105207c3043880cd422ee0071094282df4002a116701b280c6c0efe0125091c842fc010e08150674400ce015e0ffb001a845ec00fa00630063820a4019e003307a18052423850033835184ea41ff600c70414801f4015e0063006781f0c22ee08710171803f4020e010101de84644006a117b0352830640f6202a7041e800cc0b5602ff02b181ecc0a8a054303ae801c4007200870942802dc102a006700ad8035c19d20d590873402be006a0063001383fec018e06a309d481a941832082903b8845f40dca070303d68037c03c200e9005781f5c0fb60a7503c38025419ee0d0703bf81ec41706118b02df84dd2015f0ffb04148018c006a00e903d680784001200df08bd8009c018e06a509d481a8c015e0a75004a804441a0e07b08057c002400fa0063035184ea40d4a0c1903e081f0c2626002f05398049c21d20787008d804340efe0a1f0231802ba01d30ffb006f80ef40f5a117b003e8009c018e005506a380c3c062e098103d8400d600c6002707fd8031c0d4613a90352830641052003500468022c020200e903d68037c03c20d4703d88041402220a7508eb84c4c0236010d0090846b40f0d0121837281dc40d4a070303bf825fc275206a300318022c0f5a0ffb006f8009c018e082900808351c0f62008d00828044414ea0e990484814740496007d060c825141b02017f03c98007c257a0c4d01618227c0bb2046303d981cd41aea0c0b0627815cc24f90111835184ea40d4a0ffb060c820a4012a0f1505c1404161ff600df00138031c1052006303d68351c0f62051d01de801f40d4a13a90351820640fae07db0507845dc14ea0787078b80c3c062e033509b682e74202e075c8074c00d402020ffb003e8018c004e00c7035184ea40d4a0c19041481dc40dca070308c880444103207d703ed8283c01ee0a7503c3803a419ee012b03d981dfc0f5e0e97066f84be4061e01048088c3fec2322003500808022c011a007d00318009c018e06a309d481a941832082903b881b940e060121074c829d423ae12cf001780bb40236078703bf825fc08be0d81021b81e4c112a08970207835640f4a037100888227c03b207b106278014c107a11b7039a800f401ee07af01de82fe20243003500a38040401160ffb003e8018c0d4613a90352830641052077108be81f0c22ee0121009581e1c0266016103d98058c029a05cf00fc4058e0d4613a90352830641052079307658478a02c30063001383fec018e10cd05c181ec402bb083d017f8283a029b0cdf093c404ce0efe01e3007f404ae1ff61191001a8040400c60027006381a8c275206a5060c820a40ee206e5038183cfc19ee083d06a381dfc141e12f9017f8438202431191003e8018c004e00c7035184ea40d4a0c190414804840f5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b00fc84d6c1c8212a5008a81dfc22f60dcc8018c00540eca037301dc81a940dca0de102d08236c11b20c590018819ac0082005581e883f0a0083001503b280dcc077205a1062c800c40c32006506f08239c0e6a08f307fd846440d4613a90352830641052077108be81b940f660041025a84bcc0f0e075d00fc8030c00d20075005e80cb42562) (ReplayFast.packedGroup 1 0x20c316418ee003103d883fec0d4a06e5002081e1c1e2212f705d04010600ca073508c881a8c275206a5060c820a40ee2117d037281c0c0cba))))
def a19 : List (Nat × Nat) := [(10,0x7802d413207002a8104032011), (21,0x7f83f41c20d806082fc16a0990490230114060), (24,0x1fa0f0070836016a0990380154032011), (25,0x15408003841b00d406802800e805802a8134088014), (26,0x5402400fe04f02680f807003701780a4022008), (32,0x2000ff07803b01c20d806803041780b805a828013209004601c00c205502000dc032011), (42,0x2000ff07e83b01c20c105f82d4140099049023011407c), (51,0x15607803580ec07002f016008c016), (116,0x7f835c16e0b50578298132036), (136,0x11007e83e41e00b504c82140e0061010006402200c), (166,0x1fe0f907803841b00cf06482640e0060), (174,0xa003000fe07d02080e0032011), (177,0x2200f006701c009a0290100044018007)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a304798239c11da1301039a4005e002a0765048180ee40d4613a9035283fec1832082908c880dcc002e0057025081244093e07af03d281dfc019202630176845dc14ea07c50011800ec024a0ae304ad80b14154202b5015c800440b5e029909b14005e002a076501b983fec232206a309d481a941832003103d8800640f66001702d4816bc0f5e00c900f2809fc003607930022845dc14ea00230024801c400eb09bb04ad401c6066a0ffb000a8008c0f6207af013f81d94120603b9035184ea40d4a0c19041481dc40dca070308bd8098c0efe097f067b80d940f0e0a2f086b8081c002605cd02df82dfc004303f705fa4004e0fb6001303e28444c00420115087f401160f5e027f00f280324232206a309d481a941832082903b881b940e0607c3098981f5c008a077f04bf8010422f60071022f806040f0e0a2f0965401c60efe06a509d481a8c0f820a7303e181ebc01920a1f068c84bc400870b8503d24010613760080800dc00c40f62001503b28005c0b5207af013f807941ff600c902d7846440d4613a903528306410520771037281c0c0086001b03e081f0c005e07d70539801140efe097f0204835940082043708bd81e1c00df03ef06a84011623ba1152800dc3fec006207b1000a81d94002e05a903d7807940086037309d481a8c22ee0023000d4010e0d4613a903528306408aa045103bf8098c2059002383b28240c00d60071039a82aec0eb9001b89d481a8c0d4a0a75019a845dc006207b1000a81d94002e05a903d7809fc03ca0ffb0064816bc003207b301b984644120603b9000d81cd411ce0abb062b81d74079e003907eb4006e0f8a07af013f80794019206a309d481a9418320771037281c0c015611db0008845ec0efe0cc704bf8102c080a036503d28435c15460e28800bc00640f66001503b280dcc1ff6119101dc81a8c275206a5060c820a413860c5904798239c25de0735000d8010c008a001708bb829d40f8a0011004a8012408ba04d5026481e9400760075004c8202410160023004582aa400de0082803ac1cd4002207c5035184ea40d4a0c1904148026c154a13030037c0494025e006988bd8331a009306a503b881b940e06007a800bc01140036001503b280dcc138608e7039a800640f6603b9062c84bbc11e606a309d481a941ff60c19041481f5c00920793000b809ac1ab2005f804d84c9a0093131303e1801140086001503b2800640f66037301dc8316425de0ffb08c881a8c275206a5060c820a40ee206e50381811740092075d00618021c017e11d706218046c021a07a5064081dfa00930043022e81a94275206a303e0829cc0f860045000a81d9406e603b9062c83fec23220c1903b881b940e0603cb01e180cf40092077f04bf810241be60d65021b82f5422f603ef08eb8451a009306a50372806440091004580218006c002a076501b98270c11ce073504798236411b603b9062c81a8c275206a507fd83064105206e50035801a400de1177053981d740fae03cb01e1801141ab2002303c983bac08ba077f075a8012612ca0185045783c440f0d0045801784c4c0f8606a5037282a64248e005e8021c006c002a076501b98270c11ce0735000c81ecc07720c590977823cc11b208db035184ea40d4a0ffb060c820a40dca10710021801240186075d01e580f0c008a00790035845dc0f8607d7054c8404c00bf011303bf81e1c08be0f110027c4bdc115d004587fd800540eca037304e18239c003207b301dc8316425de073509d4823cc003606a508388010c0186075d006481ebc009200c5004d8022c232209030351830641052004508bb829d400220335004c830ac101203a100418013622f605628022c022c232206a309d481a941832082903e081f0c262607d7054c8404c228e0a7306bd8044c0efe117b03c38007608be0a1e800dc00540eca037304e18239c0e6a001903d980ee418b212ef0479800c40f620ffb08c881a8c275206a5060c820a40ee206e5038180194009a00450027800740086005b000d8005c0022079308bb829cc18f607c309898017c010e11d708d68046c021a078703bf825fc1b01005f835184ea400221177098981f0c06e6001703c98344c0d4a0a7308c883064105206e50591801a40eba03cb01e183bac136e077f01768400422f6026301468358c0f5d005b8414800840fae12c500634010e0e6a1191041484ea40d46032d0962801d2003b070303b781dc40e020c7d03df8016c006207b1000c81ecc00be00d3002180134002a076501b98270c11ce0735046a80ee418b20ffb08c88240c0d4613a9035283064105206e5000e8081c10ca018f07658061417fe04c903bf822ec12fe004103e1821c4066a117701b2801ac224a039f01ce81ffc0516083f00438027605c202d88020c1dfc0d4a13a9035183a64259e117b06b24007600b60043002f8013c009a0065000a81d9406e609c3047381cd4003207b301dc8316425de08d9046d83fec18fa07bf035281c040ee2076f037281c0c0f0e0f1104d6811a425ee109d0828822ec0fda03c306cd81d7404520069000e813240f4a0c43014f8066c15a1001d839a83fec00d207b3041481a94275206a303c9843c402f2108700598027422f611b8800cc00c40f62001503b280dcc1ff61191048180ee40d4613a9035283064105206e502ca8347c1ca20c77062c81d7411e6073501e980f1c01860069003a8006400ca001d006380084008207870788811a42139004180c783b2c099a0bfe800ec01940d4a13a903518005c0022001d03c9845dc1a2609ab03e184c4c0f0e0a2f0963400661ff6001503b28165412060c7701b980ee418b203d3068f81d74018607350034801d41ca208f308c881a8c275206a5060c820a4209e00cf000c81e4c08ba04cd002081352019f082900118031e102a080b0060c021c015f009d004c401d60e6a1191035184ea40d4a0c1904148022c0136032d09518021a00c70809075740106002a0765048180dcc07720e5104798236411b60595068f801040eb9) (ReplayFast.packedGroup 2 0x6a503b881b940e0609af02ff8462c06ca0ffd0508830ac0a2a05e3001dc0e7c006308f908c34006e1ff6001503b28005c0f5a13a9035181a9414ea0095000c80ee412060ae30064845dc03c20065060c820a40ee206e5038180d6c00460c6f04e181ecc0abe0307015a82d54058a078704ad8022419ee05bb040a83fe40efd0019841481a942752))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b9048182b8c1ff600c903d68078400460c6f04e181ecc060e004504ad8092c058a09fb015a841cc0f61004583b2831bc0f6607ad04e180c1c18ae0335048180ee41ff6) (ReplayFast.packedGroup 0 0x57835284ea40d46061305ec82e0c0aba07b1083784d8c13f6024b093b401160eca))))
def a20 : List (Nat × Nat) := [(9,0x3a01b00cc064824011006c02e01540a004f026812006002600b0044010007), (11,0x78038416a0990380154032011), (12,0x3c01820b103c81c00d006102800a4032011), (13,0x3c01b20b504c81e40e006802a8064022004), (14,0x7403841b00cd064831010e048), (16,0x7e03e01a80c906282f01700b504c82140e8034), (17,0x7802d414007002000a404e007), (24,0xf205f82d8166032), (29,0xf205f82cc12e032), (32,0x7c02a010007903a01a00b003801800a4048008), (33,0x5e01f00f006b02000fe07903a01c00aa038), (34,0x1e00e006c02d41600a004c82140f207003401540a00400100064010007), (36,0x78033816a09904281c00a2011), (38,0x10007c83d81e00d805c01e00d2029), (39,0x2000ec07083601a00cd05d028013c09c049023011404c), (43,0x3e41e00e006082f01700b5054026410a07903801a00c2055028010006002e0148080032008), (45,0xaa811005702a012005001f00e005e0290088038014008), (47,0x44415c06e01f00bc04c00e), (49,0x12e05700f806002f0130094022007), (52,0xf006c034018c09903801a4090029), (55,0xcd064831415008403400e006002900a0030010005), (58,0x3e015008003c81d00d005801c00a404c008), (78,0x9483f00fa07a03a01b00b803c), (87,0x9482b807c03001780a804c00e), (96,0x5702a007c03801800bc054029013009001c008), (99,0x2b815003e01c00c005e029013003801a008), (103,0x11005702a012003e01c00bc052026010004401c008)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7710381825fc005e131303e18092404960a8700298046c007e005d087b810d200d70985047980dbc18c50057800f8003c0fae002f098981f0c002e07ad0032800540eca090301dc81a8c275206a507fd8306410520771037281c0c02fa006b04c2823cc06de1029072881ecc043e096d012384d2c150e002503bf8044c262200568035c005c0f5a017d07fd8007c0f5e00c9035284ea40d46000f03e0829cc0fae002f098981f0c03c20065000a830641052077108be8084c20260247004580b041532077f008981e1c007a023d06be82e24044607a500d482d2c016602bb033780ad2007b076501dc80c440602106f018481ecc00b2003d01b480f4418b10059848180db41f95003d83b28240c18ee073507fd81a940dca101104b7822b4078e108504ac83a440112075c800fc1a94275206a3000781f0414e607d7001784c4c0f86001703d68078400ca001503b28240c07720ffb060c820a40ee206e503818007c048e0059004582a64248e0d7b008981dfc0f0e097f0251836040f26017d001c801ac012e034701b480db401360083039a84d8c137200c303d98014c043e003d04b68301c048207a5018081ec403f6114d005b4020e0eca07ad003281e4c02fa006b00f081a94010600bb076880e24071603e4804dc3db409de009a805dc1b940ee206a50381825fc0f5a09c5089c810440f4a09a10106807ec0f6200b784a28402a01370f6d004cc45ec24f50097800a81d94002e07ad00328007c048e06a509d481a8c001e07c1053981f5c26260ffb060c8491c0efe06e503b881c0c12fe002f03e182a640226078706bd8128c1b02079300be801ac0072008b00f08240c0772082904e18316411b608e7047681cd40106008903ae8484c067a03cb03d980d9405fa0333069481ec2011300c304fc4020e0f5a017d0032808f41afa0fef011181e9417ca07b28035c1eb40b3605ad04fd81ec20073036f023182fcc2501001f835284ea40d46000f03e0829cc0fae002f098981f0c002e07ad0032800540eca0ffb060c820a40ee206e503818007c130a08f301b78004418ca05ad03d8800e4004a09fb098884d2c150e077f00898015e25020786801cc05f40316104c800fc1a94275206a303e0829cc0fae13130032830641052077108be81b940e06021300fc8096419d20f6b00c883ad40f0e07930136828840946017f08bd834c424f6001b865b81d72002308f301b78376a001f001703d68078400ca001503b28240c077206a309d481a941ff60c19041481dbc0ee20c7d03df81ef414be0a5d053481c0422fa06e50381845dc14ea08c7019a80254003607af000f816b40106005706ed80f9406ae036901b684204002213650604841c42346078703e881f34001e07cf039a84d8c0fc607d9067b80f24078a00c3057e841440efe11c501ff8366c027e0ff300a5802ea0023001503b280ee4003607af000f816b401060ddb01b48240c07ca108101ad80d1c002e07ad09d481a8c0d4a0a75004a80cd422ee0ffb060c820a4011600bf005e80164048e076502d681f140f5a01e1003281a8c275206a5060c8301c05fa07b3063b83adc079a073503ae8004400d600c3001c842fc016e11ab005d81514038a0c2b0304832320107001b03d7800540eca001f02d68005c0f5a13a9035181a9414ea009508bb8078400ca090301dc83fec1832082904798239c11da07350008801ac209e024700458026c05be007b04cf82e0c0a4e052303d88301c03ee02fd03d983adc0112008700418030c22f6075d063480d6c1615008983d981ec40e6a077103818205c10120813004b8026405b20cfd01e98160c0b0a05750583401ee018a0974800fc006c0f5e001703d684ea40d4606a5053a8025403c20065000a81d941ff60829000f8236c11e608e7039a8413c048e023b04fd807ec1afe07b0800fc006c0f5e001703d684ea40d4606a5053a8025400ca001503b283fec18320829002b801ec06b60089000f8091c011609fb005fc1ec4017e13ca8044c01ec06b60357000a84ea40d4606a5053a8006c0f5e0057000b81eb4012a033504638078400ca076507fd81dc40dca070303f181f6c15fa078701ff833dc0efe008901238050c13f60dfb03d8802fe22f60da08044c1dfc003607af000b81eb4275206a30352829d4012a117700f0801941ff60c190414830241f8207cd009f80944028a09fb08d5836d200f7001509d481a8c0d4a0a75000d81ebc00ae001703d68025422ee006503b283fec18320829063e81efc0e02077108be81dbc0e060c6f063281ecc0f6209fb00fb8091c05d20c0908d18003c103a081903ec8034c05b50057819a8231c0eca090301dc81a940ee206e503818261406de05bf062b8270c133e0c2b047c8156c0b7a115f0022c0e7c06c9001b800b81eb4275206a30352829d4012a11770032800540eca0ffb060c820a40ee206e503818006c04c6077f04bf833dc0f0e07db002283f64163a08f301b78226c048e0daf022c8058a008b0045000b81eb40dca070303b881a94275206a3053a83fec0036026303bf833dc0f0e01f503ed825fc22f600c9004a80cd422ee001503b28240c07720c19041480ac40602031103d9831dc0e6a0011003584d840116015900438205c13320b7f0763830dc06b610288022c1b940e060771035284ea40d460a7507fd8006c04c6077f067b81e1c002e07ad004a80cd422ee0065000a81d94120603b90414823b40b76118b07ec82844185605e304a6801e20037001503b280ee4275206a30352829d412060ae307fd80324002e07ad004a80cd422ee01e100328306410520771037281c0c0032001b002280dbc00ae05ff08c582844185605e304a6801e41fb202b503c3833dc1e72077e803cc1d940602106f018881ecc07ca0e4d0038c0f1c230d0057800a81d940d4613a9035283fec1832001703d68019422ee0a75004a800640036004501b780ee412060ae30064807841052131f098081cd400ae02b50180841bc181e07b2802bc1eb40eca090301dc8015c1ff5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb500418102412fe002f098981f0c120603b9062b839440f6612ef004b8046c23ae0a8d05448014c007e09c505918021c164e038303ae8310c1fc607a4804bc1a94275206a303e0829cc081206e503b881c0c12fe07af006481eb400ca0517021b8320422f6034d03d28271415b20b2301c180b14228d0083835284ea40d4607c10539810240dca) (ReplayFast.packedGroup 1 0xfe1832001703d68019403c2000f03eb8007c0f5e00c9002b81e4c0f820a73075381dc422fa07030372800540eca006b0109806640322))))
def a21 : List (Nat × Nat) := [(7,0x7802d413207002a8064022004), (8,0x4001f20c105a8264122040), (13,0xf006783241840a6051026412408e045021c0e0036), (15,0x7c83c016a0990380154032011), (28,0x1b00cd0648310182099048822010e048), (30,0x4a01e00cd05a826410e08103c81c00c20400180090032008), (31,0x55408803c019a0b5058028013208a04001c00aa030014806402200a), (34,0xd805f82e016e0b30500264128088), (43,0x7802d413207002a813c032011), (44,0x1fa0cd06082d413a099), (53,0x19e0cd06103041440990490244114087), (56,0x3fc1e40c105f82d8166032), (60,0x7903c01780b805982c01020790380184080032), (61,0x9402a006a0300148098032008), (65,0x5841e00d0067832413208e03801600aa04801c00c005202000c8030010005), (68,0x12805400dc06002f0148090032008), (76,0x4a01e00e9054029c14408701800a4048008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x77f024c80464031606a509d481a8c0f820a730989801941ff60c190414800bc007e005302df8007c0eca08f3002bc0dbc138500538296824240efe0499037281dc40d4a070304bf81e1c06720ffb08be807e41d8e008b0004845ec0eca0e6301dc80e6c130e0def046a802041a6203e5006481d741a9207ae801fc1e740f0e010b03bf812640dca0771035281c0c12fe011909d481a8c0f820a73098983fec22fa07b1083783c6c05fa020d03d781d940f6613370292800441bfa129f00fc845ec1a66075c8017c0194001a079d019c81a8c275206a507fd830641052077108be8173c0c220f2d00fc841bc001207af03b280efc0a4a090301b980e6c005b08d504e14005e0f0e018b0032800340f3a06a309d481a941ff60c1904148005c0b9e0239012284d6c1bbe07b1041183182002f078700c581f5c001a079d019c81a940dca00170016800bc02b20009065081d940f6203b904818168c0a5a039b0470823540af209c301f28130c06d20e648017c062c0d4a13a9035181f0414e607d70032800340f3a0ffb041481dc422fa021302ec8007c0eca090300074007e06720ffb003e80c341f460f17018781ec4077a052506f8833d426be092b07a04005e0f0e018b03eb84c4c0f860065000681e740d4613a9035283fec1832082903b8845f41f760a8b054c83284042611f103d8817641212052d000781d9400fa0d3d07d183c5c061e117b000ac0ef41be1000f835184ea40d4a0ffb060c820a4000203b9000d400360d4613a9035283fec1832082903b8845f4002a076501dc8240c002e07ad00328003c0f861313001781f5c001a078700c58044c150e0a9908f58084c0bb2001b847984d92001b001f03d78003c0fae002f098981f0c002e07ad003281a8c275206a507fd830640036000d00c58044c150e0b1c800dc1c0c0dca07710352800540eca13a903518003c0f820a73002b81e4c00d6001f03d781f5c262607c3000b81eb400ca03b907fd830641052117d018880c0420de003d03d980164011611d707538084c0236010d075a825fc08120d8107e680d6c206d000d802b81e4c1ff6001f03d7803240d4a13a903518003c0f820a7303eb84c4c0f86001703d680194002a076504818306410520771037281c0c0036008b01608491c1af6077f04bf8113c15960d810006801740f4a035508bd83bfc1775001b838181b940ee206a5000a81d94275206a3000781f0414e6005703c9801ac1ff6001f03d7803240fae1313000b81eb400ca0c190414845f41d4e021300c883ad412fe0409000d800fc068e035b04e283efc02fe117b01c18020200370829035184ea40d4a0c1903d68019403c207d703d7803240f820a73075381dc422fa07030372801ac0426019900c883ad40106097f001784c4c0f8608db046c8239c11da0735000d80234058a11d700bf8014c02360493028b8268c0f4a117b00fd808fc056d001b835281dc40dca07030043802241646001a801fc3fec105206a309d481a94007d) (ReplayFast.packedGroup 3 0x78700c581a94275206a303e0829cc0fae1313003280ce41832082903b881b940e06098502df816ec11e6036f01cd8315c1fd208cf02e081e9416e20295010d8091c049602f7017980094010e05d1004984c44164610ca8017c1ebc0d4613a9035283fec1832082903d8816c409fa03db047980dbc18ad001f81dc8005c0f0e018b03eb84c4c0f860065000681a8c275206a507fd83064105205a902c78166c0f6607b1000f842441efe004b054d4007e0f0e07b100fe81e740a4a049b035284ea40d4607c1053984c4c1ff60771037281c0c0216011903bf825fc26721337019e82254067e075d021981e940186117b068184ae2002f0017018b80c440eca05ad03d74005e001a079d03c38005c0216))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x417066e81fb415fe048708ba8253c19f602b7080c845ec04c6039b066381dfc190e042506f984da406d2036d04c7400960f660ffb00648240c0772000d03ce80014002e) (ReplayFast.packedGroup 0 0xfe044a020100ff81e940f26119b024783e84067e))))
def a22 : List (Nat × Nat) := [(6,0x3c016a0990380154032011), (7,0x11008003c01820bc05a82641220700308134032011), (10,0x7f83e41e80e806c02d4132078), (11,0x1e00cc05a82641020700308064022005), (13,0x11008003041780b804c82440c204d02000c0022008), (15,0x8083e41e00cc06082d41320700308064022005), (18,0x3f81e80f007003301820b504c82440f20700308064022005), (22,0x4001820b50528280132040), (23,0x8083f01f00f0070030416a09904001c00c20580268100040011), (31,0x37715502f00fe07e83e01e80f006f03541840c105e02e016a0a204c8250124090045021c10808003f81f00f2070030817c0ba05a02c01580a8050027013408403801800a404402000c8044014005), (43,0x4001820b50580264122040)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2588 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2588 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2588 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2588 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 13, outRef (256+i.val) < 2588 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 269) : outRef (i) < 2588 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 269 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 269 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 269 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 269 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 269 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 269 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 269 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 269 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 269 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 269 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 269 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 269 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 269 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 269 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 269 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 269 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 269 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 269 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 269 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 269 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 269 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 269 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 269 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 269 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 269 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 269 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 269 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 269 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 269 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 269 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 269 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 269 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 269 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 269 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 269 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 269 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 269 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 269 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 269 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 269 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 28, newAt (2560+i.val) < 269 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2588) : newAt (i) < 269 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_20 : i < 1280
  · by_cases hp0_10 : i < 640
    · by_cases hp0_5 : i < 320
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
          · by_cases hp3_4 : i < 256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases hp5_7 : i < 448
        · by_cases hp5_6 : i < 384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases hp7_8 : i < 512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases hp8_9 : i < 576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases hp10_15 : i < 960
      · by_cases hp10_12 : i < 768
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases hp15_17 : i < 1088
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases hp18_19 : i < 1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases hp20_30 : i < 1920
    · by_cases hp20_25 : i < 1600
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases hp23_24 : i < 1536
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases hp25_27 : i < 1728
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
    · by_cases hp30_35 : i < 2240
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
      · by_cases hp35_38 : i < 2432
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases hp38_39 : i < 2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases hp39_40 : i < 2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8220
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8220 < 269 := by omega
    have rr := routeEq (i-8220) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8220+(i-8220) by omega]
    change Replay.Sat f (wantedMask (i-8220))
    rw [ne]
    exact good _
