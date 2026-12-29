import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x5a5721f8d854a4182330c6865832d71b86049351da8ecd1967b83da8ebd02e8151d81e978fc8180f0a0503b81dbe351ee41f20f107683a4f6e7b20730390f5a7ac07109984d427113f9468a501ba28e1460a2e1b50da06c87683b21d88ea47500ab055029c33819b else 0x47524658188eb5fe71c8fea7ec5b1a075af88225aff1c4ebcb0c3af9d99c267c93e39f15ae9c9d6bbb5db8e04d259613509ba53829794b96ba52d5ad71bd82ec1219e8d016143411a4b04c7743b95f82c75636b525a88ed962fc99e402d6569e1ee0f5ad316961ea) else (if page < 3 then 0x86fc86a42dcb0e5271d23ef1eb1bb0de06f637c1c68e123990dc886c327908206102c428407107101441023811a87104642310da08b045619fca3e39a839436d5e7ddbdf7970fc04e1a7453a0cf97dd27559f8cfb4e7bb39d909d267a3d459f0ec341ba3b91dabff else (if page < 4 then 0xe3c504a1f47fb4019ff0ffe82988ca09222f116e77739f9bfc778601e30f207dd8739f68fb07d79afcd6a6b13573984cfce551ca37ec718e2671294f9bd23611af97d1c7e5f31bb94d4a679bdc7697d93cc9ea50327d4454a8053b8887377995cb1e52f1d48fc488 else 0xe70f35b969ca8e3caa4e64ca95554aa89536a9656bd0c2859335a4350ba8b14834e4cbfa90a9dd984276260d411a084bf688b301a07519e5474644ddcac936f2af9dd26e676f2a2956d1125593b2e67a1252f51e54b1478a3a09709d7473d2eb1dd9d4c73a751ce0))) else (if page < 8 then (if page < 6 then 0xa0c5051dc3416a0af4039773706d4368dc5ee4e9e638edc953c9716b90e788e2c72139079f9cf0e75738b96bca9e3d3525aacd4a6a9b52e6855759a0cb45937314682b452626d04aba344e624d0d6885542276c3562b30d18a8c328f930bd896c30626f3e79dfce9 else (if page < 7 then 0xc32618f00f85bc2d7272027084a7fc1f6a0b07fa7cd42e1034fba80c20e9fb503a84584fa09ce5e3ed1e1f2efc67e13f0df8f48f7e23f2291bd03e7f71f1ef0f737b851b3a02f4a7ac740b9fbcebe71f1ee83ef14788bc3de50f32797d529e5cf2de82f36dcdced9 else 0x5bae2016dfa7ac3f69e70fba7855a2b7f28b944cdfe6fb2859c3ce1650f39389d444a22d1388924d0265932a99f4cf26513349994c9266330e99d4cde6a932e82ecd5e1cb0e27e53f26628fc1820c0fe6131225e32f2179cea674f3a8e1ab0d0548c9764aca8d865)) else (if page < 9 then 0xda968420a109d84cc28a1370a384e6876142fd07e9bf5b402fd1d5ebf53577a03d60ec11e739ceceb674b3979d1cea67333a79cf74fba9dd40ea5cd9ea0b35fae1cd965e5bc0dfd6f2b943322d8a6c4eb735b6cc866fb32b26d937c9a629d78cbc9639b1c18e4b71 else (if page < 10 then 0xcaccd2f2b1b87cae6ea72adb83cafeef72afb85dc2656b74fb81ddf4b8e5d593ddbbc9ea4db2749134897735b88c56469a3091858c3463631520e906481f6af206dba6dc640bb50dbc448b117121c44c483111124c43c48f10db6fc1b60d61e3834c19ed5a1ebb53 else 0xa87688aa33513a885452a2f47da3dd257783c07d036f0b3e9475cfb51c775b9f8dd851d37e9bafdf9d09a86d9daa1c67833b3437ceee75f3b99dfcec677b3b7408a004fda7ef3969c7ce427253d19e7e65a7a199cccacf57333993df16f7e65932f9a4e58268d34c)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0xb27ebe35f5bf7b26593b5efaf9dfb594b5fdbfae1aebef7f1c59d6857eabe55f6afa588b7a7621d6ad8a37adad6de97106af9ac7abf6b27791ac4d656f2778dc3ae24710aa73536aa9555352b551d4a5557537b94d496a63723a97dc870bf527a9adc9ea6786f512 else (if page < 13 then 0xe2a6d12fb5b46e16715768fc2de2b718f6617bdbdbdedb66dc26e296cd7671b3abbb5dd2ee3773b75ec8f8356f6d92f12f8bb6dab695b46d976cfb66db92dd1c11e0a711388bc13e21ec1acc3b09d85f02b60fb0db2f5983611b0ae04d99761dc0de1eec338b764d else 0x471a080faa70a3531a94d486a334f1a74d3869934a1a38d166533289940c8e63b31214c8a4b7cae33db72c75c53e1f709f839c0ee014e9f7bb334dde6e9634f102833ec45d6bae9d59ea234ecab545c6698f42620c9562bef8d7d3beb6d0b851b43e14df6768bc2b)) else (if page < 15 then 0x55ca62d3129874c326153069824c0a6012fe9724b725b12d09674b3256d2b29584aba5592aa9544a9a5492a29504a7a53929a9484a1a4fd27c93d49e24ed27293848fa475236913488a43520c905482240920290047fa3f11f48f947ba3d11e28f0474a39d1ca8e4 else (if page < 16 then 0x2cc9654c345882c315e4af05762b71864ab8618bc9112ae4c449b399122b484479f6ce0888b2de222498c88719f221641489f0322203a5c87cdd021eb304878bdf21de40c89d902226984887121d8fdc7b2352c5c6233111886c4061e30e586ec2e61630a5830bf4 else 0x64d32619c6c9764b3239918ba25cfae71732b8f5c72e31716b885f42e156f8b79bcf2c26e96b08b4b2c1eb82b06a034e825dd2898d0ac160b6b04756b7e99bcbe557fde52e55674adbcfba7072ed944468217303574cb7699b4be0cb716ecb745b82da168cb4459a))) else (if page < 20 then (if page < 18 then 0x8a4451a28b14089cc4da26312abdd42def010b6b6ac2d6c010b4a03ce865df2918d2c2c000101f80d405a01f0027fc3fd1fdcfe2831bf61d0ae8273fb9e5ce2e6c735b99dcc6eb072db965b8edc56e036b9b4cda46d0b671c00d966c6b2b5956caa654327d93cc9d else (if page < 19 then 0x57f275ca528192939ef0f7544a7ad277d37844621fa7713a643a21c92d017a4a425082e03e81e20ef86f01780b905708302521fd01df4aba53d26b7c59bacd759dace563a7c73e29f04f726f33779bacdca6d72d996c4b5a5ab2ce965492a493247921c8d646122a else 0xc0ee042fced869b1d8b2c552c295f4b06abf2c0aabb212ab52205b2c4756d70ecb195576a6121c90fc879c38f804dab86de9ec807a935f5aba6bd5f99a357e2cee5f6558df12d68259be20960b292562c9dacc4af6acac859104ae641ac7d914c7c5950421632b01)) else (if page < 21 then 0xc93ecb324da71c9169bb5af925d6969b355da6bd54eaa34db82dd3560b34d1a60d2fe97b4bb933cfde6b33db98ec6e6c8b2e5970d0165b73df9e9cb8e5bf2d7819c8ee46f02a44cc836413203900c4161db0e986bc34e19b0bb85cc2c608efb7885c37e18306382a else (if page < 22 then 0x6a95b660badfb7c83e095db5e81aab95b8b9ae6e2d7163769bb3e26f0cb765c46dd26ac3747c49d436dff877c38e1b69bf6c9a51e1cf0bb743be7dcf6e837cdc17dcff057695b49cf96bcb64faf1d8eebbf55baaad8feb8b2abad3caa6a2f2a1ab8ca96adf513912 else 0x44ce33b15538c52960f8bca5e9834bd860a76b086ecb7059b6bd1c163c98156c8b685132de0aeb574470a3b58b365f3d39a5f2f393c29f9b952fc535a9b4be744db04925c933a59440812f47d7ad24d68e89238df1cb17c603101e6f6e2c31688795e1a30ceff8e2))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0xe90747fa3dd1de8e5b6c5b89fd5a99485b2b292a9d190ec7e0dd4704a7577719199237922b49276f446722c2cc7ae4cff575b1906a72508bd16046ed9907a495c68bf21c2bf75e245ebdddbce8c67acc2f2c52ddf5f32f4231f68bce3581b080bb55d817aaf04324 else 0x2c85b8adc117a8c0c5c9f97830983ba68b785968ca44f2edd44e8c65c4ee2cb0246dab995ecaf5579abc55dcb0f02301148d24be22e05602a21570ad814c09805202a01380aa0564e0a6bc048131a903d0de85066832bd2e15d0aca20d10e52d7bfbc1f49fa4bd21) else (if page < 26 then 0xbf621aee7457b5173586be6a7cb9c29c1abecd78975ca192758fbe63b328cda9f9fc57ae5b55d12f0e12b08715454129c4b6c5dbd325c36b75838d2bcc6b4a50a6ad8da09a48b10c3669d1f5d2b0bf4695ab875f96f86716550774d265dc90f0601d223c171ada50 else (if page < 27 then 0x30457c3004f468be457aba88a2c54deceb604645a743b913a874241e116ff15cf7d8364195cecabeebfd90d58006cdba774a7683cbfc5e22ac58dbb133757435e15452170bfedccadae972fee57472a2256b7f3972b0addeaaccc26ae2279b56a7953dd7d7036dfe else 0x9da8b4d4e5219354dfe80d4254aec5ecab6422e0c30a82a0f5f11d08e8f467a3259ecbd2f6ae356a2ca3665151db63ddbccfa2a654c8d671a139a7c34f2dd49b482a89540965a557badabdd4cb95dcabce9e775c072618022d5164d2d3989d54d5baed4094aa8364))) else (if page < 31 then (if page < 29 then 0x7c39e9f060f6d25837ca6b85e10b3357642de242d4ea87c43d041da7993deb61b012ac091790c50f45b9190aac1685fed974e0fba9180ec14111d9434b633d5e445ba1150978f159a26917d575e9c99764b840d803e051d7365b95cd22c6ef8195437b80a2e63a5 else (if page < 30 then 0xbbc95929f0d038c5a1caf028969f929be45d15db5adb0ad703113ae37ac41e06015da8b1402a17e96378d2f68e1d095b5cad167f1a3ba46e6edec33716a01b69edb530e82eb0a924e00db944289b013e15f01d687c058b515f4a0d5d636bd3e438b5eddffd7ada5b else 0x51e5b31beea187073891a66dc45f78b1cbb43941615d4d8826bc8ede28dd47af42e534eae72fbe26497f1a7e04a44d0e907f56a86e721ccd62d028b026fb01a25617121eef1569eb920246d776c0c46691d4c932b99523140e2b60b3dd7b908cde9bb1c6382430c7)) else (if page < 32 then 0x94a843c8529b2bb51772cfc875b4559e9641685adf0c8ed1235754f465ebbc86c43394545dc6fab998aac64aa161672d2594e56db1f0cbd0c4ecd45f2362d096a21433aa4d75b8cb4c2a46372e94c2abab9beadf8b2359f16b15dcb5051a2d9569a5918cc314169d else (if page < 33 then 0x7ed0dd450f65a06659bef113c538b497f19ed4c4d2b31626b24b3971361b834891ee9cbc0473ff74303d20496f974480c0a7d89ec83bfc85c33438c1d9c6b3edf14dee3ac112e9c7da82def7da2f5c3ba872d44142099044808001002800c2701363d3450e28e2c5 else 0x80c8dcf0a97003fc02104230287bfbb49d932024244e2645e13e01b45da5988239f256d9ee208874dd684427304d752a02125097b5204f6cf20cb8a4de7db9f73eaf2a2630f40cf7d937beb309a99f34fbe78ce586580bf2f34eab96bc9ae984a612a2a2da5b6ae2)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0x1086452d732b11e9b2dc2056675cba6a24b21062ef04148ea5636e9d59210c5f2d60169b21e5008e417ae392d602fab990be8fb12f021fed3e5f92b7d37091849352add16d7cf41189e3ab543a34232acbd14973254ee10806b39d9cdd7540cc7abac60dfcd6b978 else (if page < 36 then 0x3c237679c127069cce6e4a0c00930494b305efbf1a1c6ecd25b70b02c018e0be4ff13fed745e207a95ad7c8b89c7f29d42f0d7a9c40af595e5970e415b30a35d3ae5d64a60a703064967c366af99cf2490b80d462f84df66ed374cde0b55d0e02f51f90da2b9384 else 0x8a0cb34084d946de9d5c1246075ceb89df717fc0c1e4466f079c5c92f88cd60092e3d6403940c17b3b454120f489144a31c350ea32f518efbcbe399d18caae118899f0fe3486d2bbbbcf94092e48bf82bf13609c2047e127282979ce0a8e9c9745e2febda6ffd10e)) else (if page < 38 then 0x16232b01902f70798dd2dd9825015271ee5e9eaade8191342894019214c01519519e5655d8c391c5401882830d8b94d9a406fabac523898b8306477e1ef93d76070b532a5f671279149a30b6f7226db8b1ab14ec772480bb600ce0479a6a96af61bab8a0f506c28b else (if page < 39 then 0x30dc69354b6496b7bb4001758130e50c6b10d6951e9ac198060e5dc17e0d2ea3e22ba42892c65c47b29a2364a7d8dc00e6d791b743ea27eb560d509d84ce14a13c01884d53d261dc8557f9bff861894c8473d0b3f87fc3f1af080a2856cf27178266ecb1a9082167 else 0x4a0040e48d50a99e566628805f18b2e418b0779418bf822d737a546b1dd58b66ab64dd258a60062c4a68a0216ce27644c9f5e4eeb58e045c4a1e8a7f112e1de606bc9dc849ad913636317e6a53534965f975b4d6e6b6ea9027f6d4bbfbab2bfec59aa0ae5000f65b))) else (if page < 43 then (if page < 41 then 0xca9943232d73fba1e14cbec3cd1ed0f25794bbf15b306dcae5c674f193069a6727ef613db24fe969894ae17aa67bfaa9110845af7f395fdffaa602ac34c0cf611b049e1598340bb03caf01ff21b11555624abc6d925180d15f767d9b7b91571b078423aed0c8d80c else (if page < 42 then 0x4fe0990259ae36c89b048403562be5e9cc2260d2ef80a4d85676acb5dec84232b11328c5e2490b037c7e44b03666a0086abc74564f2163d511681b4634d93dc29f19516c46987a8a770ab844ea7a8a645a5a16bbc11ea9a57f17bb5350d896f45d64d31588b9c08d else 0x520b470acaa4201f614025a4fe23a2ebed540c55205d194cd7a1463a326b68d9d9d3003cb22a22b55b8060eed34b5a0eddbaadd6ab74915baed976d2da030dd58648aafdc4ca4321a9ad0a67b5b319c94c17f35aaafb8d3aba01938e3cc2cc08ce6b560d0ad64a9f)) else (if page < 44 then 0xef9f94bcb3e5af533f6c3141f504301026d8fef1933f843ee33bd072de137e07d3768686d39aa6628aeda2cf192c0d04307a2b91a43b5466f8be95062576f2d1f42acdab6566c316675025b7e9a76c7dacc5c8365d3933442e61750b22970b2434f10e36c2d8ada7 else (if page < 45 then 0xf07778bc79e29ecf764bbf1eabefbf5ebc83e32f307957c0fe2af15f997d4be68eef791fbe1dc7ed3f5f3ae7dc4ecaf8efb61eaaf4cf613ae3d7beccf93fca1d97ed676b7cb7e57ef2f79bbcfdebf0f78dfca3eacecdf82bc51da6ee175b3bd1e03f4c780bb49d7d else 0xf5f75ffb53e21eeaf903b5de49ec7f75bb63e46eb877d3bede1cf0ef847bc7e53f18fa77b41dd9ec0fa3bbb9e01))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x491690170531641a51c509a0c617313c0ee0790fb02611718f0650e90451420e71c801400e0eb03308216b09d0271700920a721718608017215b1500b703804f16d02a02117f02306d0ccb4837317c14f0290ac09703d0590031a60671f701b else (if page < 2 then 0xff07305711c01a02f0d90640540320525d11da02c0c306c0ed0e81450950fe07d07408b19a12c05c0ab10f0630ec1990a110d09c0811190840c813f13916a08904416e04b0c40bf18910e20314113d03f16f17b08316509f09e01905b02b009 else 0x1307111519d19c1290f30511af0460a019f07502e14015516002818c13206813e0a907f0110c90d307c18400804302406e0621ab13014709800100a0a401800c0f010111310417e00700f0000060fc03916612518718d19514803407e0ca14b)) else (if page < 4 then 0x1a70690e40bb06a15307617712e0901670151061070770ef16c25b0582110f906f0a62b41001490c717512b0b50dd03e03011e15c19612a0481711080da0fa0ad1051a90c10b415807011b19b0860f71971980420a50f11ad1b004d25104e157 else (if page < 5 then 0x17908a01215200d01d01f12f0f601e1511220f803c11804706b1620f50ea0c013607b1ac0c50aa08d08f55d72a02007815410b08c09307211d1270bd0251280160370bc0fd24f0d10b810304a1561681800a819e0e610c05e06106004c00202d else 0x3106605f0501a009414e1a809601c10909100403b1930221881590e50f400500b1740f201010215a07a)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x253800d32a757114168a572b883129dab6df3d2ca00722084c12ae108c62ea00853025219ccda7552001ec86961ec55e8285fcf54f434709e7695a326080a247a328f4f02405328d else 0x54208d4a494d00672078be566693f46d7ccf7527c1e7097bedfcab015685c783127a0903acc16b865215700aed3ed72b8771e1d571580ab058702294347eda982d8585450b22b95c) else (if page < 3 then 0x2857231137e572b90f0bd71c4d1ae572b95cae571aa083249953090f3a58e97ae570beb522910445dae0e2b89a03d4cd9568e07ea0f6925724b1d344f8ab5cae332b85a23890b81b else (if page < 4 then 0x3f9ae248b19359d73365cde5b485cd118c94780d0de61134b05a6e1541e92fdae572b95cae571c35cae35cf35cae572b95c52d72215cae572b80eae2054c59728de4e5138d71a52b else 0x2c2a89635ae570af5cae4aab95cae2b2b89c9c3deb86671b6d75168cd71115cae4d2b95cae37a347c67570b731185717b5c49572b95c31938bd068f572a2d8793cda8918750926e7))) else (if page < 8 then (if page < 6 then 0x8a42b80b245727f5c7c571c9451b069b2202494c28ef119587d0b7aa248c3bae4bab8afae572b8dd0cd0694d060431611f7d4f26a1805556b95c40571cc844dd70db5cae0ac98b1 else (if page < 7 then 0xae572b95cae572b95cae572b95cae572b8c45bd718b284ed71a7547f80c755cae572b9575a42178bb6699cc0c9653710b5ca6d72b95c17d710cadae5709f4b43872b8a3ae572b90a else 0xae572b95cae572b95c00d72b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae1ceb95cae572b95cae572b95cae572b95cae572b829ae570735cae572b95c)) else (if page < 9 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c0ed72b95cae571d95cae572b95cae572b95cae572b95c26d72b95c else (if page < 10 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c77572b95cae572b95cae571855c88d72b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b8e8ae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 13 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95c06572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)) else (if page < 15 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 16 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c))) else (if page < 20 then (if page < 18 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 19 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)) else (if page < 21 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 22 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572475cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae570e95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c) else (if page < 26 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 27 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c))) else (if page < 31 then (if page < 29 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae48ab95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 30 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)) else (if page < 32 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 33 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)))) else (if page < 40 then (if page < 37 then (if page < 35 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 36 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)) else (if page < 38 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 39 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c))) else (if page < 43 then (if page < 41 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 42 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c)) else (if page < 44 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else (if page < 45 then 0xae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95cae572b95c else 0xae572b95cae572b95cae572b95cae572b95cae572b80dae572b95cae572b95c))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6e02f014809e4211790843e400a0020008403c01c00c0042400a0030010004201e00e006308104042019c202100c80470808403a011c202100f8046321118c016007002000c80580280089902c80e40333205900c802664072019004cc80e40420199902c806402b3203900c805664032015004cc81640320179901c806402f3201900b80266403201700ac5c22b3209700c805eb80dc02e007ae03700c805eb806402e007dc032017003c5421f3209500c8056540aa015002ca80d402a005aa03500a8016a807402a0059502a806402b5406a01900ad500c805400ba806402a005aa01d00c8057500e806402bd00c805400b1002800c004001100700300111004800c004001100700300111004801400600110070030011100480140060020008803001122021008803e780bc03e00f9e02f007801e780bc02200f9e01f008803ef00f804401f3c02200f003de011007801fe011007801e24092019004c480a40320099202900c802648064022009a4032011004c900c802400b48064012005a4022009002c900c802400f48064012007,0xc870c5a0c440c2e0bca0b660b380b0a0adc0aae0a980a340a0509d609a709780949091a08eb08bc088d085e082f081907ea07bc078e07600733071d06ee06bf069006620634060505d705a9057c054e052104f50491042d03c903650336030802da02ac027e0251022301f601ca019b016c013e011000e300b50088005b002d0000) else (0x1c80d40520198203901a8067c80e406e029e406e02900cf203701a80a66e1119b02d80ec03e01c00dc0640169b02d80ec03e01b80c804c016ee03f01b809ff01b809c02fdc07e037019fe037019805ff01b80cc04f35088cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00d406402400a4d016807401e00e006a02400a5a81d4072035b501c80d402be80e406a015ea0350198057a80e406a03399849ed4166035019d981cc06a0339784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f013003abc0de02f007d780bc04e00fde02f013803f780fc05e027fc05e027007fe02f015809e52111b905480e4053e40d2039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801800a404c0240044a015006801c00c00520240045481a4072029a901c80a4013a4072029004d480e4062029a903480a404b520390148096a4072029013e901c80a404fc80a404e009d202901380964e121938456a414e029013f2037014809e9c052027003ee029013801e9c05e029013e701780a404f780a404e007,0xe050dd80daa0d7c0d4f0d220d0c0ca80c440c160be90bbb0b8e0b610b4b0ae70a830a1f09bb098c095d0930090208d408be088f0860084a07e60782071e06ba068b065c062e060005d305a605900561053304cf046b040703a3033f031002e102b302840255022601f701c9019c016e01580142011300e600b7008a005b002d0000)) else (if page < 3 then (0x2e8134096045cb02d813c0979604f026812e9212fa484a692111e906481a4093b20c902c81269006802c01400920460220022900c802c01400920460220022900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2051024e481a4092045c9034812408fa4092047022d1c22b5c09e047003e3812408e007c702b812408f5c092047003e3813c0920479e049023801eb813c092047c5026811400b9409a045002e2815409a045aa04d022801714092045002e28154092045aa04902280166812408a005aa04d024811682129a084468008002080f80780380180082800c00400104078038018008304102041018e0820408203f8102080fc07b3f099e082fc08203f9f02f80fc03f01d00d805c01ebf01f80bc03ffc07e02f00fff01f80ec05f7e07f02080fff810407e01fbf02080fc05ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07602f8203f01d80de700b803c010007203601a0063c80e4052019820390148067c80e406a029,0xd0a0cdc0cad0c7e0c680c520c3c0c0d0bde0b7a0b160ab20a4e09ea09860957092808f908cb08b508870858082907fb07cc079e07700741071306e406b606870658062a05fc05ce05b805a2053e04da04ab047c044d0437040803a403750347031902ea02bc028d025f0231020201d401a60178014a011c00ee008a005c002e0000) else (if page < 4 then (0xab8447f81dc0be057ab03580ec05e02c015c0a4046ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016ee05f02b805fb817c0ae047ae053023805fb815c0a6047be057029811eaa14faa8536aa149aa8446a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550220053540ea05500af502e815408baa05902a8057a81540a6015ba05502980574c0e6057029e981cc0aa053e605702a814ed815c0aa053d10308144023a20710308147881840a2011d10308144093840a2049008f10308144093c40a204d008e10288134023c40c2051026d10268124023c40a204d024e10288134093a2061028813f0814409e011e2061028813f0814409e049e205102781370814409e04da785269e111e206f028813e9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e047be04f025803e7812c08e00fbe04f025811e9a149a684de9a12fa684a69a111a603300d8050026812808800ca603300d805c028013408800c,0xd5c0d460d180cb40c500bec0b880b240af60ac80a9a0a6c0a3e0a280a1209fc09e60982091e08ba088b085d082e080007d207a307740746071806e906ba068c065d062f060105d305a505770549051b04ed04be049004620434040603d803c203ac037e031a02b6025201ee01c00192016401360120010a00f400de00c800640000) else (0x1610a4d8428361097d8425361088d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107082040c2021e104081840b30206102e8167081740b2051e104081840bf0206102f8166040c205f02ec081fc0c205faf03780fc05f02d015809c01efe05f02b813f7c0fe06102fff030817c03fbe06102f813f0817c09e01ffe06102f813f7c0c205f02bff030817c0af840be057027ff030817c0b7840be05b027e102f816c0afc20dd0308177e81740aa04ddd03e81840bbf40c205d00eee81840ba04dc205d0268077e81840ba04ddd03081740ab840ba05500efd03081740ab840ba055026fd02e816c09bf40c205d02de102e816c09b840ba05b02ad642735806c01e00c005902b0150031e40c205900cec81840b2049c20590248067c81840b2049f205902a8127081640aa019f206102c8157081640aa049c205902b8067081640ae049f205902b8156c815c0aa049c205902b8156ae149,0xccd0cb70ca10c8b0c750c5f0bfb0b970b330acf0a6b0a0709a309740945091608e808b9088a085b082c07c8079a076b073d070e06e006b206830655062705f905cb059d056e0540051104e304b404860458042903fb03cd039f03710343031502e702d1026d023f021001e201b401860158012a00fc00ce00a00072004400160000)))) else (if page < 8 then (if page < 6 then (0x3dc0fe07702bf903b819c0affc0f207701bff03c81dc0afe40ee07302bdd42d375099dd01e807c03c01d40e406402a5d01e807c03c01d40e406401a5d01e807c03a81c80c805401a7a81d40aa035f503e81d406bea07d03a8157e81d40ca035f503c81d406bea07903a8157c81d40aa035fa07903a80d7e81e40ea055ea07302a80d7e81d40e6035f207503980d6e2161b8853ee214db88526e212fb884a6e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030f103881a40a3e208103881bf881bc0d2051b703b80fc07003781a80cc04eb703b80fc06f035019809c02eef03f81bc09ffc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03380bf881bc0d602ff907481e40d36807401e00e00690330190091d206902480a7a40f2069014f90348124053d207103480a7881a4092029f2071034812748194092029e206903280a74819c092029e206903380a6c2157b0853ec214d,0xcc20c930c650c370c090bdb0bc50baf0b4b0ae70a830a540a2509f609c80999096a093c090e08e008b2088408560840082a081407fe07e807d207bc075806f40690062c05c80599056a053c04d804740445041703e803b9038b035c032e030002d202a40275021101e201b301850156012800fa00cc009e00700042002c00160000) else (if page < 7 then (0x2bc12208f043cf824411e087a904c822410b92099044821ea4132089043e042438008002040fc07c03c01c00810104081840830104081c40c30207103081060208103c8186040f2061020c081e40e20618082040fa0618103e81840830207d0388186040fa079030c081fc0c20418103f81c40c30207f03c8186040fe07d030c081fc0fa071bf85c6fe149bf8446fc0fe04001fc0f4076037017afc0fe04001fc0ec06e02f00fbfc0fe05f01fff037817c07ffc0ee05f01fff03b81bc07ffe07f03d817ff81ec0be03ffe07b03780fff81ec0ee05fbe85c6fa161be8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f40fa07502edec2df7a07d01f80f60720350168075f607f03d80eef2171bc8586f214dbc8526f2111bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c8164073f208103c80e7e40f207501cfc81e40ea0698103c81d4073e40ee07501cddc2eb770a2dd81ec07e03b81c80cc05601b7b81dc0ae037,0xcc20c930c640c350c060bd70bc10b5d0b2d0afd0ace0a9e0a6f0a400a1009e109b209830954092508f608c708980882086c085607f2078e075f0731070306d506a60678064a061c060605f005da0576051204ae047f0469040503d603c003aa0394037e0368030402a0023c01d801a9017a014b011c00ed00bf00a90093002f0000) else (0x2dc15e0a7013db82bc14e087a9053821c04fce0b7054829edc1520a7043f382bc1520a7af054829c10f6e0af054829f801800a104f0270120020e10508264043c20a104c824704142099048f0828413a099c105082741334209d04c82478414209f04ce0828413e099a104f8264123c20d90508267601700a004c8258128088b8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033b20990448066e413208900cec8284132019b905082640334209904480676413209500cdc826412a0199904a82240334209904a80676414209904aec826412e019a104c825c033b20a104c825e6412e09500cdb826412e017d705b826412fae09904b821edc132097043ea826412a015b504c825402baa0b504c82566412a08500aea826412a085b504c825410b6a09d04c8257401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208c044004344142091008d0824411a011a1048823c0239e0af047821f3c13e08f043d7824411e00fcf057824411f5e09f048823e4411e087007e7824411e087,0xd460d170ce80cb90c8a0c5b0c2c0bfd0bce0b780b490b1a0aeb0abc0a8d0a5e0a2f0a0009d109a2094c08f608a0084a07f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02d80282022c01d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 9 then (0x35419a0c9062c001820be05e02e01600a08003041780b80580280081010608284083820b10508106020c105e81070417a0a1020c041820bf020e082fc14204180830417e0a1c105f82f4083fe0bf04f80fffc17e0af01fff82fc16e03fff05f82dc13f7e0b705780fffc17e0b7057df82ec16e03fbf05d82dc15ffe0c105f827ffc1820bf057ff830417e0b7f905c8264073f20b90548267e41820b904cfc82e416a099b905a82a4133820b905a8267e41720b704cdc82dc152099c105c82dc133720b705a8266f81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0b304bfb82dc1660a7b7059829c12fee0bf05b82cefc16e0b304bfa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05c02d414809401a7a82d4166035f505a82cc12b760b705980cedc16a0b3019f982dc16a0b3bb05b82d41677c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177782bc14e08fbf05782ac11f5e0ab053823fa01700b00548298148088e805802a414c0a404400a3a01700b00548290110028e905882a4053d20a905280a7a41520a7014db829c10e027,0xe360e070db00d590d290cfa0cca0c9b0c6b0c3c0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d809a9097a094b091c08ed08be088f08600831080207ac0756070006aa067b064c061d05ee05bf0569051304bd04670438040903da03ab037c034d02f702a1024b021c01ed01be0168011200bc008d005e002f0000) else (if page < 10 then (0xf10688324123c20d10648147841a20c9048f883841a20c9f10688334123e20e106883374419a0c9048f8834419a0c9f1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066e8833c19a0c9f1077834419fdc0d0067832818c08e0277703781a00cf063023809dbe0cf065823fbc1a20cf063f603701a00cd0650230099d80dc066832818808c0267603701a00cd0620230099d60cf065812f6c19e0cb025f5836c19a0cbf10748344193d00d8068032418c0c40447403601a00c90630310091b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024748364192049d90688324093b20c90628127a41b20c9062e8832418a049e906c832418fd20d1064831f2418e0c5024f4832418e0c5df06b833c18fae0c7043811f9c1ae0c7043e7831c10e047d7067831c10f920c7043811f9c1920c7043eb832418e047d7064831c10f9e0c9063811f3c1920c7043eb833c1920c7e5066831410baa0cd06282172418a085022f2832418a085d5064831410bca0d50648317341920c5022f283341920c5,0xd940d650d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30aa40a750a1f09c9099a096b091508bf0869083a080b07dc07ad0757070106ab065505ff05a90553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c20d10508186020e10688286020e106c8187841b20d1030f08374142061e106e83440c3c20dd06c8187f81c00df06d035813c05efe070037c1ac0ce04f017bfc1be0d702fff837c1ae0cfff06f836c1afc20df067827f841be0db067fe837419a09dfd06e83540bbfa0dd06a8277741aa0cd02efe83741aa0cdfd070837413bfa0e106e8337841ba0d502efe83841ba0d5fd06e836c19bfa0dd06d8357e01c00d906b0350190058d906482640b3f20d90648267841b209902cfc83841b2099e106c8324133b20d504c8167e41b20d504cec8354192099e106c8354133f20d906b8267641ae0c904cf083641ae099d906b8354133ec0de06c035c1a40c602b7b03781b00d706902580adec0d806b834818c09602b7b03781ae0d206302580ade80dc06c03541a409402a7a03601aa0d206202500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d504a81575418a09502afa835418a095dd06a82540abea0dd06a8257741aa0c504aee83641aa055f506a834c12baa0d30628257cc1b60d5069ed835c1aa0d3e006883381980c80480143c01c00d10670330120050f106882440a3e20e1068824744192091028f88344192051,0xdbd0d8e0d5e0d2e0cff0cd00ca10c720c1c0bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608800851082207f307c4079507660737070806d906aa067b064c061d05c70571051b04c5046f041903c3036d033e030f02e002b102820253022401f501c601970168011200bc008d005e002f0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0xfd07a83540ebfa0f506a82d7f41ea0e505afe83d41ca0d5f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca0b5f907a83941abfa0f907a81d7f41f20f505afe83e41ea0d5fd07c83d41cbf20f507982d7e41ea0f306afe83e41ea0f38003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b01d00d005801c2020f106881c6020f10748347c41de0d1038f883bc1a20b18083c41de0718083c41de0d1f107783a4163e20ef0748346020f107783a7fc1de0af037ff83bc1ce0afef075833c0dffe0ef07582bffc1de0eb067f883bc19e0afff07883bc15ffe0f1077833fc41de0e7067ff83c41de0e7ff07883bc1d70107c83c41d3f00f007483981c80c80347c03a41cc0e406402a00d1f20e905481a7e41d20c9034fc83a41920a9f107482a40d3e20e906482a7e41e20e9034fc83c41d20a9f907883a4193d20e506482a7e41d20e5054fc83a41ca0c9f10748394153e20e90728327e41e20e9072f4839c1920a9f9074839c153f20e90738327c41d20e7054fc83c41d20e7808384142061,0xcdc0cad0c7e0c4f0c200bf10bc20b930b640b350b060ad70aa80a790a4a0a1b09ec0995093e08e80891083a080a07da07ab077c074c071c06ed06be068e065f0630060105d205a305740545051604e704b804890459040303ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bd008e005f00300000) else (if page < 13 then (0x10107e83e41e30107f83c41830107f83e41030107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0f707782fffc1f60f706fff83ec1ee0ef8083fc1be0bf8083fc1de0bf8083fc1f60bf8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fc0fb07903a81b40ba03d7e83ec1d60bbfd07d83cc1b7fe0fd07d81effc1fa0fb05dff83f41f60ebff07e83ec1e70007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f3f20f507481e7e41ea0e906cc041f20f506cc041f20f5074c041f20f7074fc83dc1ea0d9f907b83d41d3ee0e706b82dffc1ee0d703bff83dc1ae0b7ff07b839c16ffe0f7073835fdc1e60d705bff83dc1e60b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dffc1f20f7079fe83d416a075,0xe250df50dc50d950d650d350d050cd50ca50c750c450bee0b970b400ae90aba0a8b0a5c0a2c09fc09cc0975091e08c80871081b07ec07bd078e075f0730070106aa065305fc05a6054f04f804c9049a046b043b040b03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2cc14e099019809c033920a904b8124052017f106482540e204900af883241220710248046020a90488204052011f905482440f2029008f882a41220710148047bc15209103780a40239a0a90488134052011cb0548244096029008e482a412204901480471415209102280a40236e0a904880dc052011b30548244066029008d782a412202f0148047c41320910388064023d209904881a4032011e104c82440c2019008e0826412204100c8046a4132091014806402392095048812402a011c9054823c092029007e0826411e04100c803e010407f41f9f903c7d40e9f10787a41d1e10707741b9d906c75c1add502a74c1a5d102873c19dcd066724091c7023704081b905c6dc06db505a6bc15da905469c14da10106640319704b6540299100863c11d890444041fc0fc07803801800808083e41c20818083e41e20818083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20818083f41f20c18083f41f20e1,0xb420af90ab00a670a1e09d4098b094208f908b00867081e07d5078c074306fa06b10668061f05d6058d054404fb04b2049b0485046f04590443042d0417040103eb03d503bf03a90393037d03670351033b0325030f02f902e302cd02b702a1028b0275025f02490233021d020701b001800150012000f000c00090006000300000))) else (if page < 15 then (0x1f20a905081e4052021f707882640ee07100cfe83a413207d0348067fc1c209903f8184033fa0e104c81f40c2019f907082640f206100cfa83841320750308067c41c20990388184033d20e104c81a40c2019f106f82640e205f00cf8837413207102e8067e41aa09903c8154033fa0d104c81f40a2019e106682640c204d00cf883241320710248067841920990308124033ba0c904c8174092019e106382640c204700cf083141320610228067fc18209903f8104033fa0c104c81f4082019fb06082640f604100cfc83041320790208067dc18209903b8104033ea0c104c81d4082019f106082640e204100cf7830413206f0208067a41820990348104033c20c104c8184082019df06082640be04100cee830413205d0208067441820990288104033920c104c8124082019c7060826408e04100ce283041320450208067f417e09903e80fc033f20bf04c81e407e019f105f82640e203f00cee82fc13205d01f80672417e09902480fc033920b504c812406a019c105a826408203500cdf82d413203f01a8067e416609903c80cc033c20b304c8184066019c1059826408203300ce082bc1320410178066020a904c8204052019ff05482640fe02900cfc82a41320790148067dc15209903b80a4033ea0a904c81d4052019f105482640e202900cea82a413205501480674415209902880a40339e0a904c813c052019c9054826409202900ce282a413204501480670415209902080a40337e0a904c80fc052019b3054826406602900cf8829c13207101380670414e099020809c0336a0a704c80d404e019,0x124111f811af1166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 16 then (0x33012004c008640240090010c3048004240086010c004801000216c09001b0042d012003400857024005c010a804800a00214609000848008c021260900087f022c0fdfc07e005fe022c0f9f807c005fc022c0f1f0078005f8022c0e1e0070005eb022c0ada808b02a6a01500179c08b0276701380179808b0266601300179008b0246401200178608bc3005e0022c08180040005db022c06d6c036005da022c06968034005d7022c05d5c02e005d4022c05150028005d1822e8c0172608b93005c8022c02120010005fd834c19607b029812fe41e20c903c81c4093e20dd06481c40ba049f106583240e204b024fc83c415207903880a6020d505482040aa029f906782a40f204f014f8833c15207102780a7c41960a9038812c0530106482a4102049014fc832415207902480a7d41920a903a8124053be0c9054817c092029d506482a40aa049014e5832415204b02480a72417e0a902480fc053920b30548124066029,0xb260af70ac80aa60a840a550a2609f709c80999097709550933091108ef08cd08ab0889086708450823080107df07bd079b077907570735071306f106dc06c706a506830661063f061d05fb05d905b705950573055e05490534051f04fd04db04920449040003b7036e032402db0292024901ff01b6016d012400db009200490000) else (0x1980ae02600bb2015c0480176182b805d5c0430176002b808002eb605700d805d680ae01a00bbf815007e0147e02a00f8028f805401e0051e00a803800a3581500560146a02a00a8028ce0540138051980a802600a3201500480146182a0051500430145b02a006c028ae05400b8051fc0a303f7f01f8047f80a303e7e01f0047f00a303c7c01e0047e00a30387801c0047ac0a302b6a028c0a99c0a302766028c099900a3024640120047800a30206001000476c0a301b5a028c0695c0a301754028c05150028011ff024c0fdf809303e7c024c0f1e00930386b024c0ada809302a67024c09d9809302664024c09126043c00498102d8126036b404980d2b812602ea804980a28c127fc09003f0043f012007c0087c02400f0010f004801c0021ac09002b00435012005400867024009c010,0x99109620933091108ef08c0089108620833080407d507a607770748071906ea06bb069906770648061905f705d505b30591056f054d052b050904e704c504a30481045f043d041b03f903d703b503930371034f032d030b02e902c702a502830261023f021d020801e601c401a20180015e0149011a00eb00bc008d005e002f0000)))) else (if page < 20 then (if page < 18 then (0x1fc0c803f0123f019007c0247c03200f0048f006401c0091ac0c802b01235019005402467032009c048cc0640130091fc0c303f7f01f8087f80c303e7e01f0087f00c303c7c01e0087e00c30387801c0087ac0c302b6a030c0a99c0c302766030c099900c3024640120087fc0c003f0103f018007c0207c03000f0040f006001c0081c00c00300103581800560206a03000a8040ce0600138081980c0026010320180048020618300081800430207f02d80fc036fc05b01f006df00b603c00dbc016c07001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036c305b00dad8086036c005b010006dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069ac0b402b00d35016805401a6702d009c034c805a0120069860b401a6002d0080034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002ef005701c005dac0ae02b00bb5015c0540176702b809c02e,0xac90a9a0a6b0a3c0a0d09de09af09800951092f090d08eb08c908a7088508630841081f07fd07db07b9079707750746071706e806b9068a065b062c05fd05ce059f057d055b052c04fd04ce049f04700441041203e303b4039203700341031202e302b402850256022701f801c901a701780149011a00eb00bc008d005e002f0000) else (if page < 19 then (0x27011df01f807ff00f803ff00f805e100f803ee807402b0807402bb605bbb01dcf807e7403b6c017d802ed807fb00ffc017d005c680366803400b3402200de804401b100680163809c00f1c02e0079c02e0078e00f003c50068016a00d002c500480161c00f0a00586007e005e046efddc6dbd886b1fe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81ac07e02b7e03580f8056f806b01e00ade00d6038015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153581a805602a7f03380fc04efc06701f009df00ce03c013bc019c0700276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099ac0cc02b01335019805402667033009c04c,0x8ce08bb089a087a085a083a081907f907e407cf07ba07a50791077e076a075707450733071e06fd06dc06bd069e067d065c063c061b05fa05db05ba05a50590057c056c0554053c052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x93042c582161c10bd40e6033ea073029fb03a81cfb81d40e7f40da04dda065026f10368137e81c40dbb40d604de206d035eb02580afd81bc0d7b40d604bce047013f7033811f7819c04fd40ca045f3039f581af9c0cf6c0a604bbe05b025dd02d812fe80f406bf408203d8203d00ec101e80d6080f4077d80cc057ec07e03bfc076033e2041018c10188047880c4053880a40230406202982031017e202f014f681b6f407b62031da00dda03df401bb404b28037d012ed018e200df406388097680aeb006fa02bac04b5602bec05e02ba5012d2025002ea029012e6023,0x6e806d306be06a90688066706460625060405e305c205a10580055f053e051d04fc04db04ba049904780463044e0439041803f703d603b50394037303520331031102f002d002af028e026d024d022c020b01eb01d601c101ac019801840171015d014a01370123011000fd00ea00d600c300b0009d008800680053003300130000))) else (if page < 21 then (0x1da08ded05ede8237b414b4a08dbd052f682c6c411b7a0b1b1052de82aeac14b620abeb05782af9416a0a5b50528217941520a5a90528216d41520a5b3051d5828e9c1474a0a3df04f823efc14209fa104f825f7414209da104e82576817409e04e0248115b60bbdb049dd824eec13f3e093bb04ecf82774c1276609395049e6823410b9a091046ce824411b2208d042c5802f2c1175608b8f045c6822f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e3c112087c504a82170814409204502181098608793043c5821f0c10b46085,0x6ed06d806c306ae06990684066f065a06450630061b060605f105dc05ba0598057605540532051004fb04e604d104bc049a047804560434041203c903b4039f038a03750360034b03360321030c02f702d502b30291026f025a02450230021b020601e401c201a0017e015c013a011800f600d400b200690054003f002a00150000) else (if page < 22 then (0x2e00f004001fc0e206b02800c2000ff07c83d01d00d806b81e2000c105e02e016e0b00578103f41f20bc05c028c0697e07f02000fe07603701840ae03ef905c028c08203d9981c80d406603201080450007883a01c20cd05801c2500a803400e00520260047b030416a0a301f80dbec1ee0f3f507982cfec1ea0f3f707a83cff41da0cdf10768337f41e20edf10768397b41d60cdf107683afec1d60cbef07582afbc1d60cbfb07783afdc1ce0a7f7073831fdc1de0e7f7074839fbc1d20e7e50628297b41ca0c5f207503981c80c205175839f9c1cbf60db065fd836c1a7b60d3065ef836c197be0db069fd83741b7ba0db065ef83741b78e0c3c5061fe82f413bfa0bd05afe830417b820bd05afe82f41777a0bb05afd82ec157760b3055fd82fc1777e0bb059f882c4123e20c1058e082c4123e20b1054d882a4123e20b1057d882bc123820b1057d882bc153d80bc05802a814808c,0xab60a5209ee098a094108d00894083d07e6078f07460724070206e006be069c067a06580636061405f205d005ae058c056a05480526050404e204c0049e047c0433041e040903e703c503a30381035f033d031b02f902e402cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000) else (0x6c02d414009904b0220031fe0fd07d8384142092048822be41e20b50548298111e80d806182500a940060020008203e01c00831814c096047022010fe20e104c824411808800878838414009104602200210107c8320102048020df01f808003e81d00b804d01e7e83e41820b80580280081fe0f907a03c41d00b805b81e3e018a08503c012408bdc0de06783281120870276402400d006102a813409203001000440110007f83e41ce0d806482e00f14806401a00ae0500248110011c20dd06a82e813c0920457e03901b80a7e41e80f307883601ae0b803c7c83d81e80f106c02e00f17c07e02000fa07a03a0173f41f609e04e024811407b9081c80d406603201080450f03901a80cc064021008ac00e004001f40c205e02a8140093c80d4064031418408402a8127081520a204c8248114089ee06382f815e0870175f01f808003e81d00d803f01e00eee00f004001fc0e206c02f814007e030b0038010006102e015c0aa050027f6037019a0ca06482300996007001840b805702a814009e020f405e02e016a09904280d3f81ec0e006c035c19c0c604f02580fe056027d801c008003e81840aa0500248082c00e004001fc0c20570280124041da0a004882381100108003f41e80ec07003501980bc05a826412a07c02e4001e20ee07403400e14c064831410a06c02e01540a004d00653019806c02f81700b60500268033f41f20f507503981840a2f906b83081700b505102801320920450220031a808403a01700b0055022009002800c0040017e41ea0ea073030816a0a28003fc1f40f606782f80fd4c072832418a06c02e014009a00cf207883bc1c80c2057828a980cc03601700aa0500268124019fa0fb0758278138092045520190068030815c0a004f02480234014009104702200210007c83a01b00c005c02d40f80780207c83d41800b503e0103d01700b50590250069840a204c824812208a044e483081440990490228113b00d705c02801320910438063a01600a304400a2c00e004001840aa05002680800333405a01d00700350190053fc1fa0fb04f027012408a,0x17fb17a5174216f916bd1666161d15c71571152714c3146d140a13c1136b12e1127d121911c31196113310dd108610300fd90f820f110eae0e580e0f0d9e0d200caf0c590be80b920afb0a8a0a1909d0092b08e1086307f2079c0705066e061805c1055004fa0489043303c2037902fb02b20269021301bd015a011e00ad00560000)))))) else (if page < 34 then (if page < 28 then (if page < 25 then (if page < 24 then (0xc6860dc1c5d3c185d1b50581b4c57fed60f803c60024010006d02801040700200088022800c002080f806e0350180083501820bf05701f80a8029013ea033815c054008803ef413a04001a6e034018604cf807803ac1d20c80345002000c105e02e01600a004000f0070019008de02e016a0a404a01f40f2075a403200d005802a8140092011002cd01e00b403a01c00aa03c01c0090033cb0278137a01700a90468220051f20e806b834019e0c90440122c00e004001fc0c205c02c015c0a1fa0d505e02e016a0a404a00d3a01ae0d506483101100870245e01f008003e81e40d005801a8067e41e80bc05a82a4128034f9074033c19a0c906102881320920450123a01b00d0064831010e048ee05802bc14c0a504700bbe41e20e106682a40e1fe0f906f03601ae0c604b015ba015e0a9052022010e028f9078835419a0c90440122e00f004001f40e206802800c2c00e004001840b80500248104033e20c905002441180880087f83e41e20e8068033c0e1e80bc05a82a413209401a50018008002080f0070019008eb0344f883b81d80d006482a40e1e20d8068032418c0a90440123e41b00b7050026411008700c4001e20e806802f40e10007c83c419a0c905801c28008002080f807803001480800337c07c83d41aa08003e81b00b803cf405e02e016a0a904a00d2c00e004001f40c20550280080033fc0fb07903a81b40ba03f80ee980cc02e014009a04a02274307901caf01700a304a00d3e41e20b805180a3a01700a90530220051e20e806c035419a0c90440122000f907b03a01920c104c81e3fc1f20c105f02f01600a004cfc83c41dc0e8070833c0e18c0b7053026411c088043f403081700af054828812408a04400a3a01700b0054829010e028d006782bc12208c0440042000fd07d03d01b807c9402a00d003501800a4032008,0x151c150414ec14d414bc14a4147f1402139e133b12f212c31294124b11b3115010df1061103e0ff50f920f210ebe0e5b0dea0d940d0a0cb40c5e0c150bb20b5c0b060aa20a3109db0985092f08cb08b3085d07fa0797074d06f60685061405be054d04ea0493046e043203f603ad034a02e60283022d01d7015a010400ae00640000) else (0x990448120021fc0e006002040f3c00c004081fc0f3d00d7068033c1920990440123601a00c90618220091ae0d0067832418809904401230015c09303f80ffb018a0bc05802a810bfc0d6030817c09fec0f305b82d414c09904b00da4010c08400878833c1900c104c8120021320910448123c41d20c803c81a40910007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7403541a00c90630220091fe0fd078835417809e04e024811407cff07e83d01e20bc04f027012408a03e4d016807401e00e006a0239a02d00fa05501c00d4048019ec03e01c80e006d03501980c804c021008aea07203501980c80420115bc0e406a0330190084022af81c80d406603201080454b03901a80cc064021008a7207203501980c80420115841c807403601a00ca0440125d02100f404401f00f0076032015009002800c0040016100d804401e00c005402400a00300100058881b007803001500900191104f017807c02000f805801d1104e017007802000e80500194d043011804c016007002000f11043011804c016007002000f49043011804c016007002000f61043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b550420110048014006002000b290420110048014006002000b610420110048014006002000b710420110048014006002000b748b4e0a204f008803d6a0afe09c00e5540450210014004aa808a043002800dd08e060e607201980c9988c6e0c005d0100075980c6a0c005d0100075980c6e0c002065e31a8300081978c6a0ba01d68a3308308085a20cbe0c20216ee36283680b5b6c1b405ad646890660133b583f80fddac1f807cdb46b3d6468bc6c60f,0x140013d11395135912f612ad124a120e11c51189112610f710a1107210290fd20f470ef10e740df70da00d3c0cb20c5b0c040bad0b560aff0a9b09ea0960090908a5084107dd0779071506b1064d05e90585052104bd045903f503a90377033802f902ad0261021501e301b1017f014d011b00e900c40092006d0048003000180000)) else (if page < 26 then (0xd5064829013208c04402175c1920b804c825011008700c7f83f41ea0f1077830816a0a203e53824010e07f02080fc0214006002000da04101c00c00414c06601700a004d02200c7fc1e20ec0740340160070b0038010006102f016009a020ff07e83c41de0e6072030816a0a203e5801c006102b815409e04d0105702a0082031f106782c015e0aa053024405dae0d406803301920c204c822010e0550268123f41f40f4076037011a07cee06002c01540a6047010005dfe0fd07883401840b5058028813c09c04902280f8070fe07c0380180081fe057010407e037dd06a03300c205dfa07703b01d60ca0556f036c1b00d706a831812c056ff07e83c41a00cf05801c33818408a043021009dfe0fd07883401600af0386802c012208b04400431816e0af04b0244110087c605b82a413208e044021fa01b00cf06482441100870245801c008003c81840ae0500278082c00e004001e40c20550280134041820b103800433c1920c205802881400920488228110010fd07a03a01ca0c40524001fe0fd07a035417409e04e024811407c8003c81e20ec07403901840b005782880e1fa0f40788394192085ff07e83ec1e20ef0720308145ef07802b809ffe0fd07d83981c80c205166106102ec0b40428003c41d80e806482440e10007f83e41d00d805b82640f140060018408203e01e00e0061ea0b405402941440840126f02f814009f04c824410fec0ee074039c18c0a6b4e0c804f01fc0b404802080fff41e80d806a831012806102e813710148094046022010bfe0f207883bc1c80c20514001fe0f1076039c1600a90384001fe0f107603a01ce0b00387a03b41780b805a82500690007f83041780b70580280133ea0d4066031418408402a8136680b403a00f00700350148053f41ea0ea07303541840a2ff07e83d01d80dc05e01f35c1920b8050026412208700c7683401400910440043c81e20ea07483241840a2bc03e010007f03c81a00c205701c7e83ec1cc0e4061028813c09c049022bf41f60e6072036c1840a2,0x174416ee168b161b15c51561150a14b4145013d3136f134012dd124611f0118d10dc10a0106410280fdf0f7c0f260edd0e870e3e0de80d920d2f0cbe0c4d0c1e0b940b4b0ac00a3509ec09890959090308c4086d080907a5074f06f906b0064a05da0591053b04d70473041d03b9035602f2029c024601e3019a014400d300560000) else (if page < 27 then (0xf10708308144099049024411808a0087e83c41d00e106802c00e1da0d50648264110085c720c202d0108075e20e806b833c1920990440123c41d00d806783241100870247883b01d00cf06482bc0e1ae0c905b82a41400990440063a01700b505802a414c088ff07e83d81e20ee06f02f80fdfa0f1074038419209103870033010007d030817809e04d02200800196c0b405700d0052027d505202641180880428117601aa0b5054826412c08800c6c035416e0b504c822010e018a603300fa061027813408800cd706482dc14c08e044021f541920b5048822010bfe0f107603841a00b005781c3f81980ae026010407ffc0b4057010407e034c2057022810c0840177f83b81600af055029808203f01be102cc1140860426b03000c205f02781036016e0b504c825011008700c66832416a0990440217f41f20c804c8214090034ea07483901840be05c02dc16a0a6051025806dee0f207503a41c80c20514001fe0f907a036016e09903c7e83cc1700b705a82c4129d00d506803341920990440123a01ae0d0064826411008702474036019a0c906102c014409204882281100480087f83f41f40f907602d40f9e40f1072030817c0b005782a814c0a20177f03a01700a604401f8051fa0f907883341920b00385801c008003081700b004f0107c836016a0a004c822010a018d005e82801220880087e83e416a09904280d3fc1fa0f106782440e1f20f207883a81d20c20516202d41320910440217c41a00cf05f02bc1220880170043f81ec0c005c02dc15c0a604f025807c036d706a82e016e09904a02200310007f83c81e20ec07403901840b005101c3d01b80db06c035c1aa09402a7403081700a9051024812008a04400b8050010fc07403081700a9051024811408803e00b8051fe0fa07603ac1940af0357f82c015e0a6047023405df20f0074026411007002080c7e41b00d505a826412c08800c7e83e41e00b804c82140e0034b0038010007f030815c0aa04d0105801c008003f81e40c20570268083f41f20f10740340160070ec05e02d41600aa0488217f41e60b805b82d4148034,0x182017a3174d170416c5166215ff15a9154614f0148d143713ad1364130e12ab124811e4118e114510e21099105010070f970f5b0f120eaf0e660e100d790d230cbf0c690c060ba30aff0aa90a1f09c90973090f08ac0863081a07d1077b073206c2063805d5054a04e7045003b90363030d02aa024701e40173010200ac00560000) else (0x1ea0d4069830812405b02af002400fa07903081600a004d0180080022008b003800fa07903081600a004d0106db067832c09a04bee06882c015e0aa053021809e02e008e202c4128088042c4410804401a809003200c0040016aa04a015008a03400e005e0290050022000f1076038419e0af0384001fe0f6077036c17c07e8003e41e20ec06482440e1550220090045014009e03001000440140089402a0070030014809002e008003c802000a004101f00f0070030010004401c0088003f41f40ec070033017607c030c001e20ec0738340160070aa808a0148044014009aa808a0148064014009f907903a81d20c2054828bc81e20ea07483081520a2ef05b029c14408f043009ac00e004001f40c205702a814009ffe0fd07b03b81bc0be03f5e01f008003c81d80d005801adc01e007d03881a00c20500186e033c19a0c40558132e00f004001c40dc06802870303901a80cc064ff07c83c41d00d806b82e00f10007e83d01d80db05e01f2000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280082500a803c812406a0300148023a01840b805802a414c0a4051026412408af906e03541880b504c8152980d106281840aa05002680f7e41700b505882500fa07502af982f81700b7053025806d98c185380700240060021380990380120030010be03e41ea0b504001f40d805c006ff83e41ee0f107683901840a2be03e41ea0b504001f40d805c01e7f83e41e20e806c02e016e078ff07c82f81700b7053025806dfa0f1068033c1600a803f01c0051f40de06e036c1a40caf806002d8150039f806002e41500398003fc1f20f707903c41d00e406102c01440708003e41d00d806a82e00fa07501af883341400910440043a01aa0cd064826412208802474035419e0c905102641240910450220091e40f107683981840a2f906b832017c0a604c812006df20d705f02e016e0a604c80dbe41d00c804c8220090041018ff83e41e20e806802bc0e1ee0ce063830012e0850206c03401840b8058028814009904902441140180084a015006801e80e0052008,0x182917d3173c16cb168c160f15d3156214e2148b143413dd135012df124811d71180113410e81092103c0fe60f750f1f0ebb0e570e0e0db70d780d150cbe0c4d0bf60b920b2e0aa40a4e09ea09870931091908dd0894082307c0074f06ec0689061905d00594055804c0044f040603a3031902d0026d020a01a7015100fb00570000)))) else (if page < 31 then (if page < 29 then (0x3601920c205c028813209604902280aa015002ff83e41ee0f003800da000fd07d03b01b804101eec02e0132096044015402a005f907a83a81cc0d5061028a900c803c81a00aa050024804400bfe0cf05b82bc14c02e007e783241840b70530288132092047022810f5502500a80450218070030014809001e00a0047702f817a0af04700bbfc1f40ec075833c19a0bbbb05c02dc16a0a404a00d36016a0a904c825811008500c5e01f008003f81e40e806802b8156aa044012008a0278124060020008802aaa022810c02f008803c015b00c205e02e016e0b5054829c1440990490228068018a0030010004101a80c0052020a0030010007f02080dc052020f605f02e016e0a604b00cc04fe00da0670330196070e006002841380970480082980f006601f40c20500268110019fa0d5050027413208ca002000fa04101f00e0060020e806c035419a0c904882200916007002000fa06102f0154040019e006a83341800a9050827811008501044012004d02480c00400110046a83241620940440217b817c0b005782a41220870175e01f008003e81e40ec05801c00d7f41f40f406e02c40f9a00cf06682bc12208800870307801c2680b403a015407803801a8017e81dc0eb06502f7f81e008003f81d80e206c030813c07c030e806c035c1aa0d0064830814409904902280910007883b81d80c905801c35c1aa0b805a828013209600c7403601a00c905c02801320880428120031f20dc06a83081700b505102801320920450150031fa0dd06682e813c0920454b815c07f03880ec06002f01354016807402800f0072bf82a00510007e83b01c20d505a81f3e41e80e106e035418809402a68030815e0a2050024812208a0440043401600a0048822010a010cc06401b00d005c02c014009a04900880169a09502200d4018008002c4012005001800bc02200c004001ff41ea0a803a80a2000fd07a037014009104702200f8010f506a82a00ea028d706483081700b505102801320920450063f41f20f4076037018207ca403200d006102b8140092008003fc832416e0a004c822010e018afe0b401a7c83c41a00c90620264110048aa808a02480a4014009,0x18da184317fa17a3174016ea16791623159914ff14b61460140a13a7133612b6125d11ac114810e4108110380fe20f710f280ec40e610df00d730d0f0cc60c630bf20ba90b530b2e0aca0a8e0a04096d091608b308290785072f06cb0682065d060605a3052604d0044603ef037e034202c4028801fe01a8013700d400af004c0000) else (if page < 30 then (0xfd07c83b01b80d506081f3a01b00d006482c0152091044021c0900280087c83d01d00d805c02040f0071030dc01e008003881b00a004f017f4036019a0c90630220091d00d806a82e016a0b0054826411008700c4001fa0fa07c83841aa07cf906b82dc1320940440063e41bc0d706a831816e09602b5801e00e006a83341900c4052824010006102c0140098020f007603801b80cd064031012008c0280133a01c20d806783241100870244001f20f4074036016e0788003f41f20e806c0354170078fd07c83a01b00d506082e00f13409402d015003f01e00e006e03501800a40480140044d016803f01e00e006e0350138090029e80b705a82c4128034aa8110048022809e030010004401800a0045402100d004401c00c0052014006002000b800a804802000d005002080e006002901000440114006001f40c204101c00c00414006001c40c204101c00d4060020a003000e206102080f007003001076a381fa02f016e0b50520250069f00d603081640332807802a00e00680208090033fa0f906082f81700b00507f83f41f20e806c035c1aa078e805782a4140091044021c0500108003e41e80d806b82dc1320789402a00d003701800a4048008ff07b03041700b7053026410e036ff07e83e41d80e6072030816a0a203e7a02f01700b505882500696007002000f206102b813c040011f006803341820a004381c00214806401a00b004d024804400b4006001fc0c204101b80a40410007c83d81b00d506082d40f15501140190088028013fa0f907603841b80bc05a81f2c00e004001840b6058028008330169c1b60a201d008803d2807802a00e006801e80e0011c00c003e81840b005502801040700300106a82e014009904b02200315501aa0c905a82441140880050013a01700af0548290110087cd064830816a0a204c82481140858003f41f20f606a82e0132078c406102a414409904a024811808a042c4012006102680c00400110046ee2bf83081440420115000fe07d02080e006e0300105c02bc1520a4044021c051f20f507803540e0034a0030008203701a80c005e020a403200d0055028012408c008f9064830815e0a9051026412408a0146a83341520990440217bc1ce0b80548220051fa0f207683981840a2,0x19d4197e18e71877181317bd173316dc16861623156414da1477142013bc135912a7122911e0115310c910250fc10f500edf0ec70e710e350dd10d7b0d180ca80c440be00b700af30a9d0a2c09c909650901089d085107ee078a073106cd064305ed057a052404b4045003d3036f032302bf0269022001bc015800db009200490000) else (0x1e00e004001c40d006102c015409a0300107f83e41e80e806c02e00f1fa0d505a82a4132034a003f41f20bc05c02c014008002080f00700300105e01f007d03c81a00c205801c00d6f80fc03e81e40c204d01adc01e007903881b00c204902080c3f41f20e106a82d413207c01a5c01e007903881b00c205001800a73012006c02e014009a0440180080022008f1070830815e0a2050024812208a0440042900c803401840aa04d0248023c018009003881a00c205002080e00600200088022000fd07a037016207cb803c00f207103081340537007801f40e206803080c0023d20d4064031418408402a8127e41d00b005482981480990447b02f816e0b5053025806dfa0f407403941aa0c905ae802bc12208c044021c0217007802000e20680308134061fe0fd07c83c81cc0e406102d414407cbf05b810407f4009702b810006e02080f8070030017808001d9a0c905802801220880085c01e007f03881b00c204f0186401a00b00500248110048014006002000bc20c905c02801320960440062aa02280920190050026aa04a015008a03401040600290120064015fa0f907403601820b503c7c83541780b805a8214069aa0c905b82d41320880438062e00f004001c40d004f0178046e00f004001c40d005002780bfa01b00c9062023c10e048ddc5a706102880b404201d008803d9a0c906102a4144094049022810b5502500a804501a007003701800a40140088802400e204d0100044011b00b8050026412808700c7f03e414208703f7c83d81d00d806a82dc16a078fd07d03d01d80cd05e02e813c09204501f25208402681240480140040016000f907a03c41aa0c905c01e3f41f20f107403601aa0b803c7903c41de0e4067821fc81e20ef072033c1840a2b003800fa06102a81400920410104001fa0f907883b01d00e006603201600900380142000f107603a01c00d106603201600900380142c00e003e81c40c205502800800331106282100aa02400c8030010005fe05b01f807e033013c001f20e8070835416a09903c4001e20ec074033c160070f907403601aa0c906202d41320880438120031fa0f905e02d415209401a4001fa0fa07c83b016a07cf907883841920c60440122980cc03e818409e04d02480169c0ce03701780ba050027813408c045,0x1a3919af19591910186b17fa17a3173216cf165e15d4154a14e6144213f813a1133d12da1277122111cb11751111109410650fcd0f770f130e890e260dda0d4d0cf70ca10c3e0bda0b760b200aad0a3d09b00959090308c7086407da0776071206af06660610059f04fa046203f10380033702d3027c01e5018f013800e2007e0000))) else (if page < 32 then (0xafe0cc0264a015006802480e0060029002d5409402a011406802480e006e030014802a980cc036014009a0440108076000fd07c835419a0bc03e6783341840b005102801240910450220021fe0fd07c83541700b704c81e3e41aa0b705a826411008700c4001f20f4074032418209903c4001f20f106a832416a09903c5c01e008003881a00a0030012ff83e41e80f107402dc1320788003fc1f20f707a83c41d00d506102c01440709402d413206801a80c00520190047f83e41d00d706483041320789403e41aa0bc05a82a013206801c00d00600290045802000fd07a03b01c00bc04001f00c20580280083c41d00d806b83541920c205102641240910450123fc1e20cf0668304160070d706a82e0132094044021c031700b7050026412808804380633c19a0b00488230110010007ca41980c804801a00b8050027813409204401800440114c06601f40aa04d0248046000ff07e83b01cc0dc06102f016a0a203e6402400d005802a814009a049018004401c0089403e41e20e903400d406002900c80228008003f81ec0be04101e00e0060020cc04801f40aa04d02480c00400110044001e20ee07402f81600af03800dc05c029013c001e20ee07402f81600af05301c005dd00c205c02a41440a004902441140280084001fa0ec06e02f00f807903ad002500a804001a008203e01c00c00520200046c03141840b8051028013209204502180310007f83d81dc0de057810407e037a0030010004101b80bc0400199402a00e204901c00c005202400cff83e41d00e105b82640f1fa0f907403841b00b805a81e320120079034015c0a004f02480c005e0110060023d81ae0be05b82d414c09901b5c01e008003881a009a030008f141aa0c9ff07e83e41b00c905a82a40f16007002000fe06102c015c0a0020e9066032018a0c20448134093ec0be05c02dc15e09904380db3c1920b70578264110087d705f02e0146036f906a82f016a0a404c80d3e41aa0b50590264069fa0f503c81d6000f9074035416a09903c54029c144087014809ffc1fa0f107402bc0e1fe0f907a03c41d00b705a81e3f41ba06102efe83e41e80f10740360170078fd07c83d81e80f105c02a40f1e80bc05c02d4128034012d002500c005402000f204902080e00600290100023541920b805a82801320960447c83a01b00d706a82dc16a078,0x1adc1ab71a5319c61962190b1881181e17bb175716f3168f162c1594152314c0141b137612d2127c121911b6115310a1104a0fbf0f280eaa0e2c0daf0d170c990c0f0bab0b130a890a1809b4094308ed088a07e60783071f06fc0699062805c50562050c04d0047a0431040203ab0362031902b60287022401c1016b00c600630000) else (if page < 33 then (0x6002a413209404281540920450204440d0058028012408c044004780240100071034014009e0300178044018008f705b81e40ef9009003c81a00aa05002480c0040011002fc0218108078fe04302100fdfa0b805a826410a07903a8156980c906282140e205c02a8134023fe0fd07583981c80cf06683241840ba051027812408a0267083681740a104c82481157007801f40f207103401400615007b02d00fc05001e00e7903c41c80c205802bc1540a6051023805de00e807003601980c9062024011005002466021810804ccc06401840a20119702b80fe03001780a804c00efc07c03901a80bc05c02d415209904281e4069fe0df030817eaa032012008a04301a00b0050024811006002f0100044015e00c803081440235f812408a0420028009fe0f606c035c19e0c904b015bd81840b805b825812408a043021006d700b5050026412c08802a805400b800860420103f010c08403e5b0218108036fc061028812408a04201f0084004cf05b82a4132088043811c01fc20d805c02dc13e09904a0222bf822f241840c005b829814409904902381140870270103c012008003881a009a0200088023c41d80e806782bc0e0051e806c030c110048f80548264112078f004302100e1ee0f305c02d4128034c705a705b028813c036011007b841be0d705d027012408ac804801a00b004d02480c00400110040017fc1e60b705a829813209601b7f03e015c07802080fe980cc03e81c40aa050026803000b5fc1fc07ef207503a41920c2054828a641120480147d82ec1700b705a829812c036afc55504949c0b403a00f00700152102d00e803c01c0054540b403a00f0070015c80d4066032016808403a011007803800ab404201d008803c01c00500180097502100880140060024cc08402200500180091604b015806c01800b801a2c09601b007803001700345012805401a0070030015f804c824811408903c0123f813209204502240fc048cc064831418009004281f40a00400180080022008,0x16ef167f161b1584155514cb149c146d140a139912db1285122111cb114110b71088104c0fe80f510f220e610e250dd90d760cf90c890c5a0c2b0bfc0b8c0b290ac60aae0a0a099a0944090808cc089d085407ee0798070e06ab066205f105cc0576054704e404bf0475042b03e1035802e9029f025501fe01a7015000fa00a40000) else (0x3e41e80e806c030017007e03c0102900d606403000d00500248110080008cf063029813e099044021e000ff07e83b01c20ba05a828013c099049023011407cab035818007f03b016009e049020005b5019808403a01700b005502681240280110040016aa03201700b5050026412c08a04401a00b005002481100480180060028011c80d406603141800870207e03e00f004101ef3030016c0ae0538218080037f105802bc15408e043021008203f01bf203501980c80628308093c20c205c02d41440a004c82200f20590248063f41c20d806a831016a09402a7603401840a204902181080540267e02180f8006fc04381f0009d00e1066832418c09904401232418e0a604c823811008702b013b0013209702000dc02fec0d8061825810c08402b4001e20ee0760384122070be03fc1f20e806c02e016a08003e81e00d805c01e7c832012007903401340920390180080022008002fc83cc16e0b5053026412c036f907883841920990488238110070aa80c805a826412a08a03401600a0049022009001800a0045f81fc08003f81e80ec07102f013ffc1fa0f907403601700b705af8038010007f03881a00c2055028013c041f80f007002040f8041fe0780380102041ff07e83e41ec0e805c02d40f1f808503e001be41ec0e806a82dc16a09903c6402400d005802a8140092030010004400b900860420122000ff07b03c41bc0be05781fbf41aa0b805a82140690007e83c41de0ec072037019e0c205e02880f90007883b81d80cf06682c00e1700b505002741320960440063fc19e0b7050027c10fc00d404802000e806102e01600aa0500180080022005ff07e83b81ce0de05b817c08203ff407282f01700b504a00d2000fd07883901b80d006102f01600a203e01c2a00fe05a02080fc05001cd604302100adfe0e106b831816e09904b015af016a0a904c82500f207502ae002a414e08402000dab810c0840176603200fa06802c015409a0490088022000ff07e83b81cc0e406f030817c0a203f57f06102d814409e04e00dbf01e20ef03f01f009dd80d0066830c11804c8003841bc0dc06802640c160070035018008003c81840a004d02000833c1920b7053026412408a043803f841ae0b805b828013209400c67021810804eddc5a706102880b404202080fc05e022,0x1a5219e21964190e185c17de173a164515ef15b3155014d3147d13e61383131312e412b5125211e21199114310ec10470fa30f400ed00e0f0d9e0d3b0cb10c680c2c0bc90b9a0b370aad0a7e0a1a09d1093908d5087208290778070806b2061a05c40595053204cf0486045703da034f02f602ad0264020d0182011200af00800000))))) else (if page < 40 then (if page < 37 then (if page < 35 then (0x5540a68228108044012005001800a0047583341780b00578290119fe0f907403601ae0c105c01e2000fd07a03b017806102e8136aa024411e08a027803c015760b705802bc11c08701770033010006c03081540a004d024808000b0007f83f41f20f407303901b00b805a821c0f8078fd07c832415009103800a2a00b404101f80bc05001cfd076034019e0cd05d02781380920460228099c00cc04001e40d806102a814009a020002f8833c1840a2050024812208a04400438019807d03c818409a04901000169814006603000c205c028013408804101f00e0019e20d006782a011007f02080fc050010fd06a82dc16a09904680d3f41e20ef074839419c0bc057027813809204501f00ddf00f007002040e0041f1070828012208e0440043e81d60cf06502f415f0007e83d01c00d406602f014009c048823811007c0308043f419a0b505802a814808ca703380dc06102b814009e0490076703300c2051024f8833c15e0910460220021e00cc0308144093e00ae02080c7c419a0b00488238110010cc054829c10804c01b6683241600910470220021a80b6057015008203fb005002441160880086c030816e0b5054828814009904902281100188003f41f20e806c02dc16a078e106682a41320910440042e01460990140042000f107083601ae0cf0500182980cc03e81840a004d0220032980cc03e81540a004d024803298140066030010006102d814009a04402080e0041fe0fd07a03c41cc0e406102f014407cfd07c83d01e20d806482e00f1b68c6a0c206002e808404001d5502900d4064017c0b805802b81540a00490220050011fe0df06d035c17409c049022bfc1fa0eb0678334155fe0fd07c03d41cc0d406783341840b5055028b8019808003601840b805802801340880200064b815c06e01d80dc06002f0136a83241700b50500264110018ff07e83c41d80e606e03081780b505101f2c010007f83f41d80e607003081780b505102000f806102c0140041ae0cf053026411c088043fe02100f8004fd06a83341920b504c8153f41b00d5066832416a09902a7f83f41e20c905781c33010805c028013408803d00a0030010005d805c02d4140099043806002b0007f83e41e20e806c03401840b805a82880f0070a403200ae055028013c0920440047083201800a104c81a00ae0500268110080030008fc83a81cc0e406102f01760b805a8290144094,0x1b6f1aef1a991a3619d219791923189917f4179e174816b1162715aa153a1495141813c2131112c812721229116a111410a3106710110fd50fa60f500f070eb10e680e1f0d880d240cce0c920c2e0bca0b660ac10a4409e1097b08c90866081d078606ef068b0628059e04c5046f044003ea0387033e02b4025101ac013b00970000) else (if page < 36 then (0x14d042015408803501200300100059a02d00fa05502080d4048019d405a027012a09204502100ab4c06e83300d8055028013400b9006802c01540a004901a8090022005f006402c014008803801840a30007e83e41e80ec066830417e0bc04f024811407cc803401600a00490220090028011002d3019806c03081540a004d002d3019806c02e01540a004d002fc03241600a004401e0098010b0050027412208e04400439c1520a70510248114084d706482e0140099044021c031fa0fa07c83d01d80c105e01f3f41a00cd06202e813c0920460228099e40ba05a02cc14409201d80d6aa0240114084028011006a030010006402200a002c802100aa05002480d4060024010004400b2008402a81400920300120080028011002d0010007f02080dc06a03001053819c07f03881840a004f023003bfc1f20f406c035c1820b803c5802801160880085c0280132096044015402a005b805782a4140099048821c050010b504c80a2000f807883b81d80b005401a4092028fb05702ac1156008003f41e80ec07002f010006102c014009a020c804801600a004f0248110040011004001ef01700b50520250076037019f983601ae0d506202d4128054e004802000fe06102c014009e02f0100044011dc0be05802a811c08604200bbc41980c2051028012408a04401840a204900870032012008003401840b80580280124040011003dc02a413208901400435c1aa0b80500264128088043ff83c41d80e806082bc0e1e20e806783341600af0384001fe0fd07a83c41d80e806102d41600a203e01c3f81f0078030817c09f4c07c03300f006c0308154092011c804801a00b004d02480c0040011002f0828012208e0440144021fe0f005f02c015e0aa03800b802200f003d81061028813c09c021008abf83501840a204f02700a97807c02000f206802a80d4033d20c905a82c0140099048822010a010b803f01e00cc04001c40d006102800c3341600a00488238110010fd06e03541920b504c82140a9fa0f407303901b80d806a83081780b3051027813809404902280f8054f8066832416a09903e01e00a9fa0cd05e02d414009d04cf8038012008003881a00c205e02c01400600200088023d81840b8059029812c08a043021006d6c0a204e024811408401b0013c01c008003e81c40d006102c01540a0030010554045021810800ae806c033c19a0c9044021c091f20f406d83601aa0c405a8264128054,0x1bd91b681b041aa11a3d19c0195d18b8183b17d71773171016ba16641601159e152114be1417138d1303129f122e11cb118f112c10bc109a101c0fed0f480ebe0e5b0df80d610cfe0c670bc30b7a0b170ac10a6b09c6097d090c088f083907af075606fd0699061c059e054804e50400039d03470296021901b6011f00e0007d0000) else (0x4001f00d5064827813809904402180fc07c03c01232418e099044021c0ac04e900420140088030012005002200e006002000bfa0d506002a413204001a7e83e01aa0a904c81e00693405a02cc15209901e00e006a029012006402971042013409202400a002000b520990448043e01820a904c82000f2028f806c03541860b404a01e40a8035b604302100fe04101fec03541700a004c8258110085a403200d00580278124022008003f883341780b00550290119a80c105f82bc0fc054d405a027012a08400a6082a413206101470030415209901470033010007d03081600a004d022008002398092045013000c004fd06a828013a0990430042000ff07e83e41e20e807203081780b005482880f8070b0832012006802c0140092020008801e6a08402481100480140088016f80f907a835410007d03081340790007883b01d00b005701fc0de02fc803401840b004d0248090028008002d7f064027010e04801d7e03c41a207c0270133541a00cd06502940997c07e03d410007d0360170078035e806c03541920c6044016408b5c090038813c09a03e0178098040011d406601f40c205dd405a028813c09c04a821c109e00c10548264051b00d5064824011008703881840a3fc09004381f80a004401a80c0040019008d802bc1540a604701fc0e206fe806c033c1920c40440123301200710308146800c005a02000e804201e00e0060015f40f207703981c80ca06102f4145f80f004001f40e807103401840a004d01e00c3f41f20d506683040f9fe0d8061825810c08402b6402100d0057028012408802400a00300100058003f41d80dc05e01e40ea035e506a8264118088042dd00510278138022b4c09c00e5d0051027804401ec803401600a004d0248090028008002e302bc152096048822010ffa0d50500274132091bc03fc1f00f706b82d01000790340160033aa0cd06082741335f822009004381400920300107f83e41d00d806a830417007d03a80d7b018608c03e81840bb9e0cd05802801220880085f01f20d806a830c12808003e81b00a803cc40520274132088042fc033811408604281e0092047,0x186717c2176c16d5167f16291591152d14fe14a8143813ef138c131b12c5127c123311f711bb113110e810920fe00f620efe0e8d0e1c0d9f0d530d0a0cc10c500bed0b700b340ad10a950a25099b093808e208a6082907b9072206d9068305ec0588053f050004db049c041f03c9038002f502b9025301d6018d013700ac00630000))) else (if page < 38 then (0x66030012007d02a81240800300100044011f80c105f82dc0f802ed805c026412c09004402100aa05002480c00480200088017301900c003e81a00b00550248100022008b80538280132088043815402a005a403200d0058024810c011fc0fb07903bc1b40ba03d7e838413a099042c80210020004b520da064030814404800f7f83f41e80f107303081520a505101f2800fe064030009004101a80a40410007b83c81e20e806803081600a20385c410805502680a402800c00400173003201840a204e016809004201d008803c01cd806b82dc15209904a0220031980840260013601a80b805a027813809904b022811008400c6602280980060025482641120489401a0070030014808c011fa0f107083341840bc05802880f8070fe06a015008203f01bd200d005702a814009e04d0248023a01700b705782a4148088b8821008802900a0030010005aa80c804802280d005502781240600200088028010007f8052025011008503c0154092045aaa0fc04901f2000fd07c83d01b80d806102e01520a204f027012408a03e01e3f810807e0027e83e817c0bb05902bfe41e20a90530290132088f907a83500ea05401af8838413209104402140215fc180040bc03e00fe07903b01a00c204901c6c03541700a004c821c042015a003000fe04101a80a4041fe0f1074038419e0708883e019c08603c012404c016008802000ff00f105f02c01540a603f01e005dfa0f107402d816008604201c008203fe806a83401320880430210098048d506702a4128088043013809910070828413204d02480c00520119904b82400fe07903b8042000fd07a03b01cc0e406e030814409e04902280f9f00d505482640f807801a6602400d805c027813408803001000440110007f83e41ea0f107403601aa0c205c02c01440780387f03f00f804101f80de000fd07d03700f207501ada021c068004fe07b83c81de0d605b7f83b81d60b705802bc14c02ea403200f2068028012408802900cff032013c09c02d012008203f00e7e02d810c07c014809ff81f80c004081c7381600aa05302380fe071037ec03541800b504c822010e04001b0063601520a7050026410e02900c440180090047821c0a00400180044018008,0x196f18e5189c17de175416e4168d163715fb15cc157314f614851407139612fc1299126a11d31197116811111094104b0fda0f840f200e6c0dfc0dca0cfe0ccf0c860c300be70b910b6c0afb0a980a4109f8096d08fd0880081007ad073c06e6064105eb056104af0466040f03e00397033402c30253020a01ce016b00ee008b0000) else (if page < 39 then (0x2c01554120010cc20c80610123a81740ae055fc83d40fa075fb05b02cc065fe0bf01f80de2c00c004f107781bebf0240021b20990308167fc1f20f107403601840b805a82c01440780387c82f01740b805b02d414809404900d0065e00e004001fc0e206c030816009e0300107703781a00cf06502b813c09002700bc023dc0cf06102f816a0b0057829412408a0176102bc1520a505002641240910450043a01840b805b82c01520920450220051a00cf06102c01440a00490244110010f104881c40b80580268124088029008f803800fe07103601840b804f0180083c012008003881b009202901000440194006001e40c204101f00c00334c06601b00c205b02781340191004801a40a002901280800237807c02000f207402480a40336007002000c205502681240416007002000c205e02a81340936007001f40e206102f0134041d20cc064031410804d024ea833415209404402140090007c839c1ae0c905c01e3901980c8062821009a049d805b82a41400990438063841aa0b804e8264110018f107603a019e0af04881c2500a803400a404c011002c9814c06601b00b804e00687023805c01e008003c00d4a06501a80b404e025810a8c0c6033015809c04700351018806402a013008a00487023809c02e00f003c00d40060010407c03501480834015209d04c8244021fa0e1050027412808cfd07883a01a00c10387e83cc16e0b505480d35c1920a604c823810fd00d8067830c098048ea06d03381960c20257e030017a0ba05a02739815c0a8053821804dcc0d6067031c10c046e6067032018e0860234c816407201d00d8067ac0b604f025c10c016ce04f024011e0860074041fc0fc07c0380181b80d806182500a9aa0c9055826410b780b8052024c069c20c00548264053f20f707403601920c005c02dc14e099044021409004000c44419c0c0043015c08002600b0044010007,0x15b615841552152314f414c5149614741452142d13fe136712dd125311c9113f10c210450fc80f4b0ece0e510ded0d890d250cc10c5d0bf90b950b3f0ae90a920a3c09e60990093a08e3088c083507de0787073006d90682063905f005a7055e051504cc0483043a03f103a8035f031502cc0283023901fd01c101850149008b0000) else (0x5801f00e004001f40f00500268124082019e006602000d806102e01600a004d024808000bf00ec06e03541a008c04281e0099e20ec074034016008103e8186c014009104602200e2061028c001fa0f107483701a00c205e02c014407c0387c033c19a0b705a82bc1320780244a4108055026809002800c00400163005802a80d405202000c8058011f00c104c81e00c2028e906481a4053f20c005a02a4132086038814006a02900a7003601aa0c906002e01520a104c8214040018e807303601ac0cd06483001100850240103a01ae0cf06482641220880247a03701b00d5051022810c08402a5802000ff07e83e41cc0e407003341840b7051027812408a03f01f00de06102c01540a0020a481e807c03c01d80c8055800a104c8184080021ff07e83e41e80e807203701840b805101f00f1fe0fd07c83d01b00d705c01e3fc1fa0f907a03981c80dc06102880f9f00c803881a40535f812400a0030013e41d00cd0648308144099049024011404e024004377030814405a02100e804401e00e7403601ae0c005c02040f00710308103f41f20f60740360170078a703380e206102b814009e046017803be41e80e806402e0132078030817c09e048c8054829c0fe04802080ff3810007f03881b00d0061028013c08c0300077f83f41f20f407402e016e078fd066828013a0990460217f41b80d506182640f207502a00d65006802380e0060029012001fe018008103881864810c084005ea82a4132091044021408b5f819e0cd05802801100108003fc1f40f604f823c0fd0007e83d01cc0e4066830814409e04902280f97105701b806002f015009801dfa0ec05d82c015e0a40467082a4132029e105482640e2029f206d03501a6052f206d03581a6052b5054826406a019cc04e024011a084f205d02d81680b3f205d02d8166032f205d02d0166032ea05982b8157fc08603f001abf83e0184078afe0fc06101f2bf82d8138036afe0f006101c3c01d2069014fc83a40e0069f107481a40515500140060027f03dc0f2077,0x174316b8162115b1154e14eb145313e31372130112b8128911ff116810de107b100b0ee40e8d0e440dad0d4a0ccd0c910c520bae0b3b0abe0a6809ea0960090a0873081007ba074a06e606aa067b062505cc057504dd0479042303f403b8037c0340030402c8028c0250021401e501b601840152012000ee00bf00900061002f0000)))) else (if page < 43 then (if page < 41 then (0x1fe0fd07883a019e0b0048e702b8142099048823c10c00ee806b83341920c205102641240910450123fc1fa0f907603981c80d506102f014407cff07e83e41cc0dc06102f014407ccf06482bc152096044021ebf033c19a0a9047022002155019009004501a00b004f0268124060011007002aaa03c018009004502000e20680280104070019008802abf15502901100640240114068027812c0920440180030015f20f105c02a41480880145b82bc1520a404c82200511005482640c205002680c005201900880230015207902c8154080029e806002d41600a90440210080036afc0f106782bc1100850087f835c16e0b5057829812c036b0038010006102a814009a019008ca015e0a704380e00600290120023841800a10200084023920c5060021c08a040f906482dc16a0a9048822010ff20d506002e012808d02000d3801920c004881a4092040b803f81e00c003881b00c204f02000c2c014c07003300c205c02c014009e04d022008001f4c06601840b60500278134089f80e006602000fa07403081600a004d0220083541920a904c8244110085fc07002000fa06c03081540a004901a8083541800b805a826411008702b0100031e20e8067832415e09104401c0021920c00288124081e20c005002200a20490200043d81bc0c9060026410e0560207883b41c00cc06001e40b00550280110080020f107403241800a004c824409004000c8042e00f006001b80d00500268100061aa0c905c02d41320880308084023d00d8067832411004d0228017200e2058028013409202900a002000b9e0c605b829813e088043fc03000d204902000a7c41800b0047022008000d002c441b00b804c825811008402200d404800c0040017e41920b005482901320880147e83401880c004601840ba05502053819c0c003881840ae05002000bc01c007f00570240100071036014009e030017809802200e0044001f20f107403601a00c205c02c014407803857e07403981a00c205c02b81520a704902281100280130042980cc06001b00b80490220100023920c5060010002200dd40420150009980b4e0ba05102780b6022fd07c83a01c20b504c81e3c41c20d404c81a40c20548003f41d80e106e03601a00a004f024811407903a80d75018209903081500517c07e03501980740308150083d00d806803241840b805102801320920450120031d00c205b82c01520990490228110028a003000fa0790208064023d80da05a82c015409e0490244114085,0x1c711c1b1bb81b2e1aa41a3419de198518de182a1769171316bd163215dc156c151314b0143f13ce1385133c12d91276122011a210fd109910020fac0f220ea50e350df90d960d330c9c0c120ba10b310ace0a5109fb09b2094f08aa084707d7074c069b0603054204d104880459040003aa035402a2025901f5015100d4007d0000) else (if page < 42 then (0x1980b404801b00c205502480d0060020aa814806401a00c205802b81540a00490050022bf155015009004501a00a004901800a404c020008802800ddc0ec075833c19a0bb059df82d008203f01a7882d013207102800e0068011afc554070032012008a04001f40d006102a8140092030010002a500c105f82d015006802480e00680300148023c41a00cf057824411007f02080fc0210007f83b81c20d705f02dc0fd5f81e20cd06102881400990490228021e20cd06102881400990490244114010afc0f1074033c1840b805782a414409204502200215501520a504500280091107882d015209903c01c00c204101a0047f41f20f106a82a4132078fd07883841aa0d006102f01600a203e01c3f41e80f1076037018207cafc554070032012008a04001a00c205c02c0140092030010002a8012806002000d004101c00c00520260100022aa05c415009003401400600290100044014008a003f417a08002080e0060020bc03f41ea0d504001e40d005801c5001fe0bf05781e40c2041018006622055024809003200c0040017e41d2069024d540a404a01900a803401600a004901c00c005200a0044a016c0b405401a00820340180022e00f004001f40e206802780c2aa044410a04f02300dc0520190088028011f20f107603a01c20c905801c3801ba0d4066027c0b94006002d816809e04001680680300148082bf03c41d00d806483081440a004902281100480085801c007f03e81840b80500278083fc1f20f1074036016e09903c7e83e41d00d806a8304132078b8034019e0c90630238100071034017c0a004e02681240614006001fc0e204101b80a4041800a8048010407003701780a40400110070022220c0054010407c03801800a404c02000457e07c83c41d00e105002200e001094035c1920af04c823810e03801800a4048008d805c0288140099044021c0300158003841b60d8068033c19a0609704a015c0a803700e006002f014809801c008aa814105402400d0038014808002200a0045801c008003c81c40c20550268083e41e20cd06482641100850247c83c41920c404c8244110048b803c00fe07903881a00a002fef07402c015e0a9052023c110028aa812805401a009203801800a402e00a0045801c007d03c818409a0490105a028412207901c80d00530007f83f41ec0eb06f033c0fd6007001f40f206102a81400920209403fc1e20b4054023810c06801c00d00520089901a00a3c41c20c205782881320920488228110010b404f016807403400f0073c41840b805782a414c0a2049024411408801700a00215f81e20cf06682c011008700857e088024009e0490178044010005,0x1e5d1de01d461c851c2f1bf31b901ac21a2a19ad194918c9184c17a5175916ce167815ee159814ca14321398133412c3125211ee11bf110b109a10360fa90f460efd0e720dcb0d5a0cf70c940bd50b710ada0a4f09dc094408d4087007d8074b06da0677061405b0054004b3044f03f903950324028c026a01e0018a00d900730000) else (0x5801c00ce05a01fc0c205802801040680209402d015006802480e006e0340187883601a00c905802a41220880438120050010b003e41e20e807002d012207002800d004155019808a04201b00b80550280134048019005002000bae0cf05b82a4122088043e301fc0cc06102f813808e03a00f0070014006f006701fc0e2068030814009e0460077803300fa07103401840a004d02200c0019d00b8054823c10e028ff07c83a01aa0c105c02dc0f12008402a81400920300120080032011002d801fc0e005a01840b00500278104068020ff07e83e41e20ef061030417e0a203e5801c007f03081600a004f0208082000ff07b03c41bc0c105781fac00e003f81f40c205702800800336007002000fe06102e015c0400198003c41d00cd04881c2000e805a01c00c205102480d3e41e60dc06d83601aa0c402a55409402a00d004701c00a40140080027403601a00c906102c01440a004902441140480085802800ff07e83d01d80e004001840b005502801040700300107c83d01d00d706482e016e078f907a03a41920b401a5c01e007103701a00c204f020dc01e007d03881a009e0410187f83e41e80d806082dc0f1680340148026d013209101a6402d013209101a7e83e41e20d005801c00dffe0fd07c83981c80d8068033c19a0c205c02dc14409204602280fc0780267402d013209101a7c83c01d00c905a026410006102481040690007c83a016e0b404c81e00ac0348003e41d00d705b82640f1ae0c905b82bc132091043fc83c41d00d806803081820b005102640f0070e806c03401920b404c81840b203400cf8832416803901b80d0053c008003c81840ae05002780c004001100700300115501920c7045013c08e00a940354192099046022010a03801800a404c008f705b02a014e08601350024411c08803881840a3e20ee0740334122070e006401840ae055028013c09a0490100022500b405401a009203801a00c005200ff807883801900b4028013408804101a00a7e41e20ec068033c15e0910387e83e41e20ee06802c00e128054029c14408703400c00520240047f83e41e20ec06802c015e070f006402000fe071034015409e049004001ebf03c41840a2050026412408a04401840a2049b803c00fe071034018409fe20cf06682bc12208800850018008002080ec070030017fc83d01e20d706a82e016e078a482a00d00300148098048008ff07c83c41d00d506082dc0f16007f837c1a208003081600a0020,0x1c2f1ba41b331a9c1a11195d1907187017f31769172016bd163315a8152b14ba145613e51374132a12c6126311e3113f107310100fc70f630eff0ea90e7a0e4b0e0f0db90cc70c8b0c010b900b390ae30a4c09cf097908d5087c07e4079b074506fc067205f4056a050704b1043303d0034602ac025501ff019b013800d400710000))) else (if page < 44 then (0x3e01e00c806002a413209104201840b00550280124080015c005482640a20490205e01f00c005c026410a08003b01a00b00550206002e016a09904281e40ea0550204001fc0fc07d03e01ee0f407803b81d80eb07503a41d00e707303941c80e307103801b80db06d035c1a80d306803301960ca064031c18807f83e81ec0ee06f02dc0fd800a904c825012208502481140815f819009003401840ae04901c00a4040008003e7032018007f03701a00c2055028010005e029003d7e054826410e06102a8124052019008802000b55019808a03881840aa04d0120064014008002fe03d01c00d806a83301880b805a826412c08802e0153e41d00c004c821c0c20510268103f01f20e9066030015206102201000520190047c83a01c20c606002441100480204a015006d03400e0052007e006402000d006102b814009e0490100022000f906082f816a0b00505f02e015e0a9047022010e02e0145a906102880b404201d008803d7104a811006a00c0040016980cc038817009a044008d5406802c012208a04400bc01e00a003fc83c41ae0d505c02dc16a078ef05d02b8157c0c0fe07d03d81c40d2029e807382e01600a9051024811408801474035c1aa0d006483081440920450220091e20e806b835419e0c90440123241880b504a024410b32025002d54047822802200f0057f030413207e03080a3801be0cf030817ee00fd07682000e206802800c3f41e80d806a833412808502a55505400a2800fc07003001520a704201f00e20350180083e01d00d006482200f006102c81200330007f83d81e20e406f030817c0b305101fb081700b7054828812409104501e40d2049b003c41be091044021410006102c014009e0200087c83cc1e20d806a82e016e078e106c03541a40c404a01f40ba04d8003e41e20d806803081700b005101c00d2049014f883b41a20af053023805df20f306f03601ae0d5063015a000f907883a01b00d706a82e01680af03c00d2d00fe07d03d80d003c01cf9070832416807101c00d3fc1f20e806c030416e078b804401e009003881b80d005001000440112805a02a010e06801c00d0060008f6077039c1920c6054829bfc1dc0b705782a411c02e880300150090040014008203801800a4040011004001e5011005402400d205001c00c0052020008802000f2808802a012006902800e0060029010004401e008003d0018007d0388104070020e806c03401920c2060828814009204882280900109704a015c0a803700f807003001780a404c008aa8111064831c11408502780dc0520190088028011f20f105e02d00f807101a7e83e41d00e106a82e00f1e20c005a01c40c2034,0x1e5e1da01d571cbf1c4f1a3d19cd1933188f17f5175b16aa163a15a3153314dc145213fb138b132512ce127711f711941165110c108f10050fa20f590f370eeb0ea20e660e020d9f0d7a0ce20c650bda0b500aab0a4809d8093308dd087a07e2078c073606e0065505e4058e0538048603e1032f02d80234019c00f5009f00490000) else (if page < 45 then (0x7f03c01800ae030815c0a004001b809b5018009904381d00b8058024810006a011f9074039c1b00d405c02d014e07802a80d7d01e00e806c0300170078036018409e04001b80bf3012007d030814009a0440180080022008f807803801a80cd06403141800b804c8240110085028010000f3806102881340319e0c906102dc14c0a204c824812208a043e002c0138091044021c0c20510278100031c00c804001e40d006102b814009e0490100017fc1aa0c005c02a413c09c04c821c0ac04001b7e03c018006803081540a004001a80c3e01e20e006783001220810380184081f20e106c03401800a003e01740aa04d0207803800fe07103401840b00500278082e00f907803981c80cc064030016e0a904c82440fc06802000e405f7007803000d0050027813408002ff907703981c80cd06002f016e07e03e0103fc1fa0f907b03b81cc0e406102f814407eff07c83981c80d506002940f8040f906c030016e099044021c0800390108046640f203901bd501a8074030815409a04900a5301e20ed02e014009a044006440180090030813408002900c8022520f9070835c1800550268124080029002ca41f20e9060014009c04d0248100010005a603f01c20dd06a8330180050026811008000caa814807c83c41d208a02c013c09a0490050022f80fc04001f40f405c02680d6900c803881840b004902200a4011e80ec07403941aa0858003c41d80e807082440e15502aa08a02a811006a0240060028010006b0813409202400a002000b1006002400a004f02000bc0520058803e41c20d50648300142099043810006000c0047c83c41d00e106002c41320840340120081f20e806783341800990240102aa0520190068030815409e0490050022500e106002640d003801800a404800894030016c0a803401000600290120022000f907a03601800b704c81e00ac040ee06f03401940c606001380814907e83841b80cc06002b81320790388124080011a603f41c20dd06603000e20490200046e00f006001fc0e206802801340800119a02d00fa07901c00d4048014f807483001520990488234092040014ea830015209903e0100069f00e9064830015209904882100c20550280124081f20c905802a414c0a404c8223201800a604b824411c08804201a00a004902201000480140088023001420910200087f81ec0c606002e016e0ae053025812208804381fc06c02fcc06002100fa06c02a814008002400c80222207d03080f003a0140088032220f9078833418009902a810006a024006002000bf20c005c02d013205102781000230007f83e41e20e806a030013209103c01c00c205f02e01600a00400107f83e41e20e806782440e16008083e41e20c002c014009a040010534180099043813409204000a0023c01980c004001a00c20550280100060005,0x20331fb61f2c1ea21dfe1d741ca91c6d1be31b591ac21a2b19ae193118a7182a175116e0165615cc155c14d214a3143f13db136a12df125411bc112210be104d10040fad0f200ec90e580db30d290cc60c460bc80b4a0acc0a6909c4094608c8086407e7079106ed068a05b2057604b8042e03ca032502b501cf017900fb008a0000) else (0x6103001700b705802a414c0a104c822810e04902000e40600290078023e41cc0dc06c03481940c004881500920450200017e41c00d906403001700b0054829814809e04c824410806802c01240880400180080011f20c905c02a413209604a0220092029e006002dc1600aa0530284138090047013c080020007ea83001700a904f0270132087030817c09e04001b7c83501800b0054829814209904a821c0d006102c01240800300120023001520a004c8124080039c005882a408000f003fc83c41800b805b82c0152088043010001fe00c806001f40d006102c01240880400180023541800a004c822008003901be783201800a9044021c0d005802801240880400120050010005d7060028013208802000e406a018f906a83001400990440100072018b8034419a0c004881e40d80610280100060029c005b02d0080039014e002640800390145c025c0f006002b80d004f02000dc023ac0c00308164092040be04001ec0f006a830017009903c01a00c2050026810006a030ff07e83e41cc0e406a83341840a203e6603200d8068030815409a0490088023401700af05482441100870140042900c803401840ae050027812400b0007f83e81ec0ec07583801ac0ce05781f80bd5f819e0cd05482441100870087003301800a904c824410807102a8124080020,0xf470e620dbe0ca50c280b770ad309ee0998094f08c5082e07cb0700069006200588053f05030485043c037002f302760206019500fd00970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2908 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7871+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7871 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7871 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7871 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7871 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7871 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7871 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7871 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7871 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7871 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7871 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7871 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7871 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7871 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7871 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7871 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7871 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7871 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7871 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7871 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7871 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7871 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7871 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7871 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7871 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7871 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7871 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7871 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7871 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7871 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7871 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7871 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7871 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7871 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7871 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7871 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7871 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 7871 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 7871 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 7871 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 7871 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 7871 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 7871 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 7871 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 7871 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val) < 7871 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 28, refAt (2880+i.val) < 7871 ∧ rawSeed (2880+i.val) = rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2908) : refAt (i) < 7871 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_23 : i < 1472
  · by_cases hp0_11 : i < 704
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
      · by_cases hp5_8 : i < 512
        · by_cases hp5_6 : i < 384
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
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases hp9_10 : i < 640
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := seedPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases hp11_17 : i < 1088
      · by_cases hp11_14 : i < 896
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases hp17_20 : i < 1280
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
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases hp21_22 : i < 1408
            · have h := seedPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
  · by_cases hp23_34 : i < 2176
    · by_cases hp23_28 : i < 1792
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
      · by_cases hp28_31 : i < 1984
        · by_cases hp28_29 : i < 1856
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
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
    · by_cases hp34_40 : i < 2560
      · by_cases hp34_37 : i < 2368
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
        · by_cases hp37_38 : i < 2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases hp40_43 : i < 2752
        · by_cases hp40_41 : i < 2624
          · have h := seedPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases hp41_42 : i < 2688
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := seedPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases hp43_44 : i < 2816
          · have h := seedPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases hp44_45 : i < 2880
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7871, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2908) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7871, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2908
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x138304fd85a54260a08cb0b5484f6c2bfa009f0051802cc0f8208bf041d82d24013600a5006481fdc17c215ef08ed8010c112201e301ea8352c084608a505e7803ec119d01e38b4a84c14119616a909ed8026c2bfa00c9040c84ae4203607bf04a284e0c013e09fb03fb8476c11220be100218483404ee00a50106842e40f8208bf041d82d240a9204b9025a812dc119e16550a478518c11a20a6f053882a342846109b046680d9c215100c9840c84ae4203607bf04a284e0c027e169509828232c041a09fb0b5484f6c013e00a3005981f04117e083b05a48026c014a0a8b01ee8108c03c60037001f839e411220a5b00648233c0c020549084c85aca01930819095c8406c0f7e094509c18078c007e0891052d81f04117e083b05a485a5401660a8b0211839e4008616a901f180f74027e13050465808340aba09fb09ed857f4013e00a3004c802942caa08a50a31839a4097206350523805942bfe161f02a6809fc02f2058502c88523c11a20aa5068082b7c19020dd905408299415aa098b043b84174019208d30232815a40cde062103354078e15160423040c84ae4203607bf04a284e0c027e169509828232c041a09fb0b54857f40f8208bf041d82d24013600a503738078c07220549025c8233c2caa01010a318524a07230a8b021185a54014a009b0afe820642572101b03df8251427061305046580834027e06e700f185aa407c603dd04fd84f6c013e00a3005981f04117e083b05a480594242e0f490b4f80b3404fe08c304ae8269c118a0391007b80404213208cf0293814e42d6608d10464829e414ea0a5f0af082cf41696068501178508c0caa04f705808513c1199039185458108c2d2a00a5004d857f4103212b9080d81efc128a138309828232c041a013f03738078c13f616a9004f8028c016607c1045f820ec1692089101c88296c2caa08a503728518a0dcf06eb08f841b96112203dd040c84ae4203607bf04a284e0c027e08cb0106827ec27b607c1045f80eec09720e6900b28485c1e920f5f0166809fc118609a70a478234415c60e290b4c8134207230891052d82a2c084616a901ee820642572101b03df825142706013f0b4a84c141196020d04fd84f6c2bfa009f0051802cc0f8208bf041d82d24013600a5046780e44114a10990a2a85acc23e201e281c8c233c151604230b4a84c141196020d0b548027c014600b3004d8029401f2060100f181bac0dce03908300c233c11220a5b01ee82a2c103212b9080d81efc128a1383009f84c141196020d04fd84f6c0a9216b3050b81b920847169509828232c041a16a9004f8028c016607c1045f820ec10320b49004d80294076e03ab050d82854114a00fb007b8233c0dca0891052d8586203c70a8b0b4a84c141196020d04fd85aa4013e00a3005981f04117e083b040c82d24013600a500f1803fc01ee010101ea842642d5608ce80f1c5aa407c603dd054585a54260a08cb0106827ec27b615fd004f8028c016607c1045f820ec10320b49004d8029411220a5b056d85954020a10990a3180f542d56161f0b0d8229411220819095c8406c0f7e094509c1804fc1196020d04fd81f04117e0165090b83d7c04fe01e304618523c11a20ef503008108c0bf601db021d8508c159204f702d543bd615c60aa502148106c148e0e29072ac194c15770abb026942b6e11220a5b0b5480f8c07ba0a8b040c84ae4203607bf04a284e0c027e169509828232c041a09fb09ed857f4013e00a3005981f04117e083b05a48026c014a08cf072a82294213214630a2a8433c2d560527090b8376c1cd208d1046182b6c16320aa502f583c9a1cab08cf044882a2c2d2a1305046580834103212b9080d81efc128a138304fd85aa427b615fd004f8028c016607c1045f820ec1692009b0052803e407aa16ab02018285c1caa06e482aec20642572101b03df82514270609fb0b4a84c14119616a909ed857f4013e00a3005981f04117e083b05a48026c014a10430452803ec01f200f704678224414b60a9902ae815240b4606d505d18231c179e1619050d839e417c206eb072ac450c118616810114858ec269a08cd09b5809c404b208d285f0c20642572101b03df82514270609fb08ec81fda179f0891040c84ae4203607bf04a284e0c13f615fd053782a2c151a07f709068233423b202c707b080e9c1e1208d085d1c296c1f360a6f077a42a66041a02090a218231a0abb1305046584f6c103212b9080d81efc128a1383046785adc11220a5b0afe81f04117e083b05a483954070606e50463814fc24f20ef504688166c119a16a306e780d84027a01430169809a41186055d06dc41b96260a07c1045f820ec10320b490afe84ae4203607bf04a284e0c119e0891052d83954119613db0b5b804fc0dca0aa5046885a8c0a4e059b029f83bd20dcb0819095c8406c0f7e094509c1804fc260a08cb09ed8233c2d6e0891052d857f40f8208bf041d82d241f3605270468817ac174603bb0b5580e9c2196040301f985a7c134e1429043b859e4118905278afe8059404fe08cf0465808ac166e16a306df80d9406c2025902cd8582411a50391898281f04117e083b040c82d242bfa12b9080d81efc128a138304488296c1caa03e301ee8232c27b616b704aa80e4407260527009f82f842196027f09fc82f3c085605e502f581b94273208d1054c84be424ca16a289fcc232c14fa0aa5046882cdc2d46059b09fc4149e11220a5b040c84ae4203607bf04a284e0c260a08cb03e0822fc10760b49046380e940a7e127907cc83e6c0be60ef5046881b94153a059b0b5184e64148e014302878149a1cab0891046584f6c0fee10b9046380e940a7e0f9b01ea82fac1ca916b784488296c2bfa0a6f054583e6c0fee08c70b48c0834217110438b4a84c14119616a909ed857f4013e00a303e0822fc1076081905a4802942572101b03df80fdc2d6e0a8b054181fdc241a08770ae1805d4003e08c508218421c222a169100b345ade07ee16a90b4a8027c014600b303e0822fc2d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e3029f8233c0202148f0b0e4078e2d2a009f0afe84c14119616a909ed84ae4041a0819080d81efc128a1383009f8028c014a00c903c38059402ea120d05458108c07c603dd013f81c54016607c1045f820ec1692009b01ea839e41ac60521028d85a7c112208c5007b804042d5a08cf06df809ac11a20797096240326103212b9080d81efc128a) (ReplayFast.packedGroup 0 0xc98b5484f6c2bfa00a3005280834027e00c903c38059404fe))))
def a0 : List (Nat × Nat) := [(100,0x70030015209904381840aa04902000e4052005), (659,0x1c00d4064030015209904881f40f006802c015409204402000c0040008), (686,0x6002a4132087024810007200f), (883,0x5482440d005802801240880290120050022005), (1356,0x3001700b504c822010e06102c8124080018), (1373,0x7d83b01b80db066831011804c), (1489,0x7c83a01b00d505c02d4152099044021c068018), (1834,0x3f41e80ec06e036c19a0c405e02300f804c), (2888,0x32012006803081540a00490180080022005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b040c82d24071500c1841d820640f8208bf00648282c2d2a1305046585aa427b615fd004f8028c01660b4900528078c118e020d00f3841fc01820105007f81c3c119e089100b2834a4059a0175046880e2e0ad20527054685a9407130dc103fb4079e2d2a130504658078c118e020d041d820640f8208bf00648282c14ba07bf095c8406c184216a909ed857f4013e00b3004c82d24014a039f01d182244020208cf09f482334151a16a5095f8166c07e20da5043b8234c03ce08d1011580d5c288a02690141c264c04f7027b082e4079e10ee08cf04668166c151a08c70afe84c1411960adf033f854d41e1a124d077382324118a11510af881e2c03ce0ba90b298230a0183169509828232c03c608c70106820ec103207c1045f8032414160a5d03df84ae420360c210b5484f6c2bfa009f0051802cc01320b490052841fc07aa12e1052680ec41192015300b780b3404fe031f061c85a9c050601010a47822441cd208d10552841c41a520ecd072f810ac0bf60d6f021b810bc056200c10461808a4269a0271063d84edc06d610590ad982332018308d1052e81f04117e083b040c82d241e660a31071480304193d02b184698337c1cc900c18b538234414ba0a3108a982b8c119607c1045f820ec10320b49015882afc0b0a0ac709bd823342cea038901b38565401820dca8158c2a94223205aa8141c1f040f7e0819095c8406c184216a7041d822fc1416107f0afe8232c041a08c900a9805bc02ea027f016682974169208cf0b52823340ad208d101418230c14620c9f024780abc11a6066d0656835040b120b2909ef80ac42b3607f68158c20ec117e0cb30467819b40c1608c30571823241196081903e080ac4118a0021012285a1410ed02b18272854f2050708cf0465808342bfa08bf041d808a419da134d0138823140d0a02590adf8234c0c160cad06a0852440b120b2880f1c20ec103207c1045f803241416169509828232c169203a100f1801a4041212e104644078e1076081903e0822fc01920a0b05a483a14118603a103df84ae420360c210b4a84c14119616a909ed857f4013e00a3005980264014a01e309f380f5425c203b104648054c1c120c390166809fc050608d1093c80404119e0ff30a708234c119a02af81ad82cd2050707c103df820642572101b061085a9c11960dfb02b485a94119d01e3841d820640f8208bf00648282c16920e85046180e8414ba169509828232c2d5213db0afe8027c014600b300528041401fe070f04678224424f2145304688359402ca16a30af3809fc2c0a0f948064c5a54260a08cb0b5484f6c2bfa009f0051802cc0f8208bf041d820641692009b005284ae4203607bf04a284e0c0aba00c904638078c050602cd00ba819ac241a00ff007b82294075603d501d480abc118a049f02118146c2d3d02af8b4a857f4019208c700f180a0c059a066b007b82294075601010467827ec213216a9004f84c14119613db095c805d4241a03e301ee82a2c0346027f02ae802cc0f8208bf041d82064169216ad025080824093e08c90b358184c11a60b39050c81294032e11d5015880abc119a087705e484afa050701e300648231c2d2a1305046585aa427b615fd004f802cc0f8208bf041d82064169212b901c58231405060891033580e940c0202c701698483407ba03e30251803e415320fd906a681282094715fd046581f04117e083b040c82d24114a16ad06b08085c0941028381c58231403c600c9046381574103212b9080d81efc128a138304fd85a54260a08cb0b5484f6c2bfa00a3005981f04117e083b05a48026c014a00ff007b80404114a1099046780eac1ac203d5052480ea40a8203ef014185a1c1192166b06c58184c11a6043b059c82a54094a04a30523805ac0a1a052f055a82ab42d690283854584c14119608c50b5682294075608cf04fd84264103212b9080d81efc128a13830afe81f04117e083b05a485864050608c90b358362c0c26153303c18347a050708c5046580824029a04a10141858ec033a08c303c2813cc248905418452857f4260a08cb051f8293c1b160db3021f82324272e07810b4341286119e08cb040c81f04117e083b06df809c404d608d107c681a140bd212c481c5c078c019208c704fd857f42d2a00a303e0822fc1076081905a4802940a8202c7024f819ac01ee038b0452842640702051b01d58128416e9066b84fd85a54260a08cb004f802cc0f8208bf041d82064169200a50448849e411a2056903008233c16f6059b084c803e4174506018b4a85954020a128482b4c373c1199038b824f8078c13f6169509828232c2d5213db0afe8028c016607c1045f820ec10320b490052803fc01ee08a5084c80eac07aa0a4901f780e2c21f60e710250c128402cd049f80648231c13f6169509828232c2d5213db005981f04117e083b040c82d2400d20209054c8232411220fd9024f803dc149208a5084c855d4285a03ee82a0c15742d2a1305046585aa427b615fd004f8028c016607c1045f820ec10320b49005284ae4241a0423028d82d7c02ca08c9003482a642aea1696828dc0e04151600c9046381f04117e083b040c82d242d2a06eb0249813ac199603970452829ec14ee00fb007b8233c096f0f9b04484108e103212b9080d81efc128a1383009e8252c084608c280f1c0324118e055d040c84ae4203607bf04a284e0c13f6169509828232c2d5213db0afe8027c014600b303e0822fc10760b49004d802940a7e0541029e80eec0a6608cf046485954020208a5084c849e411a2035f0b368231403c60277013f8483402ce038100aa8332a03c70819095c8406c0f7e094509c18232c27b615fd046780d7c2cda08c504488296c0f8208bf041d82d241bf60dbf04618078c12960423018e805d402ce015500f78332c285a031b01c080fbc17d60be28211c48340723002d0b414078e103212b9080d81efc128a138300b285a8c2d3e017505468520c1292002c8064c20642572101b03df82514270616950982803241195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53f04638068c0166009f09b680eec20fe02cd00ba8078c11a2038900f382334055e08d305a483d74259e13bf01fc821dc0bce0b290a1085984224605bb05358597203cf15fd046581f04117e083b040c82d24257e059b056f819fc07e2087700f380abc2842147f04694079e11960f0d0aad823142a3e08c280f1c231c119e15fd046581f04117e) (ReplayFast.packedGroup 1 0x42382ca818c4275a10e881c5c5a54260a08cb0afe85aa427b600c10467814e4119200a302a481f040f7e0819095c8406c01920c2100528382404fe083b045f8282c14ba))))
def a1 : List (Nat × Nat) := [(96,0x6c030016e0a904c8124080039), (100,0x3001520990438124080039), (241,0x17008803801a80c806002e016e0a904c82180fa078034016009204402000c0040008), (243,0x2c014e07e83e41e20e0064030016e0b0054829013209102b81540920400100038010007), (317,0xb082b80fe03001780a804c00e), (321,0xb082b80fe06d01800bc04c00e), (343,0x16007001fc0e206102b8140092020), (344,0x5e01fc0f807003000f2074034015c0aa040), (452,0x880300120050020008001c008), (453,0x3a01800b705802a4132078024810007200e), (456,0xafc1100678334152091044021c0a00300100038018008), (529,0x10007e83e41d20e606c83501900c506102a414409e04902280f8049), (603,0x7c83541800bc0520264080034), (692,0x17007803000fa0680308140080030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x104b01d5835d407aa08c505248010424c20f2104688128e046214ba8250c232c27b608c102d181524297208d3054681f04117e083b040c82d2413f60a5d09f385a94259e12bf0463821dc26060229082e84f240c72063b04c98263c11a2068f092140ed6151a08c102a48168c114a07c1045f820ec10320b4905bd8518c076a1303024fc4f2411a1048f83fb8230c12b208cb00dc84f6c004e027704608168c0f8208bf041d82064169208910a31834a402de08d1046380ed4086f035705d04104607de0a8d0060823040a9205a30064822942d2a009f005181f04117e083b040c82d24260a00a50080804141122113d01da8108c28c503ef8060823040a9208c30064822940fee1695005181f04117e083b040c82d24014a08cd01f780404020a03110448840ec0efe113c81f7c2334018208c102a48168c118600c9045281fdc2d2a130504658028c014a03ef09ed840ec06b6036f06568234a07df07c1045f820ec10320b490060823040a92169509828232c0fee08c300dc8168c20c600c90452802cc07de0891007f82eb41f7503ef83e0822fc1076081905a480304118205490b4a84c14119607f70461806e40b461063046680324114a009f005180294227a00630386859dc207608d10390844ea019307f70060823042d2a130504658027c014600b3004c81f04117e083b040c82d24014a00fb007c803dc119e089102d18152414b600c90a0383834223603d306968071c119208c7082583a7425060a1d05bd83bdc097e167f04618324c1ef900c984608233c0a9207f7046584f6c019208c3074a806e4058e03b50468817ac1f4e112b046980eee2c4608cc81dac232c27b607f7046183a54058e01b9052d823040a9205a303e0822fc1076081905a4808c413e20f6d02b484afc02ae0a0b07338400403c70a4d090180fba02af08c1050f8515c097d00c9852d823040a9205a303fb81f04117e083b040c82d242572101b03df83bdc2c660e9b04628412c035a0de9074e8287c058e00cb05bd85a4a0183169509828232c013e00a3005980264014a0819095c8406c0f7e07c1045f820ec2bfa16a909ed8032414160c210060803ec01f200f705ad8233c03c60891069480e7c11a2015703fb805bc118e020d083f80e2c1e6614f3096585a8c20ae0361046282a340b3611af043b40e2e25fe07f680b7c1fdc11220d29046880e7c14ba07c1045f820ec10320b4907428514c11860d650b3b4055e1076081903e0822fc141608910467834a411a2039f052e81efc2572101b061084c14119613db0afe82d24151603dd0515857d41a46016f0742814fc27ce05f3090f83e6c118603d5053e829ac046209f1086c85004262201570166809fc031a05690a0c84afc0b360dc705ab82b3c21da08d30a738079e297608c480abc1434117e083b070483da402d60d1904a68053c02ae0ab1055782ab4118a05310ad28183c15820e3708ab816fc1e3a0877006180b2c0ad1016f841d820640f8208bf0505857d414560a8b04688233c14ba07bf095c8406c184215fd09828232c169208c70106808ac0a4e0f3302d1858642d6205490375812c4095608c3037e80e5c262206d506eb8079c02de014f046280e1c21da0acf09a1818ec0f1e078b0a244079e118607c103df820642572101b06108232c04fe018d061c836fc173a014f03c481e142c5100c1841d820640f8208bf00648282c14ba07bf095c8406c1842169509828232c2d5213db0afe8028c01660b490052822940182136d01dd80ed403c6010104488079c07ba03e30515857d41a4604b500b280b3404fe01a302088231c0716148f0211c34a411a10411846581f04117e083b040c82d240845038b825a820640f8208910452839a4148e0a8b0465822fc118e054d0a478234426460aa50766810ac0bf610e905718454c1c52038b0208821dc238e1395032a8132c06d60437066281352086f04e5027b823141e7208cc8208c2294257208bf041d84b3c07e2117d06ec8351428be08cd02088234c19be14730217c54441189038b840c81f041c520ae3052380e4c071e06ef08b581354118a06ed02658053c0032019d00cd84dec049606f103718565411a501e78b4a8078c020216a9006080eec260a08cb09b681f040f7e0819095c8406c01920c21041d822fc141613db0afe8027c014600b3005281fdc03ce038b0799814f40a6e08c304638232402760e4700a9841f2071707f703e081efc103212b9080d83084107608bf0505857f411960b49092980e2c08470e85093c8230c1bf608d081c5c1f040f7e0819095c8406c184215fd03fb8494c1122083b045f8282c14ba08cb05a48231c20fe148f05b18415c11a208c3043b84c8c154a0a31054184b3c22fa0c9f06ec859d203cf07f70b4a8078c0202089109828232c0182136d03e081efc103212b9080d803241842083b045f8282c2d5213db0afe802940622078d029f834a4236e08c701158234203c716a9006080eec2d2a1305046584db40f8207bf040c84ae4203600c90610820ec117e0a0b09ed857f4014600b305a480294119e0549029c814fc119208c70704841fc04fe01e70b5385a94119a02af04698078c0fee11c3000b8231410ee03f107394078e119e1695005284c14016600a3004f8232c2d5213db00648030426da0549029f820ec103207c1045f8282c077608c7083f81efc2572101b0610857f40a7208c9070480b3402ea01e30468809fc169201e70b5385a94119a02af0469819b414ba03dd05158327c08460f5d096784efc07f2087702f380084002e166107ea8231203cf1695005180304119e054909828232c0f8207bf040c84ae4203600c90610802942bfa053904648382402ea16a909ed80e241516083b040c81f04117e00c9050582974169216a9006080eec2d2a00a30afe84c14119613db0467815240f7e12b9080d83084014a053904648382402ea038905158327c07ba00b3004f84db40a7e08c7083f80b3403c608d100d1809fc03ce08cd01578234c0cda038b0211c16240845) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb3004c81f04117e083b040c82d242572101b03df803fc2d3a0bad0a0380f4c11920c210b52813a407621301001440ed6018208c102d18152407de00c9045281044297208d3054685a54260a08cb03fb8230c03720959004f8028c0166009903e0822fc1076081905a4802942572101b03df84f6c004e0277006580cd4091e00ff01da812841846) (ReplayFast.packedGroup 0 0x48f8546803041182054902d185a54260a08cb03fb806e412b200c904528027c0146))))
def a2 : List (Nat × Nat) := [(96,0x1800a904c8124080039), (100,0x3001520990480100072037), (171,0xe806c030014e088043812008a040), (183,0x3e41aa0c005c02a413209004281840a004001a00c0040008), (241,0x3801880c00520284132097048022010a020), (243,0x5801c00ce06001fc0fa06102e0140080020), (453,0x1980c004801f40aa04902000c0040008), (474,0xf906603001520a104c8240080039), (477,0x17007803000fe0680280134080011), (503,0xf907803301800a904c8240080039), (520,0xf9066030015209904801e4080039), (529,0x7c830016a09904281f0080034), (535,0xf0067032018008003f81c40d00550248100010007), (539,0x16007001fc0fa06102a8140040019), (583,0x3e41e20c005482801320900268100072035), (591,0xf907b03a01b00c005c01f00f0040), (593,0x16007001fc0fa061028013c09a020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c90101813ac1516009f00598026c014a0839045e82974259e087700f883304265213db01ee80c84020201050a49836b4073e0d49069180d9c1cd208c3024581224148e02290b39827b429420f7f04b880b4c0502032303cc80b14173a15fb014f80a840f220309017b84ccc18920c4c8190c5a54260a08cb041d80304118208bf006481f041516081905a4807c4198213db027584ca40f7e12b9080d8250c2706016f005982974259e08770aea827ec1b2208c709f182324040600a3004c8233c0a920bcd0918812f411860a0d024a808a400b20c370190806dc2ce608cd0b038507411a60721068440c86119e08cb0138809a4048e08d3033d832b200b3005901d880f5203e316950059820ec0f82016f040c822fc01920a8b052e836ec260a08cb05a48030411820d91046384f8c11920203027581b6403e208cf02a482f342606123107168230c27920639037484f6c037208d1037b8496a03e307c103df820642572101b0064822fc10760b4905458250c270600c10460813ac02de1695005982974259e08770aea827ec260a08cb06c88231c27c608c901018028c013200a5008081bd411220d4906918230c0dd214170244806e40452038903798599c073602810190809cc2bf601f100f7830f2073708c30448822fc107601810b28827c40bb608d1099183c72071302290466807f40649016f8064803041182169509828232c013e00a30059802640f8208bf041d82064169200a502018168c0b3e08cf0466859540202010504528224402de08c50b388282c073e0d490a238571c0712039a80b7c4c14119605a304678167c119a0367020282a2c0f8208bf041d82064169212b9080d81efc0356016f01cd8308c20960f3d0463851942c020f4d0517813cc228613db07ab845dc230e0877046880aa422a60dcb0203c262c2755039b89828232c0b4608cf02cf8233406ce0a8b03e0822fc1076081905a483524288e119b04618231c27b6146507bf405be0b3e08cd02d18233c260a08cb03e0822fc1076081905a484ae4203607bf00b78308c073e0d490a238571c071308c3046380c94045201fd8167841ba02df130504658167c119a01ab02d18233c06ce07c1045f820ec10320b49095c8406c0f7e093f04aa8308407560f3d0463851942c020a2f027981bbc02de01fd066583334071e08770645844f41e7608c9025980b4c055b0dd505a08508c11a101fd84658167c119a01ab02d18233c06ce07c1045f820ec10320b4902578125c227a08c909ed854aa02df04f305178232c0b3e08cd00d58168c119e0367054581f04117e083b040c82d242572101b03df8570c003e0025066580e6c10ee117508c3812a407ba11e1046840326018208c10b4a84c141196009f0051802640f8208bf041d82064169200a5095c8406c0f7e07f700648229402de01fd02018168c0b3e08cf046680404020a01c301b3822441d360c2308258255407560f3d046385194055a15c308438332c1aba08c5025782324227a024509ed84632055b089102d18233c0b3e08cd01b381fdc0386058b02cb8100c080e081903e0822fc1076002901638032c064a056907b782344135a0993099184084055a08c50a3a8124c285a0877082e8234c20da0cb3073540ab60fee08cd00e18372c20f6150d0155821dc252208d280fec05bc019207f70060823042d2a130504658027c014600b303e0822fc1076081905a48026c2572101b03df807f4119e054905e683bdc118a01ad015682244082203890a4f82e4c184608c704aa85834005104118b4a80294013200b300518027c260a08cb00648229403fa00c104608233c0a92081900b7820ec117e07c105e681efc2572101b046282d241dee1529020880ab4112200ff03fb8570c0032001f0610821dc075603f70b2b8381c1d3a03d50534829242d5d0389846685a54016600c104608032402de0819041d822fc0f8201fd046782f3416920549077b80ab4112200ff03fb84c14119608c500d681efc2572101b0a9482294013e00a30052855c411a6060b09e4823442cd20569046380b1c2d3613db01c4410460fee08c500d68233c151a0a830466821dc003e157104698182c195a13c9033d8234413d6141e8156c1fdc260a08cb0462806b40f7e07c1040c84ae4203615290452822fc10760b49052d83a6c259e0c2308258518c10ee1639024b82a34003e01a1046484f1c119901fd80b780324114a07f70060823042d2a130504658027c014600b303e0822fc1076081905a48026c014a12b9080d81efc0202010504488296c1d3612cf06118412c28c61099043b825541e7a0a6705468231c119a01c301b3841ec118a0bcd02708421c092604c100148120c058e0c3302b48526c1b96004304688234c055a0edd08908187c2b2d016f806481fdc018208c10b4a84c141196009f0051802cc0f8208bf041d82064169200a50461825640372016f046780404020a089100fe84f6c004e02c7013b80c94151a059f0a3180ed4118e14650662837f419be13b701b582344154a0adf08d682cea076b053d09f340c961ec608cc80fec224414b608cf09828232c0fee08c300dc82564114a07c1045f820ec10320b49095c8406c0f7e0d71089e8446c1192136d0463808a4076a040702018167c096608cd09db83d8c2c0202c7016980c9427060c230014809cc2bf6039f0ae18005c03fa0c9f043b8344411a503b5846184c14119607c1045f820ec10320b4904488446c118e0229052d8233c0fee01b904ac822942572101b03df84b3c10ee03b5054682334276e0f630b0080b1c07df0e1509c140ed611220a5b045281f04117e083b040c82d24259e0877088d8231c0fee0959095c8406c0f7e146306b78250c073e138301eb8005c0866002902158061414f60aa5064f8234413e20b2c80b7c5a54260a08cb03fb8230c037200c90452803041182009f0051802cc0f8208bf041d82064169205a302a480fbc151a04110a5c8234c076a048f0448844f428c600630a33834a402de02770468810dc118d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc90060823042d2a00b303e0822fc1076081905a484ae4203607bf0462813ac27c608c9004d8229401f600f9007b8233c1122054906648501c14160c2101ee8399c009f004f09884026e118a00c9006082304103207c1045f820ec0136104b01fb859c20137169509828232c1076016f03e0822fc10320b49006480304118208c506c88231c27c6) (ReplayFast.packedGroup 0 0x7c61b0a024b0a5d818ec1ad2033706d54026e02de))))
def a3 : List (Nat × Nat) := [(39,0x6b02d813c097043015c06e007), (44,0x6c02e016e09904a0220072017), (77,0x1800a904c8138080039), (100,0x1800a904c8240080039), (183,0x1d20c00548264080039), (248,0xf907403801b00ce066031c1800b805a825c10a08003f81f40f006c03081700a004f0268110080020), (254,0x171064831410a07102e015409a011), (342,0x16007003401880c004602000c205702a814009e040), (400,0xcf06002dc15209904281e0080039), (402,0xb803c01800790308134080029), (474,0x3801aa0c906002e01520a104c8214040018), (503,0x155022009002800c005e0110060028010004), (515,0xb882b815606e01800bc04c00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb84618232c045208c9012280694119e020703e081efc103212b9080d8308c028a0a9304ad826142c2a03e30a1c833b41b5e0cf3013b80a04050a032306ef826d411a602b1001682e74185602f900e98064403f502a183e081efc103212b9080d8308c028a104b045f820ec161a0d3b04648256c130a1407073c80fac2c2a03e30465833b41b5e0ddf0615407c609fe0a93040c822fc0f82083b05868230c12b60099006081524293a0d050a038052c11a203eb0b0a8232c048a0d69018880d94283900c9882582064117e07c1041d82c34013e04ff069d823240f7e12b9080d8308c1186095b004c803042d2a017b02a485274097a140700a58287407d61615046580324048a0d0d0448803dc020208a50a5c83c8411a2128906b4405ee118601a704f682064117e07c1041d82c34209607bf095c8406c184600990b4a8233c1b3a010101d5822441e7a08c700508081c16fe0543046580d9c045202450139805be050211ec8060c114c1b35009f846182334034e00b304678114c013d00b38b4a82334136e0819045f81f0410760b0d082581efc2572101b0611859540162010104528224407560f3d04638028416fe0543046580d9c2c0100a18461827b407d61615046580d9c22d1009f84618233413da169504db82064117e07c1041d82c340f7e12b9080d8308c12b6104b046781524013e00b3046580304075a03ab050e82324114a04bf05ad8028407a216150064817cc1f2a063b07be80dbc06020e35046940326119608c300d3827b4118e10f10114833b405020b1e8050c5a54074a00a08060c233c2d2a03d5068680286074e00a10463402ce103208bf03e0820ec161a15e501f580296143a0b7e8050c1f040f7e0819095c8406c184608c300a28233c119a01a704f6826dc12b609850114847b4059e117f07a58028411a6156f058883df2013f104b040c822fc0f82083b05868233c0a920cc9046182334034e09ed0b4a826dc0d3e07bf095c8406c1846095b03548224401ee08a501d58381c07aa03eb0b0a80f7407c608cb091d8027c029605170288812140a3a154f0773818ec1efa036f0349818140c2208d30637815bc1ad20c83074083d2c0ca602cf054f8060c148e017b06cf4027e1f5207c103df820642572101b0611801040d361615035080fac119606c501f180f7420961695007b82294075608bf041d82c34119e0549066481adc118608cd00d381ae413da09b705ee81acc0d2a06b5004c81a941b62083905e9812ec097e0f37035f8232407261529024d8287c0d2e0245034c81ac4014a0f4b09ac80d6c054600a3016880d4c04620233011a80284032e08d1090d8027c0bd213c903028185c1d020e3501a6825ec16a609bf06138194c17fa0a9f060e83002014b06a3034e822940d5606c1046781b340d5a06c9036381abc11a6060b065683df41fe60439033d814840bea0519028981b3c08be0659032e8196c0da206bd036581b0c0d7606a7065a857da014701a704f68256c1e961359015180c22013f08cb04678233411860cad07f9819ec11a21199004dc0b4c269100998b4a820642572101b03df81f04117e083b005284c14169200b300518027c119600c10460803241516016f004d807c4013208c7029e8511c1b260d9106118412c118603ab01fb806941ade040d0448829a414be00ff007b80404267e03d5046784f6c07ba03e30b5680a84119a02a9025f83cdc2a52049b01908234c195a0f7d0b2c83fcc0cf602e904e5848a2064309ed04ad806942a1a1359094380c2605a20f010aec40aa6119a08cf04618256c0296051d0aec855bc1dce0f55034282342054308cf04608364c1186095b029e83c84293a08d100a5805661c2e0d5e804cc07c40136016f006482a2c018208c10b4a802cc0f8208bf041d82064169212b9080d81efc0542094304fd82974145613830967821dc004202a9046180564013206d90388850dc09fe02f78a3e80e5a055301f10b4a802cc107607c100b782064117e00c90545829741b7603f900608230416920e9b0a3d84f941122054900808233a02b301f10b4a802cc107607c100b782064117e00c9054580a8414ba0dbb01fc827ec013600c1046082d242572101b03df8230c013204ff00ac81524293a04bd0506854a41de2131703ca80c8202b308c3004c85a54260a08cb01148026c034a00c10460803240f8208bf041d82064169202a10a23807c402de009f005980294119e01010a32822441a4601470244857e402b208d1082d80d7c13e209ab0a2480cbc27b6033706b882d0411910159844882974073e0e69027f84c14119601a5040c84ae4203607bf04a184e0c0f8208bf041d82d24259e0877001082a2c1b760aa5056f8397c1a0605370ae8823240bbe0bb100ac80dac0cde09ed03c984f0411a500998b4a84c1411960229004d80694103212b9080d81efc0542094309c1805bc03e207c1045f820ec169200b3052e84b3c10ee00210064828ac13f600c104608027c013200a504668597c13da02a9016580b3c018a099105968348c193e089101d18040427d208ce8150c07c40136016f006482a2c018208c10b4a84c141196009f005981f04117e083b040c82d24014a12b9080d81efc1846104b01d580fdc1ade0891007f80404119e0549070380f5407ba03e3091d859bc0a3e052106c9852741dce166903428580203e3009b00b780324151600c1046085a54260a08cb004f8028c016607c1045f820ec10320b49005284ae4203607bf0452803ec01f200f70467822440a920a5b06b7807c41846104b050f82e8c1d3a0a1b077b812f4118e0877073c8230c035e04ff0b2f80a7e12b612e480f8c2304119e0549044882294151608cb03e0822fc1076081905a4827ec288e0d2906968348c1cce048b06a48231c11a213db01ee84364262213e300f880d5c279608d309b58233203e308cb04618069411a209f101158233c03e208cd0ab784664218a09a3019c8434c11a501f184658230c034a09f104678230409fe0dc7025e807c411a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4eb0466832bc1526166706798234c261a024705528109c073a167306d7809cc04f21338804fc2064117e07c1041d82c340f7e12b9080d8308c1186095b0b4a826142096009900608027c09fe0d3b04648032403e208cf06ce802c4020203ab044883cf4118e0145010380a840a8608cb00d2808a403f610ad0826836bc1bbe0c2b059280c2c1681) (ReplayFast.packedGroup 1 0x1f188f6802cc01420187099c8459a01930891041d82064117e07c1058683644118e08cb011484f8c1192))))
def a4 : List (Nat × Nat) := [(76,0xc00548264080039), (77,0xb883800fa071030817809a020), (79,0x7403301920c004c824410804f0240100072018), (80,0x3301800a104c82440f207102a8140080005), (81,0x78038019c09503f81c40c205e027813408c0350180080010005), (82,0x6c031c16a0a004c822010e018), (89,0x7803301920c004c82441080790280100072018), (96,0xc005c82a0132039), (100,0x7c03d01d80e8070033c1920c005c02a014809904881c00d005802681200800340148098030005), (172,0x33012a07d030813c09a04401a8030010005), (183,0xb083300d805c02a814009a005), (189,0xf8066032418009904882100e20570278100072018), (248,0x33c1980c906103001500a204c824812208a04402100f207103601a00b805502801340800390148098030005), (335,0xb882100aa04d0148050010005), (379,0x6803381600ae050826412208c044021802000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c30b4a8027c27d609b700648232c036e0819045f81f0410760b0d082581efc2572101b061180264018201f101d580f4c012a08cf00808524c01420f3d046340256103208bf03e0820ec161a009f046185a5427d609b700648232c03e20301004c80304209603ab01e980f8c07ba161501ea806dc0b26059902c3802cc05520891096e802541b9e0f55046880d6c01470ff30469402560b0e059902c98230c119601b704f685a54136e13eb040c822fc0f82083b05868412c0f7e12b9080d8308c013200c1041c80b2c059e11ef0169808cc0462023501118486c11a20c8302f483fcc1c7e08d3005180254000a017f01fe8285c10ee0e27006180a9418020bfd06138008c118a04eb01cb8048e14fe0ce48061c22fc1b6208bd060c832c41839002380118048c0185017f8468817a40f82081902c98161c117e083b064182e0c0c5608d301d582c340872043b054a8291c02fe037f050c8584c10ed017f82f4838fc0b0e0b8b0254812b42aae0397074083392014702d1016481f040f7e0819095c8406c184600410465806dc136e08bf041d82c3412b609850825830a403f6151500bf82314049602a3005180664093a117705c540b4e067202d3016780b24209603ab04618232c036e09ed04db81f040f7e0819095c8406c1846095b04c2820ec0302094700fd85454118a1359046983fcc0c1608d10b47810e42692065d0122850ea055308c300db827b4209607c103df820642572101b01548308a060308c300db827b42d2a09b709f58412c0f8207bf040c84ae420360c23004c8030401f600f70467822440b26059902c380aa61e7a0187046380a86059e11ee80f8c230c2d2a009f09f5826dc019208cb00db827b40f8207bf040c84ae420360c2304ad82614209600990060822fc107608a506ce803ec01ee008b02c9816640b0e089100c380b24059e00a904a3855bc030208d10114808d4154a05eb0463838ac074a0f9901ee80f8c2325018780db8373c1eaa08d101ad80dbc0bd61171046940326103208bf03e0820ec161a07bf095c8406c1846095b0b4a826142096009900608150c07d604fb0a5480f4c07560a15045282c54011616a106ef802a427e208c6804fc2064117e07c1041d82c341186169503df84ae420360c2304c28412c013200c1004f8380403e2029104db803240a8603eb0a5480f4c1e4a03ab0b16403262d2a01f104db8027c052200c9046181f040f7e0819095c8406c1846013d0700850fc117e083b05868256c130a104b004c80304119602a102a48061c0166156f046884f24055208a507038184c0c16161504648234c041216628154c5a54136e00990060803dc1d7e08910164817ac2a1a10fe80c3c0a840a9208cb0b4a807c4136e009f0148803240f820819095c8406c0f7e0e010a1f822fc10760b0d04618308c130a104b004c80304152604ff037c81e7c1b06161501548229401ee152d075f82a6404f201870b0283c0c162502a983cf8152413da143f082581f040f7e0819095c8406c184603ab0a5c80f5411a606fb01ad80a8c24e602c48150c07c40192009f0a1f82064117e07c1041d82c341186104b004c85a54119e0d9d00bd80404075608c90448814dc1e7a01da80f8c0324118607c103df820642572101b06118027c027a16950700850fc117e083b05868256c130a104b004c80304119a01f101428232c054208cf06ce8040407560891079e8231c03b60537046484b4404fe0c31067684f6c209901db84658231c0452021503e081efc103212b9080d8308c027a16950700822fc10760b0d04ad82614013200c101e9839e42c2a163b06178076c06160cc48150c232c119a04ff0549850fc103208bf03e0820ec161a08c302a48341411a2023106af80a042c0614a90b0a852542976141d033a8234a050b00c102a180fac07a603ab050a843341b3901f18466813fc152608bf041d85144052a0543046781a2c283900c983e0820642572101b03df85a54013e0e01045f820ec161a08c3082580264118a038100648233403e2028500fd85144052a10cd046740a16119a09af04da8510410ed01f1846681f04103212b9080d81efc2d2a0e0106118261420960099045f820ec04f20f25014280fac2c2a01f1046540a16161a00c10a548459c0a9206d707eb8367203e308cd0a1f807c40a92053d04678599c211101f1846682a4c09d600990060822fc107601f10b3381a3c0622141c80f8c2334287e0819045f81f0410760b0d004c80304269a08c701d4833f407aa08c901d582cd41b3a01718b038234a019308c503e0820642572101b03df85a54013e0e01045f820ec161a08c306118261420960099006080a44136e00c900fd83c94295203eb0465820ec013200c1004f823140192104b040c822fc0f820b0d046184ae4203607bf0b4a83804184609850148826dc03f60f250a5480b24092604eb0263804f4287e095b00f8802cc2ade08cf046883d5406de0ee500b8407ee0f8207bf040c84ae420360c2304c28412c117e083b0a8a83afc2ce208a480f8c2064117e07c1041d82c34209608c50249813ac098e08c304f6826dc0522038103df84ae420360c23009e850fc12b60a93037c83304072e161501ee80f8c14fe0a7b00b88121403f608d1062e8234c06b601f103ce80a140306079b026e817342161028581ad826dc052207c1040c84ae4203607bf07008308c130a104b041d80a04030e0b350a8a8081e222a08c880f8c27b403e101fb84f680d84046201f180c080b3c050214b50136405c62c2a08c304f681f040f7e0819095c8406c184608bf04638324c22e600a1077d84eda019308c303e081efc103212b9080d8308c027a143f045f820ec161a169502a1805c40a92053d04658233c118e022900598028426b61166804fc2064117e07c1041d82c341186104b03df84ae420360c23004c803042d2a009f04628364409d60cc901c08124c118e054302a581524098208cb04678367421e20c930114802c402020e71056182b141f2600c904f6806dc03e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101044881efc2572101b061182614018211cf0856836bc1bbe0c2b0592830b4061601fb004ac2d04118900058b4a8027c27d60819045f81f0410760b0d03df84ae420360c2304618256c130a104b004c80304136e09ed00648232c036e009502a4814f40a6e08cf06ce8231c119200b301d580514014211ef00bd8473c186a08c500028459a012b) (ReplayFast.packedGroup 1 0xa184648333410ee09af00508585407c60daf06ef80e3c17161515013c8331419da16670462402860132104b040c822fc0f82083b058682334050a08cb04638083c2d2a))))
def a5 : List (Nat × Nat) := [(2,0x1980c906002641220840388100072018), (17,0x12e05701fc0dc04f01800bc04c01f), (74,0x5801c00ce06002000c205c02b81540a0040), (79,0x1d00cc06483001320910420100072018), (80,0x2aa03e01e20e006b03501920c606002dc1500a204c825812208a044021c10807903801a00c205c02a814009a0480220100072029012006001800a), (81,0x1fa0f906a83001700b704c81f80f0040), (97,0x637060016808003a), (145,0x1fa0fa07a037011a07c), (184,0xf907883a019e0c004881f80e0040), (195,0x17007c83c01cc0e406c03001700b504381e00e20680308134080030), (237,0x3801b00d4060026412c09104201e40a004d0248100072018), (259,0xcf060029813208e044021c0ac040), (322,0x7883841920c0054026412208804381c0072018), (336,0xb883300d806102a814009a005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c706dc82c2c0a920f8302f9815dc046a02690138857ac04b200a28002c1f040f7e0819095c8406c184608c304ad85a54130a104b0002823041c02013d0032802841196002500348041401f200ff00318017c02fe08cf0452822442c76160306188492c119a16050a6682a4c2a6a0f9504648231c05a609ad08f7400961186000500508232c1182006503e081efc103212b9080d8308c027a169507008256c130a00990060807c4119a0a9301428233c059208c9010480b3c11a20adf033f80b4c186200250114808d4118e03a9029f817a41e4213470291400960f8207bf040c84ae420360c2304618256c000a08c1009e85a541c0209850032807c4119a0a9301428233c059208c900508232c041202cf046882b7c0cfe02d306188068c031a017900bb809fc117e083b0586824fc2096009900c0833d4132609e904f7800941d7e08a501d5801e42c2a0269013880964048a030184698349c11890079804c803042d3611cf04634009611860065067a82334119e08d1033f82b7c11960209054982064117e07c1041d82c342d2a12b9080d820e40f7e08bd0a6680a24012e05dd078684dc4118a11510a258091422ee144d04bb809cc27b609730012801e42d36039908f4801ec06ea101705a8829ec22aa133501b98048413ae05e7058e8031a05a708cd046082d7c02da14cd00a680b461e1a08c48167c23041196020904668230c13e2023100c080a04031a0b5f00b685334029a08c50b038234c06ae0bd68164c0a14119e01f104668230c000a00a104658230400ca07c103df820642572101b0611804f42d2a0e01045f820ec161a095b0825802640182053905848069c07ba03e30b0180b2405971133046840b26209603ad0467814e40f820819095c8406c0f7e169504608380418460985004c803040cfe02c9044884b7401ee05e90a8382292059303ad0467814e407aa08c1040c84ae4203607bf03e082a64219605eb0154c53340c6d028580f8823341186000500508232c1182006503e081efc103212b9080d8308c027a16950700822fc10760b0d04ad8261420960099006085954052a0101010a822941122016501d58432c04fe03d501eb8585407ba03e308b282344154a0285046483474118e022909a6809c406b2036b0151814e419bd02a38552815b418b60b010310833ec0cd10285846882334119608c1040c81f0404c60d27062e823142a3e08c68131c232c11a60c7d0683407c61186000500508232c1182006503e081efc103212b9080d8308c027a16950700822fc10760b0d04ad82614209600990060827b4052201f1046783674276e0101010a80eac11221643086580b3404fe018d01ea80f5c064a11ef00c085854118e0231011a814cc11a208c9056f82a940bfa0d0700fdc323411a501f180c382304052208c304f6826dc0f8207bf040c84ae420360c23009e83804130a104b00d38232416be017700c683afc23de08a5046380eac03b703a900d9c14fc07a901a7882581f040f7e0819095c8406c1846053901d6806661cf203d501d48231a030f08c101488230c13da09b703e081efc103212b9080d8308c027a0e0104ad826142096124b093983c942c061223010a808341d7e018104648233c118e08a501188098c0c2608d107aa819fc1d3100a18460801940f8207bf040c84ae420360c23009e85a541c0208bf041d82c3412b60985082580264018203eb005080a4402fe017b04678151429520b0909118232202ff0069002f850ba014308c1003281f040f7e0819095c8406c1846013d0b4a8380412b60985004c80304117e083b046682a4c0a0a00a100bf801a4020a005f046783d240a8a068b0ad4405fe119a0505054980fac0f820819095c8406c0f7e1695046083804117e083b05868308c130a104b004c8030402f608cf02a281a2c07a614a90ad4828541436161680bdc1f04103212b9080d81efc2d2a08c107008308c130a104b004c80304117e083b0b2a80a54020208a5044880eac21ce10f28050c23340a0a03eb0460801940f820819095c8406c0f7e16950700822fc10760b0d06118261420960099006082dc4162a0a2d050a80df4014203d301eb83a840a8e0545091d80e9c285612168050c23340f820819095c8406c0f7e1695046083804130a006900828017c242e08cf0a66852b200cb0819045f81f0410760b0d00d8806cc036a08cb046680fac28790005840c822fc0f82083b05868230c20960099006085a54000a00690082803e401fe006500318017c114a00a100bd806dc034e01bb04658231407d6038108d2405ee118600a104f68412c075608cf02a482244103208bf03e0820ec161a07bf095c8406c1846098500bd8232c07d604fb07c18231c2aee16110b32405ee014209b7082580eac119e0549044882064117e07c1041d82c340f7e12b9080d8308c1186095b04c2857b4118e0f8301d283e640be603dd01f18106c148e017b09f58164c0b32058700c384b340296118080bdc2064117e07c1041d82c34209603ab07c180fac119e05f304f6815240f7e12b9080d8308c12b610bb07ca83df42a9e043501b78234c1192167101238231404d613670b1d830ac09fe009e8050c233c0a9207c103df820642572101b06118230c12b6104b045f820ec119a0a9302cc813fc1a0a141d046881a3c0d1609f10465857a4046213fd088f8027e02960bca8002c2064117e07c1041d82c341186104b004c803042d2a009f0002823340b3202850467836741196010101d582244014216730064c0f8c215900a183e081efc103212b9080d8308c1186104b004c8027c000a08cd02cc83674117e083b058685a54119e0101044883cf4118e014502c7843c4075602850465813fc12b6098500608028407aa03d300ed839e4073a161506738130c1b5e08c902498377c118a00b38615833b201430099082582064117e07c1041d82c34119a02850465816641b3a169504678040411220f3d0463808a40f7e12b9080d8308c028a03ab09f58256c130a04b9029b812bc0141) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xddf06118261420960099007b83afc112205a507854019611820549040c81f04107608bf058581fdc118605e907f9844ac11a608cd083184fac2c450025800281fdc118601b903df85a54103212b9080d81f041bbe0c2304ad82614209600990060822fc107600690082803e401fe0063002f8593c114a0891013b830cc0756013d00a28052c1182) (ReplayFast.packedGroup 1 0x17980a581fdc03721431083182314297200a38a5d8234a014308c102a4820640f82083b045f82c2c2d2a09b503df84ae42036))))
def a6 : List (Nat × Nat) := [(2,0x3301800990488210080039), (18,0xf906603001320840308100072019), (50,0x17007e83e41c00d506603101800b805b82641200780280120080029), (60,0x3e41800a004c825811004001c806002a005), (79,0xe806c0340192087026812008a005), (80,0x12807c83541880c004c821009004001c80dc030011), (81,0x5801fc0e006001f40c205c028013c080020), (89,0x1c0084030815c0aa04f026811004802000a0030010005), (100,0x5c02d413a09904b0244110018), (188,0x2c00f907403801b00cc064830016e09904802200fa078030817009a0480228100040005), (189,0x1c20c8060028013208804201e40a004402000e403000c), (195,0xcc06403001700a804c82100e20610280100052014), (204,0x1b00c005c026412c088020006002a005), (211,0x1f20d706002e01320880420100030015), (217,0x7c835417009904b0250110018), (237,0x7c835417009904b0220030015), (253,0xfd07a03b01b80c005e01f80f8040), (305,0x16007f038018007902b8134080020), (337,0x8003fc1fa0f106b830816e0b5051027813809204501f80f805f), (340,0x8003e41e80d805c01e00d2049), (357,0x2980fc06603000c2050026811008000c), (360,0x10007883b01d00c005801c009c040), (361,0x29010007c83b01900c005801c00b00570280110080008), (384,0x7e83c418009103f01c009c040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f70461806e4136a07bf040c84ae4203607c106ef8308c12b60985082580264018208c700a2808a4164a1601005080e9c118211a7076e80a1427b60f2d02a2818d40315006583df85a54103212b9080d81f04000a07f706ef8308c1186095b04c2824fc00ca017f04608034c00f208d102f5817a40bda08910463858f4007e1652803cc034c209600f101d5805fc118200650012800140fee08c300dc85a54136a07bf040c84ae4203607c106ef8308c12b60985004c80304107208bd045f820ec2cee09f1011884de427b600710037806040502018900f2806342c06007900c38284c142208c7010680a14212a11ff0021805b403be08cd0a6680a24051a0097044883cb40be205e502a2814e40c5208c900f484414039601c905a68231406ae0f1f065282c8c03d609d505448312c18a21013043b8041c056a111c8069c03c402fe08c1003280094000a07f70461806e42d2a09b503df820642572101b03e08377c1846095b082580264018200d30b3b827c4046213db00c080a042c060187046380a14024208cc80c3c14fc2569012184608230c209607c103df820642572101b061180834212a00430a6683cb416d20545029c8234c11920357012384d2a01a700f100bf8230400ca0025000281fdc118601b90b4a826d40f7e0819095c8406c0f820ddf06118256c130a104b004c8030411a200d304f68061c050a08c7029f83fcc075208d3079680d6c27b61357033f8048201a708d10078805fc118200650012800140fee08c300dc85a54136a07bf040c84ae4203607c106ef8308c12b60985082580264018208cd033f80484118e00d302a2818dc1d82059d04648488c220600db802183cb201a7017f0460802640182169503e081efc103212b9080d8308c130a08c3000281fdc1bbe09b50032803c4119a08d1033f80484118e020d00dc8036c112200d308fb829bc299a018a8090c23040fee01b903e081efc103212b9080d8308c12b6104b029f8541c0c6e08c902ce808242056122309ed84ad201a708d1056f819fc0cae08c308bc803c402fe08c10032800140fee01b90b4a826d40f7e0819095c8406c0f820ddf06118256c130a093f004c80304107208bd046383184007e11ff08ed8083423ee163d051d825ac24f60c31088580604173a006f087a8077402da14cd014480a342b86099304f48034c05b209d100c884efc169e101309968234c0242032706234036e11a208cd033f82b7c01e2017f046080194004a1695000281fdc136a07bf040c84ae4203607c106ef8308c1186095b04c28412c013200c10552845e403e201a7006d8036418660e4709ed83cb40432053f0b3e407c6154a03a505984069e11a208cd056f819fc154a065106e28230c22f20f07082580eac118207f700dc826d40f7e0819095c8406c0f820ddf061182614117e083b076e82c3c084e041d05348298c0316059d02c1834941d760ad1056b8234c2a2e050b00d38545404060f2d01eb807c404320a0f0a388007c19c50203846882b7c0cfe0aa503288230c22f208c103fb84f6c1496102b0630808242ba608c880f8c3cb407ae0539029f82d94298201ed8129815c2034f08c103fb8230c1fa6164a80c5c19fc15be0f188078c05fc118200650012800140fee08c300dc85a54136a07bf040c84ae4203607c106ef8308c12b60985049f80264018208a5007b82d6c0116089100788009c2cee14fb061982344299a029101d382a940bd6141104668109c15be067f0536805561e2e05d68078c2244114a08c103fb8230c037209b503df820642572101b03e08377c1846095b04c28412c107208bd09ed801c400de01a7010c815140a72053f04648231c045201f101d380a14119a02c90a6680a24051a02ef01408062c03ca018d00b68080c11a202ff018480554064204270314817dc01e201ed00ef40c8614fa0a6f01694055614f20a6d0169403c6118208c708828231402da0155046682244114a083903df822f4117e083b031f817c40bca0f1f0652803c403d50309833a80d9417ae08d280f5c2334117e083b0317817941b1e02d28078c29bc14da0db502138077c164601cb00e4807ac13aa00f108e08404a05ff0a11097b4080e119a08910552817ac15be042705368080a05df08cd044882304118611310b2882344040602cf8552817ac1d7102c98a8283da2050b09ed014885a2a040708c103fb826d40f7e0819095c8406c0f820ddf0466819fc05a60177075f853341e3101f181148308c12b6098508bf830bc2496165308f7844c403ba02890146817dc13d209f7062980bba034f08c103e081efc103212b9080d8308c1186095b04c28412c1e5a03a701d2845fc185e0c2d00c38231c1d7e08cd0b29844c4299a05f700d1c3e2c11a1017f803280094000a07f70461806e40f7e1695040c84ae4203607c106ef8308c12b60985082580264018208bf041d82c2c0a9200a10452803dc16b6008b0448805fc27b614330a5482c9c118e117f0464808a423de02030aeb82c9413e208cd02fb844ac11a1017f844881524103207c1041d822fc161607f70461806e4136a07bf095c8406c1bbe0c2304ad82614209600270b3b802d4069e0c33046883afc034e03a70552817ac225605a5046480f54084e0f7d031d823340c6e167f050a8286c14da0a69046980bfc06de1233057b402860a92081903e0820ec117e0b0b0b4a800140fee09b503df84ae420360ddf06118230c12b60985082580264018203ab0b2b80f54004e1427061980e9c112100658012800140fee08c300dc85a54136a07bf040c84ae4203607c106ef8308c12b6104b004c80304117e083b009e80514029608c1046382c2c0a92169b09ed8009c058e00b5019a80284114a0f3d0448801940b02057f070182f2c119a13eb0b1185a3c02f3060b0469401961186095b03fb806e4136a07bf040c84ae4203607c106ef8009c04ee02c700a28231c027a08c100a58019411a2017909f5816640ad101798461808c4027a08c102a4820640f82083b045f82c2c02f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x503fb8230c0372169504da81efc103212b9080d81f041bbe0c23004c80304004a00650b2a802c40202031304528224401a608c7003c8051411a200a1084a8230201a707f7082581f040f7e0819095c8406c184608bf041d814fc1fe203a5079682c2c27b611a70460401e62d2a00650080822440bd61655045280c3c06220313005880094000a) (ReplayFast.packedGroup 1 0x1e6185a0b2502a18570c2a2a030b05a0840f200cb08c30463808a4041e07c103df820642572101b0611805140fee01b904ad859dc05b613db08e782c92004b))))
def a7 : List (Nat × Nat) := [(18,0x7c83301800990420184080039), (50,0x6a03301800b804c825812008804201f40f206102000c0048008), (60,0x2aa05801b20d406483081800b70540288132092045021c10807903401840b805802b81540a004402000e4060029012005002200f0060028010005), (80,0x7c83301920c005b82641080500220100072018), (109,0xd805c028013208702a806002a005), (170,0x4001e20ec07403801980c805802400e0050), (188,0x1f20f706002dc0fc040), (195,0x7c83541700a004c821c042015), (197,0x3f41f20f107403801980c805802400e0050), (209,0x1f20f407883a01b00c005c01f00f0040), (246,0x7f03801be0da06b02780fe061), (248,0x4001fa0f407603801980b504c82540f805c), (322,0x1980c803881840aa04d02480a4022008), (356,0x6402a00d006102a81340920300148098048008), (359,0x3f41f20b805a82c4128034), (383,0x5c029c140099043815402a005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd854a841aa012f05e302f48232c0a7608bf041d85334052202890146823340d161535031c823240c220e7706c78023c148a0ab9055b82acc26360cd908458173c1501008f8607801e62742093d00e78372200bf169500238040401ee00ff082580eac004e00250465814ec000a07f704da81efc103212b9080d81f041bbe0c2304618256c130a00990060820e4117e083b046082c2c1c0e006501ea84cf42cae163701f080104058e00b500728509c243a014b05fd82ffc00f2005f02f4817d411a209cb006f81084011e05a5004b850c402ae0bcb0462810fc09f2045b022e82334247e0876802fc2304136a005f09f581664119a01bb07d58588c0d220d410469401e60f8207bf040c84ae420360c2304c2814ec209603ab04ad8377c107608bf046082c2c136a16370a138052c016a02c7003c8033400be13eb02cc85454119a043b00dd8588c02f100cd83e081efc103212b9080d8308c130a053b082580eac12b60ddf041d822fc11820b0b0a138052c01ca034f005a80b1c136a08bd02f4817d411a209f104e58310c01be09c1060d8304c18060c05049d824f4011e05a50a188055c17960bd307d982314087604f904648234c04aa061704668573c251210c88047c2304136a07bf040c84ae4203607c106ef8308c130a104b041d854540876060b03138234c179604fd027c80eea00f307c103df820642572101b0611826140a76104b01d58256c1bbe083b045f82304161609b50b1b8509c028a03e105ae8052c20d6155700a4802d4058e08bd09cb8477c019a0c1b05cd8304c18060c05049d824f400f21583025f82f2c1f66005f04688126c09f208d302f78307c119a0355014383eaa00f309b503df820642572101b03e08377c27d6059302cc8161c015208cd060f827b413b601bb01604017e1dce057d05e54011e209603ab0013800941196053b0b4a800140fee09b503df820642572101b03e08377c184608c304ad82614013200c1045f820ec11220f9901d2817cc0836004700318017c00a608c1058583e0c2082163705ae830cc028a007180a58387a00a7095b009e806d41866120c8023c2244074a002700128232c0a761695000281fdc136a07bf040c84ae4203607c106ef8308c1186095b04c28412c013200c1045f820ec00ca0f2d046080fb4254a013d06198011c00a6006f8a6680a441e1e068b04664014e2d2a07f704da8232c118212a5005a806d4027a03ed029d81efc103212b9080d81f041bbe0985004c803041d7e102b08818041c03aa021f010e4011e136a00b108684009e004a08cb029d85a54000a07f704da81efc103212b9080d81f041bbe0c2304618256c130a093f082580264018208bf041d8233c1b3a1655005880404020a03ab044883584074a00650509828441e5a08c101f684a9407c203e7009e806d429f6107700ba806141866110300b58232413be00270468827c40302018304ba8089c200e015b00298023c2662100b099b80644031e004708168335c20d5004784b78106c202a043f009283102004f012109a084392004b1695000281fdc136a07bf040c84ae4203607c106ef8308c1186095b04c28412c013200c1045f820ec037200250467836742caa00b100808041407560891001380e9400ca08c1009e808541d66102b0166805dc02ea018d09ed80c942a2a1281071782324226608d1002382a94024205fd046283b74161e042707d78107414d21065043b4019616160f3c8023c2244074a0aa502fe8109c14f2115f082580eac119e07f700dc826d40f7e0819095c8406c0f820ddf06118256c130a093f0460808541e920eb30815805dc06a2031f00ba8080427b600710037802a400521281095a839441c5e053b046480194200e005300238402400f208d3063e8091c05f210f7099680626017a017f805c80d2a00f310ab062e40196119e051500ec83234056100278b4a80094119e010104488412c01320d9d01d58041401621655000281fdc118601b904da81efc103212b9080d81f041bbe0c2304ad82614018208bf041d8231c028a020f01148009c1182124b08d383da425f20e19086580a1405920fcd09ed801bc063e017500c682344135a099304d2827a413de0f2d046681004173a0aa50090801940a6a057902bd815cc04ce08c90851819440caa0a71054480b84203a087707328520411a608c50855843e200cb104b01d581f040f7e0819095c8406c184608c708e78100411820f69013f800f4045208cf0107822440fee01b902a68019404e601930462856fc00f200d3830d831b200f3019304628224402420aa5020080c7c119e08c7010780eac117e083b078e82d94099e00d30560810e413a60079005c8118410ed01218552817ec2149007984628273c14260891055280c7c119e08c7010780eac107207bf045e822fc10760b6502668133c1bf20c0506018304c00f208d301238034c18da043b02958107c274601cd00e98404c0636033b09ee403c60f42064e8069c41e40c4a061b018d82b0405c210a4803cc20e41076066f0310842ac08761219020f8106c17f60bff060d84f740682064903344019602ea08cf03fb8412c0f8207bf040c84ae420360c23041c822f4117e083b066f80d6406d606210a2f810ec08720877020f8106c08c604650a4084864118a0bfb02da815ac17fe066905b2819241bf213dd08944009e118608c7011480094119e020f03e081efc103212b9080d8308c028a16950080822442096009906ce80eac020a00b10b2a800140fee01b904da8377c12b609850060822fc10760b0b00328234400f213db001383db429ae0277005a80614186609ed019285454173a03a7073c833f40a8608c906628098c19da027101b58443420b210290462821dc09d20493087d816d426ca0b2f02678321a00f3081903e0820ec117e0b0b04618231c0452002504678083c0f7e12b9080d8308c028a16950080822442096009906ce80eac020a00b1000281fdc037209b506ef8256c130a00c108f28473c16fe08c9093d830ac00f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8cb009e806d4136a12a500c28041c012e0e1e8083c230c0aa61648804bc22fc117a0839041d8232c07ce03e1090e82fec17fe0c17060882ecc127209b5046184a94030a01b503e081efc103212b9080d8308c027a104b01d5814ec12b6098502f4832a411a209f100c08060c188605550113856ac13ca098b004b8440c1192061306c5814340876) (ReplayFast.packedGroup 1 0x92c560c0bde08d10773827c40d16069109ab82332012f07c103df820642572101b06118230c12b6))))
def a8 : List (Nat × Nat) := [(18,0x3301800990420184080039), (19,0x7c03541980c004c8210080039), (35,0xd5066030016e0990420100072034), (41,0x57e048021c10804d02480c004802000a0044010005), (47,0xd5066030016e0990420120080039), (50,0x3541920c205b82d4144099049022810e018), (55,0x3e41c20d506002d41320780348124080029), (56,0x1f20f407083701aa09402a013408a005), (60,0x6ef07903681ac0d303501980c8057), (71,0xd8a0f206d03581a606a03301900b4057), (75,0xf906a83301900c406002e016e0b4054029814209904a0230108078030015009204001e00d8052011), (102,0x70836817e0b3050826412408a), (105,0x79835c16e0b5053026412c036), (120,0x1fc0fb07903a81b40d306582e80a604b), (131,0x2980e106e83541980c0028011008000c), (144,0x1fa0e505c02d4128034), (146,0x1f20e807283841b00d506002e016e09003c0134092040014808002200c), (191,0x2fc0fe04001fc0ec06e02f00bc04e00f), (196,0x17e07f02000fe07602f00bc04e00f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14db0134809dc04f21590807cc0894046e13cc807bc26d404fa013705de81d1c2b2500df8574817ac272d00d98685800e4123a00d782f4856ea017f0b0d01ee80f62017b0b9f04984010e008603a9048e402c6154205eb075c82daa015303790703402462472086a8045c11ec1b8603e9074a401f6116a08870016c2a1415f500298014800b4151e0dc2803dc250c061e030d076c401de140609fd04ff8280415be067f02f484a840b1a16408031c160c0b6605de8020c13440caa0a9b0638400fe0572153e801ec13d4294e106b089a400ae0b06058d054e82b8414da05c90215853e42201002781ab82cda004b0637031c8441c165e05e50949400162d2a07c103df820642572101b061182614127e104b004c80304117e083b0461800140fee0ddf04da80094119600270463800ac036a003d02a2800fc161600410452803e4011600630054853ec1e4a14590a5440106103207c1041d822fc007e0b0b00128232c007a05450461800140fee002b00da8009c118e169504da81efc2572101b06118261420960099006080eac2cae12fa801fc00941196003d02a2800ac004e08c70b4a800140fee09b503df820642572101b03e08377c11860c2304c28412c013200c100208533405220295046681a2c0c6e063905728018c114a15350464801dc006e003f0021822441e5a0fb101f683f1c11a1007784668230c036a07c103df820642572101b06118051412b6104b045f820ec2c060c3107e88441411a208c502f383c74171900638b4a80a54299a054503fb826d40f7e0819095c8406c0f820ddf046180264018200f9007b822441f6208d101c58018c1fa10041801e8230c000a07f70015806d40f8207bf040c84ae420360c2300138231c028a0025046585a54136a0ddf04c280264008208a5075f805dc2c9a10fc8020c00941196003d02a28230c000a07f70015806d40f8207bf040c84ae420360c2300138231c028a169504da8377c12b60985082580264018208bf041d80eac00820891007f803dc020211ff001f8476c1fa20f25093d8488c28b2165704688545412ee08c907968284c0d02061306c583b0423f6043b029682a540bc2096b08ef837fc2459004180128232c007a05450461800140fee002b00da8009c118e169504da81efc103212b9080d81f041bbe0c2304c28412c013200c100208234413e2038b07e88584400c7145908848580a008300250465800f40a8a08c3000281fdc005601b503e081efc103212b9080d8308c004e08c700a285a541bbe095b04c2817ac0d02004108658084c040a162a8020c412c075600250465800f40a8a08c3000281fdc005601b503e081efc103212b9080d8308c004e08c700a285a54136a0ddf04ad82614013200c1045f820ec00820ec104648440c24460047801b83cb2008309b504c28041400820f2c801ec230c000a07f70015806d40f8207bf040c84ae420360c2300138231c028a0025046585a54136a0ddf04ad82614127e104b004c80304117e083b0467836742caa00b1008080414042603ab044880104008e005f073a805ec242e109507e68432c02ee018d01008283c14260a11001e8234412ee108500548048400ee08c9003e801ec01221009003183ebc029a1337017e807d403e601d1004bc064c1739006381668412c075608cf0461806d40f8207bf040c84ae420360c23049f822fc107608c50996802fc017a1435027681a1c15be00970031816a4157e0ac90563837841a8a043b026d829c4152a056502b380286264e0a46804bc06342c4a16268031c1a1c09da0d7d0597834fc1e3d005f858583d1a008f107708ec82c2c0a8614a88020c0fb407b61077073f84762005707c103df820642572101b06118230c004e08c700a28009411961695000281fdc136a0ddf04ad82614209600990060822fc107608c105858150c008208cf06ce802c4020a03ab073c80f4c18660c2d01f683b6c00561515084382312008300250465823040a86081903e0820ec117e0b0b03df84ae420360c2304618009c118e01450b4a800140fee09b506ef8256c130a104b004c80304008200630a2c8595c07a614a904528287422fe0c2d007d803dc1e0a0ebf0448823340b4a141100dd8409411a1004180128232c11820543040c81f04107608bf058581efc2572101b06118230c004e08c700a2800140fee104b004c803042d2a005f02d2801041dd208910462803fc01ee160b00234017e103207c1041d822fc11820b0b0013800941196104b002f823340b3204f90b1a8530c1c06006f856e843c200bf07c103df820642572101b06118230c004e08c700a285a54000a07f704da8377c12b60985004c806ec1e5e00b5061983afc006e0047805082292008308c102a1820640f82083b045f82c2c2d2a07f704da81efc2572101b06ef8230c0b4a00b10a0883ba411a208c504f8808ec2539002780128232c2d2a000503fb826d40f7e0819095c8406c0f820ddf06118230c12b60985049f8412c013200c1045f820ec0a76002700208229401f600f9007b8022c112203a5079680fb4008e08c10585858dc1a1a00b5050e83afc0b4a0f0f02be8317a008f07f704da820642572101b03df81f04036a006f0a7d40106004e00250465814ec0f7e1695040c84ae4203607c1000281fdc1bbe0c2304618256c130a104b004c8030407560047007f8040400be013d00da80284012e03d307968283c074a0041070b830c401ae08d10ac181a04299a0b5f0464817a41d8100d783e081efc103212b9080d8308c130a07f704618256c1bbe09b5009e806d424f6104b0029825dc18620c330928824fc107208bd04f88272c03020183062283fe4044e09e5003b848b400f609c104c48037c265a02e5016b851b405120b50804bc230c0f8207bf040c84ae420360c23002f804f4004e16950023803fc000a07f700da80284020200f7082580eac004a08cb029d826d41bbe095b04c280264018208bf01f684a9407ce11db00298509c273a0041006b803641422009707d1804942681) (ReplayFast.packedGroup 3 0xfb807c80424116a0443007d824fc18460a3101d0812341dd60eed04d68327c01fe03cd00a4c1d3c0a4501398443808ac123a02310483808e411c6138b09b7826e4104e101b071d824f40fb208e1042481f6c10960e6306e0848341226097b08198308401f2048d008683734024b11a304984041626de0139009b8528c1b82120d09a8839ba020309b9009a83794027201370ac78528a01ff036304e4809dc066a0dbf0199825f4137e00f8807dc238c2716136f04dc8209c203607d903ed830842706120d0ae2802d4026e0ec90099804d405320295008680424125a09310ab5822d201ef136f04dc801cc01ee0c210906809dc026e0bbd03a3804ca01ef021709b7826e400e60ead007b804cc0e8e))
def a9 : List (Nat × Nat) := [(2,0x1980c004c8210080039), (18,0x2000f907883a01b00d606803081700b605a82880f0070), (19,0x16007001fc0fa06102a8140092020), (20,0x11008003041780b804c81840a00300088038018008), (21,0xf907883a419e0cd06102ec1700b50588288128034), (22,0x4001820bc05c02dc15e040), (30,0x8003c41c20d806b833c19a0ba04c8248114060), (31,0x3f41f20f106802c010206f), (32,0x10007e83b01b80d006682f01760b004602140f804c), (33,0x1e009904a81c002a005), (35,0xd805c0280132094043815402a005), (47,0x3841920c205c028814009904b0248114018), (49,0x8003e41e20ec073834019e0b0), (55,0x7883b41a80cc062830010e040), (59,0xfd07c83c41cc0dc06a827810a07c), (61,0x3e415007903a811006002900a0030010005), (62,0x10007803041780b8038010006c02e), (69,0x11008003041780b805802640c204d02000c0022008), (72,0xf006082640e0028), (75,0x14c066017c0b8050027813408800f), (80,0x1fa0e106d02e814009e04a024811808a), (84,0x3e41920b7050026410e018), (88,0xfd07c83041700b50500250080034), (94,0xfe07d83c81e00ea06d02e80e003b), (95,0x3601840b8051027c13209604a024812208a), (107,0x7e83e41b00d5066825010a054), (108,0x7e83e41e00d806682e013209404281c0032015), (111,0x1fa0f907a82e8166032), (123,0xafc55406402a013209004502000c205c028012408203c01c00a403200a), (124,0xddc0c205101f40c205d02100e804401e), (125,0x1bb8aa816008883f01e00e006e035419a0c806103041500a204c824011408003e81c00c205d02c01500a004c024810808203f01e00e0052022010007803200a), (127,0xddc11107e03801840a203e81d00d806102e81600a004202080fc044020), (128,0x1550150090040014008203e01e00e00520200088028010007), (130,0xafc5540a082a012008a02801240700300148080014008), (146,0x3c017c0b005782a80fc070017004401e007), (156,0x8803c017c0b004801f40e006102e814009204101f80b8040008), (164,0x3701b00d5062030413209403a8150082019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6701058016c0436136d0108809dc04260497069d83bdc0e82026d0118824241ffe01568109c04e41fc6091f04048227c03cb0d5b083a404e61246080d04518356c20e5001b863f8202c1266092903f1820ac10a608fd04908228407d20d5b022780e9423660a0a800ac25b400ce020b002d8086c042e006909b680844026e00b5013b80b1c00ea09b9000d8070c06da01e503a381d3402720759008e80944034e01b50620809b4134a099d04e4827140e1606d3000a81d0c057a00ad03a481c0c029a0929047e84c8421c1014d81078247c124e08fb042781f7c105208e7044f84c84232a0a0a809cc006c03ca074d03a381b6c06da01c304dc8258400ce020b010d8085c00d2136d010880184026e02c7003a804e4026a09a504ce8268c138a02bd03a480534041e091f0493823ec109e07df04148239c113e0b0b0ae584e4408921111080d842cc121205090611850c41865020f8a5b83d041131014d80f28006c06da074d04dc80b1c03860137003a801a40272013504d280af40e9209c901058086c26da014d0494824dc041b044f08bd404e603ca0747000d80db4038609b904b0825b400ce020b010d8085c00d2136d0108802d404ee007500948044412fa011704bd809b40e86020d00a68113c041e0929047e824dc11720fe302d18362c0e92013904374083e089e074d04dc8019c0416005b010d8085c26da02c7011883d840e92015708118567422f608b280a6c006c03ca074d010d8213c11ce093309c880532041b01370163853540eae0201033980824123e0927047d8213c0fbe0829047382224116e0b0b05428110c0c420c9507d080f9424fd0209833981d5c089e0203047a82374108a020585b0851da040707570a5b83bfc0e9215bc8100c24d41246092b045d8113c0d060613074c407960036036d00e1826e400ce020b010d801a426da0211009b809dc058e0075076a82ed416ee09ab04d282674138a011d0088825f4022e148b00f280af4271201f300fa824d41246092b045183e04117501f58a45804dc016a01f5048f8249c1112089f093b822dc015a03af01ff8517a03eb148b04b2825b40cda0cad0a5f83e54116101f38499824a4124209370450822e40c120f2880f2c522c06da01c304dc8019c0436021700348084400ea06e103b8853d40e2e0ed7013680a4c0ed6001d049980794126d001d856f80074191a05eb00f5c17f4123d001d849a8248c0cfe0f94800dc01a4026e0075000e8006c03bb035d00c9c047416ed001b84dc801a4026e0075000e83b5400ce020b002d8086c042e021100ee827140036093504988248c126e08a3033f8064c1f29001b84e2826e4026e0ed509b68006c123a092d0492824bc113a05e900f4c113427ad001b84e2826e4026e0ed509b68006c16ee0111008b80754126601e5833a8077a03ab066f00ec80732003709c504b6802d406e2012d012e83104003601df00ea8522c03ca138702cd8360203cb0f91044183e5410e501df8499823f412420fed04504077613720069009b801d4003a0ed500338082c0436021709b680844176a0cab01b8809940222011700c780734039e01d904998166411f901d980e98075611f6110d04444074e0b3208f50455817a41a8101cf848e824b4124a092f045a817a4088e13d680e6c06ec03920f91048e824b4116a05e900e5c111c0c6d01c98499832b4117101bb8444832b410e9018f809b83b5419be09310491824dc1176044700c983c82003b09b900338082c04360217003484db404220335005a801d4003a044f00c68063c1522068d00c9818dc037608ff049182ea4296e090d049b8272406c6124e80ddc01d4026e006904dc802d40422136d010b8086c04160067000e80634036a070b00c781a34089e0193031c81d441522096d002d80d3c06ba011d01288069c1882034b04ce827240da6001b03a5802b40bba0b2f038182b7c2b4e088a80dac522c2b8209c500d3c0d74023a013480c9c04dc016a059d02cc8166c11fe086100c8c0d74023a0fbc80c7c02d40422136d010b8086c0416006704dc80074031a044f03a3801a4026e007504258238c123a09310048843042716011d038580534026a092f06c081d241dc5018d82278060c123a08f90492802441fc605a308e984e2417020e8c80c1c19e41522018102ce816640b3608f5047b8218423a60b8102f98225203030dc7031b818e411be084707f38246a02ef08ab0459816641fc5001d810d824b403020935000e822dc08aa0176800ec086c105208e709c88406c0fbe084f010b823ec161613ed03858082c124e09b904b0825b400ce005b0034802d400ea0111079881d241aee0915000e8093418810181810d8239c0fbe084f04148085c11f60b0b09f681c2c0416092704dc825b400ce005b0034804dc016a007501ae8047404a20135062083604003a074900bdc35dc12290177810d8082c124e08b701d78110c105208e709c88406c0fbe084f010b823ec161613ed0385824b40422091f04dc8258412da0067002d801a426da00b5003a8188408721051038182454015a0aef000e80934130a074906208308c022e0d7b00b5c46c41111014d809b801d400d209c901b1826e4026a097b04be80444023a096105da804a40e8e006701058016c0436021709b680844016a027701638052c1ec2134903a48055c1212091f049a8249c11f608b703ef820a408fe062105858110c075e101b025f82f4c029a043880abc055c02b7092b0ace822ca02af044f08bd81f9c105a08ff04868400c1176101b077b8362c092e014d824c81c0c18760c2080a5c24b4124a0931045a80244089e117b06c581c2c27120139838182bba01f709570b07401ce06c609c9047184e2c26de09b900398209c203607db03ec83ab4020a0133039f803dc0456091d01188241c046e0225011c8238c2716136f0039826e41392036303ed81f64104e101b075680414026a0217071d824f411c2084904258483c0eae0747039f8486c02521081044382a140272027706df825f401f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a68109c40dc1006123d042281f5410460a8f069c40836042e136d063f840dc04220741069d812ec18f2020d0401821140faa082301f48562a041b04870954806942105015b84be80934026a09bb04d98502c24ba00910ae48219202af021709b6831fc206e074701058084400ea084703eb823dc123608250402824a407d20a8f069c836442aa603630482824440e8202310126809b20037021709b68005418fe103701058086c00d20211009b801d4291609b3000d8272406c601a7009a8044402ae015b07654055e00ea013700348522c136609c900d38086c042e136d00ab823ec041a08fe80abc04dc00ea006901b18522c136609c9009a825ec12fa011100948069c0e8e0217000a831fc12c2) (ReplayFast.packedGroup 1 0x21d881182f04034e09bb04034086618fe103701f482a3c1c9a113f08f583ffc103e08410227845ec297a090d0483808561376))))
def a10 : List (Nat × Nat) := [(10,0x8882640c2059020807c032011), (13,0x4441f80e806082640c205902080d003e019), (14,0x3f41e20e806e02f016a09903f01f00f0054), (57,0xf0054026412007d03801840a004902080e0052019), (125,0x4440fa06101e0074028011), (156,0x7f032411008603f0150068010), (165,0x4a01e00d806082f813207e03c01c00ac04101c00d8032008), (166,0xfd07403701b00c1053026411c07802b0150090034), (171,0xb003f01d00d606082640c2059020807c032010), (173,0x2800e8070035c1920c104c822010006102f815009004101e00e004001f), (181,0xff07c03c41d80e806081e00e002e), (187,0x1fe0f9078830416c09903c0158090036), (189,0x1f00f1074035c19209904401e009c048), (192,0x8003fc1f20f107403601700b003c01c00ac054), (193,0x4a01fe0f907883601820b803c01c00ac05402400c0032008), (198,0x2500ff07c836018209903c01c00ac05402400c0032008), (199,0x8883f81c00d8060026410207e03c01c00c20540240104070036018008003e008), (200,0x14009402a00fe0680308104070030014808003e008), (201,0xa0030010007f02080e004001f), (211,0x14003f818408203c01c00c004001f), (218,0x5001fc0c104c818408203801800a004001f), (221,0x10007f83a01b00ae04c81e006c02e), (228,0x10007f83f01d00d804c81f00f0036), (229,0x8003e41e80e806c02dc132078), (230,0x4001fe0e806c02640f8078038015006c02e), (231,0x1fe0f006c02640f807803801580a8036), (233,0x8003fc1fa0f907883a41b009903c0150090036), (234,0x7f83f41e20d804c81f00f007002a012006c02e), (236,0x10007f83f41e20e906c02640f007002a012006c02e), (238,0xa003000fe06102080e004001f), (239,0x10007e03c413207c03c0150090034), (242,0x7c03541920b5048822010c078), (244,0xff07e83e41e80d806b82d4132078), (245,0x1fa0f807a82d40f0054), (249,0x1f80e806c01f80f807802b015006c034), (250,0x8883fc1fa0e806c030013208003c01580a803801b00d006002e012008003e008), (256,0xfe07e830413207e03c01580a8036), (257,0x5c01fa0f906e03601aa0c104c82000f00710280104060019), (258,0x10007f83f41f20dc06c03241840bc05c02880f8078), (260,0x2e00ff07e83e41b80d806082f013208003c01c40a80500240104060019), (262,0x3a01ae0c906082640c20590288104032010), (263,0xfd07c83a01b00c104c81e00a8034), (265,0x7403601a80c906082200fa06102e8150090010), (266,0x14003f81c40c204101e00e004001f), (268,0x5001d00d806b83541920c104c82440f0061026012008203c01c008003e010), (270,0x57f0a003f81f20d50668324120088030812008203c01c008003e010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e709c88406c0fbe084f058581f7420ea0c23024b8571412aa12410619406d604360829047384e44203607df04278085c11f60b0b03ee8082c124e0211048f84db4029a00670034804dc016a02c7003a806d4039e01dd09f5856d41c9a0d910281813fc12120915049680db413da0ef9015f83d2c111202ab049a8086420ea0c2301bf85714295502198543804dc016a094309848356c145613830a9d8549c01120e5d0100c115c082d01dd84148239c2722101b03ef81f74014e0b8104c283a7c113d01cf803a801a4042e021b010884db40416014d048f8249c036a08e703ef8213c105208fb058581c2c260a1447076a841d4253e0497072e80db422b604ff05d7406d611ce07df0427820a411f60b0b0a4584fb410da09c500998511c06da0265010c8456a029b09a904dc826ec13660c7f00a68247c11f6084f03ef820a411ce08090436824b4288e0a0b027f855ea029b09b9063f826c41366014b00a681fb4032307fb03f481e940fe20e8703f74053613720c7f00a5826c4136609bb04d480534284a045102d182f6c14f20a5d068782e5409fe0efd02ed80e5c031f0413084b4053610d60867010e821a20273125f00488113c0fde0831042f81a340b32001b827f85072002b021b010b800540036013903a380534137609b3092f84fb402b6116f03f7405360036013903ab81d1c042e0015063f825b400ce020b002d8086c00d2136d0108804dc016a0277003a8063c032213ed048f8213c0fbe08290473820240e1603e905478330423d6091500d280934036a035d008e8069c04da0c4104ce827141b0207430369802b40e92070300a6406d6101203e9090982a3c105207df0551831fc12da09350339832541602127f045b8318c02220b3301c1831020323018f000d804e415460757010b8005418fe006701058086c00d2136d0108802d4058e0075022781a0c032201b500c682d8406da074d00ee81d240b4601cf07aa807d610ce0ff70431407761fc614b7048d4073e0e16074d022782a8c026e00b5016381d240b260d81005382e04174e09a1057c804a4022202c3015e81d2c0e820c770b2d818240c1608b280dac06440272001b04b08019c0416021b003484db404220137005a801d4124601b503f3820b4204602010a5b81c2c203607490798406460272001b00338086c00d2136d0108804dc016a007503ac8069c036a099d04e281c2c014e074901074063e02720747000d8019c0416021b010b801a426da0211009b802d400ea08fb047a823dc02b6044f02f4852dc0e1613d703a48064411fd0139800d8085c002a0c7f00338082c0436006909b680844026e0075009c823ec11ea08f702f48052c031e09c5044a8113427ae01dd047f4052e1376014a809cc006c002a006701058086c042e00690108801d4027209bb04d9826c4039e037101ae80994039a01d908a4821ac22b6084b03ed8209c11c60e8680ecc443415be07f106f582222039f00750108801a4042e021b01058019c002a001b009c82654132e09b308e58018401ca148b006e826c413760c7f09b6804dc016a027705bb804740222097d00e68073c0eee032d013681d9c03ea077b063b8089c0cde01d88113c26cc1376099508a483b24125a084b03ed8209c1d0d01f584dd826a4043602170ada834141a1d01cd849a8248c10e214e10498404e618fe136d009b802d4039a018f04ce82714291600a709f58087c044e0b77008e80444022e01f50495804e4101a08bb0a9982232044f037101b680994042a0adf0657820241f2a0802810ac456c03ab0f95048e4063e026e0ed509b6804cc195601a701b6809940222011700c78073e03aa01ce80e6c04dc039a059f02d18247c125a0ed3093b40736026e0ed509b68085406e2036d01ae80994044e09c5065580444022e01cd00c74089e043e0f7b048f83e9c1245021f8a9d81fca042b0137009982ddc133a09c5008e80444022e01f5045183dec1245001b810b8005418fe006701058086c00d2136d010880184026e0075000d8084c042a0ed50405824cc125207e304158214c11d6092101138511c0b46045107198087c09fe04fb0a4582e542b6e092e8113c04dc1daa09330109802d410de021f02d2816641b020ed104974087e026e0ed50490823ac10a6082b03f1824a4042602c706c8838cc1c9a0917027f813ec1216092f0861827b41e960b77072e8044403e50215809b831fc042600e504ca8265c137609b30a458472c01ba02150436821ac10ce086903f7808761062085f03d8820440b320fdc810ac26ec18fe0213010a8247c124e080904968511c043304ff02cf834ec20e9021584d98522c137609a9063f8084c0b4604510a128343c14ba021504058412409fe0efc810ac0d8c05d20b7707be804740222092b04918541c11750213847d823f41daa158d00a5c26cc1b1208f902cd821820037006701058086c042e0069009b802d400ea0747000d81d24029608fb047b823f41392036300ad826cc0e160aef009a81c0c0252011106c64056e24ba086080a5c006c0436014b04dd826cc0122059909f64052e058e021b000a8085c18fe0747000d81d2402ae036304e48019c041600690108804dc016a0075009a80444029613ed048f8249c101208b7038582e0407d21543022180ebc1f05014b809b801d400d202c7010d80054042e0c7f03a38006c0e92015704e480d8c026a01170088804a4034e096504b18019c0416136d019a802d4089e059902d18052c13d60dcf0a6380b0c04c2074b019780cc40e9e09f503aa8278c0652032b01598276c15de15c108e9821a202af080b049980fa4151e059907a6824bc2186090b04dd83d5200370217000a831fc0436006909b6804dc04ee0075081b8006c138a015701098056c1016093303f1820ac10a6138f01f48113c22f614bd049b80854125d0213847d83624089e117b00d3823fa02b7036303a38085c002a0c7f010d801a426da0211009b809dc00ea015b0106809b404620213010c8202426de07ff0227845ec0439) (ReplayFast.packedGroup 3 0x47701b5040481244122a0019061d80204111207df0ac3822dc075e0089010c812b40422091f042782c2c07420e4506bd8121c261213eb09b68053400d20137005a801d4125a059f02c78029c17020987044f833fc237e044108af82c741f06093302ec8105c08da0ed4810cc086c036a080904148239c2722101b03ef8213c042e08fb058581f740416092701088247c26da014d00338016c00d2006100d0801d42b6a01c700e78250c13f603a109848121c27060e450918812fc122a1587024c80064187600810044822241bee0219049684dc40b6e021d88d58065a043308b701d782454101201c700d080b1c06da11d502e880aac126a02bf03108117c17e60443021c4073e1052))
def a11 : List (Nat × Nat) := [(10,0x44413206102c810403e019), (13,0x10007c83c41d00d806483081700b005102440f0070), (156,0x3e41b00c906082c01320780380184050010), (165,0x3e41900990440120082031), (166,0x6c02640f005602a0120082031), (171,0x2e00fc07483801920c104c82200f80780340184082010), (173,0x1c00c80608264090028), (199,0x1de0a7047821810802e), (200,0x7c832414409904800b8050010), (218,0x8883e01320910308164082019), (230,0x7f03f413207e03c01c00a8028), (231,0x2220f807403601ae0d5064826410807802c8050022008), (234,0x10007c83c01d00b504c81e00e0054), (236,0x10007f83f41e20c903c01c005c010), (238,0x2500f806a832415009104401e00d003801800a4032008), (250,0x10007e83e41780a803e0150098028), (256,0x7f83b81820b005782a814c02e), (265,0xa003f01900c004c82200f00610240104070020), (266,0x4001e00e807002d413208103c01c00a8041), (268,0x11107c03a013206102c8104052019), (270,0x5381fc0f806701e00dc061028013c08c00e), (271,0xe805a0264068010), (275,0x2500f006483081320780340104062019), (285,0x55408883e01ae0c9063830813209204302140f007003081640ac048023010405201900b0028010007)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74f009b854d404fe093700ef822e40503035d08eb409fe01ca0137003a8272406c60ba706488568c1aa9027d8227804dc016a0925048e8212c0fb6082704718430412620b0b013c81694296e092f04e483a44174e08b50094804642a6a03af03098221c08f20fa109348413a04f3070b076482e04130e025d044e4094e029a0137005a83b5404a60925048e824bc0bd20263013384f5c27d605a30498809ce1b02026d81ae804ca04cf063707be8553c0d0a09310132c396c116902638072804dc016a0451022381134116a0263044e4094e029a0137076a8166404a608dd042281f541046091b049082c2c0cfe0adf06bb854d41bd608b1040183ac412460dc708868114417da14b104414094e026e0ed50072802d404a60929079085384088e044d04598226c04c70bf104e28260c1dc10253809b83b5401ca00b5006880dc406ba0f950a9a80834138a132b04c18037401c605f5031b8190408a206090788802b201a30b77072e803441142020d07908396c088e088e8068c11342ba60f2106e384a64117100158044800640422136d010b8086c0416014d0034804dc00ea036d000a81d340b320ed5009983974135615850068811341f2a0f3f0790817542092023b84948049e06f20d3a800ac0db401120019010884db4042e021b01058053400ce0069009b80b1c00ea023b000a83b5402660e5d04d280344024e02bf00e180714036e01ab063f834f41202122f09f182412024f013701b683b541cba00d1009982674134a09ab05bb802d4024e08df042381f5c11360929022683e6c1f3205f3079f83dec14da0a6906a783df4015a092b005d83e4c023e02a7020b82212024f013701b683974024e020d022680e940be60f3f07be841cc06f20f2b08d94083611420ec504514049e026e036d072e80b1c1cb6011f008c83d2c054e012704508223c0bd204470aa74049e089a0f9b01d283e640be60a6d05bc828d42a9e07bd043a84d8c115d00d1848d824841132044d02f583df42a9e0923072d822c2002b023b01b6802240032021109b68085c0436020b00a68019c00d2006100c280394058e0075000a82374108a07d504118246c16160fe3049180344024e0f4b048782f3427c6123104818200c0e7609590729824840d060f41010783fbc138a09830095c17b401b9012783858113c026e00b504d082694015a0ba70381804a402260d8b0458403460386020c800ac02240e16023b01b68084426da0217010d8082c029a00150033801a400c200e5009b802d4058e0075012980a1c0516026304e281cb413060ba7006e8038c015a012903a78260413f209bd03928039c0e061313017980bc413d600d1015f81d04038601b7063f808341a7a09048068c0344025602b7005d8049c266e0aff04a082bca04c7023b09b680064043614b7004481c2c089e036d01088085c0416014d000a8019c00d20061009b802d4058e00750131809941f3603a507cc817cc1f2a0f3f0529829dc14da0a6904c382de4146a0471023c802b404ce026d015f827ac2092092901bc846ca04db020b010b8070c18fe020d09fb8201204cf070303a58099c00fe02a5005d8393c03e50267820b81ed4110a0d530585846ca04cb0019022780db40422136d010b8086c0416014d000a801a400c20335009b801d4113608a1010f83f8c139209eb007d8228c2b420e9101998223c0e9e154e8131c0db4066a09ab023a82a841fde0b91044d82284043e05f50304827ac01f603330130c568411450253804481c2c0476036d000c8084426da0217010d8082c029a00670034802d4058e00a705c082684130e02bd03a0809742a5d023b81b6802240032021109b68085c0436020b00a68019c00d20335009b802d4058e007509f58168c014e0aef07aa83604170209a104c3804cc174e02bd016181d1c0386026100d5802ec18fe0253011d8055c174a154d012ec2a841f35023b8551808ea04a7080304418240c121e03e9054780e1c232d023b82f483e6c2a990089800c8084426da0217010d8082c029a0069009b80b1c00ea148b04e28022406da01330a058497c0e9a0869011d816941eaa0863023f8094c04ab122704374094e0e9a101f05df855240e820c750432408ee291609c5010884db4042e021b01058053400ea0069009b8022406da0133092f820440f62085f0418821a40e9a001902278502c026a101f019a80b1c2b9614b707f181d0410de15c104f583a44057e085b019e8553c03070e0f019940226291609c5000c8084426da0217010d8082c029a0069009b801d401120091048e821ac1daa013302288168c125e0371077240226291609c5000c8084426da0217010d8082c029a0069009b801d40b320183076a804cc06e2035d0044806d408a20a8d00c04060e003205990a4582714042e101f010884db40436020b00a68019c066a00b50a058497c089e068d00c1852dc17820f2304318570410de0e0f010cc0d74039b023105b6406d610ce08690762821ba011301cd049b400660422136d010b8086c0416014d0034804dc00ea08fb042781f7c105208e70585806d4101200190a4584fb410da09c5076a82ed41956093301b68099422b60cdf05468167c221a140504448043c116d0019810d806d410120829047384e44203607df03ee8085c11f6021109b68082c029a00670034802d400ea021909f580064184615c5005381c2c0b3e092d00e183d9a0033021b010b823ec043213eb00da82024105208e709c88406c0fbe084f058581f740422091f09b68082c029a0069005a80b1c1286048709c180064098604c900e3824b406da146f015e81c2c2bc50019810d80844123e0217047d8239c0fbe084f041482c2c07420e4509c88406c0fba094309c184c2413f6021909f5806d41012020b04938019c00b601a10163812640922091500d6800642b0e0c3b045b8020401120889011d84754126a045f020b84ab404a302ab0aa5408ee04360829047384e44203607dd04a184e0c00ce09fb010b823ec04160927024c8016c0475) (ReplayFast.packedGroup 3 0x27d8a5b823f204a70b6f009b802d413060e5d0385811c40cf200ad047f81c0c23ae0d8c8044c0394026e0f95044a82714192205f5031b81904089e06090974400560032021109b68085c0436020b00a68019c00d20061019a804dc016a007500448005404a6074700c6809f40b320a91034682ea41fde074f013f8246c124614090a9a80d74041e11d70458409fe00ea0061010884db400d20217010d8082c00ce001900448005404a6014d03a3802d4031a027d02cc81a341fde074f0227803941e420f95013f824a41136028b84e48324204ff0019003a801840422136d00348085c0436020b003380224002a025300a681d1c016a018d013e81a340b320f95022783c841fde))
def a12 : List (Nat × Nat) := [(10,0x4441920990308164082019), (12,0x4441f00990308164082019), (68,0x8884001f20e806c035c1aa0c804c81e009004101c00a4040014), (104,0x14007c83c41d00d806b835418009904001f00f004101c00c0052020), (147,0x3a01ae0d0064826410e048), (149,0x2680fd07c83d416803c01c00d4048014), (193,0x5f01f80f506a82a010007d03d01b0078028), (218,0x1fe0f9074036015007c03c01580a8028), (230,0xbe03f010007d03a018409a03c), (262,0x1f20e806c035c1aa0b403f01f00f0034), (268,0x17c07e01fc0fa074030813408203c), (285,0xfc074034019209904381f00ac048), (296,0xb803c01de071034018409e041), (297,0x4442020f906b832013204802080e006a0300148080032008), (298,0x3e41aa0cd06082a00f8028), (302,0x3e41aa0c105a8290132034), (304,0x3f816807d03d80d003c01c), (305,0x2220f9078030017209903801040700300148080028008), (306,0x2800f006002d810007f0380104052020), (307,0xa003f41f20f407803a01b00d706483001700780380104052020), (310,0x14006001fc0c204101e00e0060020), (313,0x140094030015007f034018408203801800a4040008), (316,0x12807c83c01aa0c104c81c00d004101800a4032008), (318,0x1f20e806c03541900c104c81f00f0048), (320,0xa001fc0c204101b80d4060020), (325,0x13405a01f40e804101c00d4052014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75013b81d1c1e36086f056f82a8c0ea607af03d8856e41e8a085f04188005402ea00f50a3b81d0c04e207450101853340b1a01670a7e844b40e7a0869031882f1204070adf007a81a341522044f02ee816bc2aca0b290763804c607920636807ac1a3415220583064c401860f5e07b10adc83d1400ea001500368522c0072006b04e28472c01ca0137013b826ec06da01bd0099804d40e8e097905d083aa4177a134d0437808bc045a0863055181a0c1c4a0ae304de819441c260b02800cc522c138a0015009b809dc058e0075029f8006400c20747092f81d4c01ea0131004880db4037a01350754809ac177a097d03a18080c10de0bbf011b8533421420e250ae0804242b3a085a8098c018424be07af03d8801d4026e00190adc83d1410be083103a98113c0e8e053f0a45827142396001500ba8039404ee074d054881a34026201bf0155821942ac615c1015285334162e1267043484e0c23a615c5001a8383c01b902ab803a804dc0032027700ba8005400c2074703a98497c0f5e07b10adc83d140e9a013100df81a34152200f5042f820c4089e053f0a4582714066a02ab0a6683c840c6e0f0d0152821bc1c1e09ad0ae080d8c1b7e0fc9019940aae00ea027700ba800540e8e0753092f81ebc0f6215b907a281d34026201bf007a8522c026e0167039e80aac2b82035d08eb82cd404d6085b0434856fc075e0eee8155c01d404ee0175000a81d1c0ea6125f03d781ec42b720f4503a6804c4037e06db034682a4401ea044f0a4580cd40eb20fdb02da8218c205613830704821a40c12056b074c819a410de075501b180a9e046216448152c4a6c0c6d0131834682a4424be07af0adc820440f62085f04188388c089e053f03f782c3407d2150f06ca8459c10c608650b238558c0c6e063907f38570201eb125f03d781ec42b720f4504088217c106207530227814fc2916001500ba809dc132a099904d4826e413760131067581fbc01220b0d01f48050c1b2a1167070d8218c10ca021b0b2383c8410dd0061803a804dc0032148b04e28005404ee006101b481dd402660bb505bb82654133209a904dd81cdc01ea0ceb04358388c1062085f03d8820440fde0b0d00a18518410ca01a906638558c2b5e0869043880a760c120675085a4050e0f5e07b10adc83d140fde0811042f820c414160c2301bf837cc027a11470431403d6291609c5003a804dc00c203690099826c4137609a904cd8265416ee0bb5000c81144236a113700a18166c28d600f505ca809fc14f20a75052e8297c02a2088b043d81ed41026067f02f4819441f8215cd06318157c07ba0c8280a8c0fc407e612ab08244050e08a211b504d8826ec0ed20369029f845241a1e02a7014e818cc02850061803a804dc0032001500ba80184132a099b04d4826e4137609b1003481144236a02a508a481f6c104e08e309c58343c0fb20807080d8169c1e8a02a700b3805942766103308e685a2407e60e8f01bf80edc14d20b75020a8054409ae09128153c201c236a01c108a585a241d0a103280a1c1f640fb60827047184e2c20360f450403846d4002a0175013b805942766103306118473406fe014301de80fac2bba0523039982ef2054b0451089b846d40b3614e1007a823ac105607e3068a403d608a211b5089b8166c04fe11cb0a458039418ae00f4813fc1fec0fd207a5068b403d606c6045108da851ac14f2059b05ed844dc291609c5019a809dc16e6008900e0813dc177a0231090481f34103e0b89043f4022608a211b50a358297414f2059b05ed82e540a7e05db01ca8333c072e03bd0ab68104c240a0d528034c01d4026e006104d8826ec137209a9000a805d404ee0ceb0435820c410be07b10408856e40f5e07ef07a282c3401120b77007a821bc04360e1d01f5809fc10e2006906c3409fe22c2027d84328094e035215628034c119c00d1021b80e08141409ee0bbd0108c08c410c5006983f781ebc2b7207b104358544c1a420ae10034403d60f5e07b10adc83d1410be08310435814fc002a0175013b801d40cfe05e9056f808440b1a0583007a81ddc0e72021b0438816dc19a20cb300e0854040ccd021b842f820c410d6053f003a8044c10b604470a83856b410d20b1d0aaf8085e038205d88108c21ac0cfe0f9107738082e10e20113042d403d610d60adf02f4819fc10be0831029f8163401ea087100898216c088e15070ad6821a4163a024702ec843540382026a807ac21ac0b06058d03d7856e40f62085f04188349c2d1a00688044c26e40fde07af0adc81ec41376086b0675826a406c6035d0437821c419a20f910693813dc00d308650033c591c10c50061829f8522c138a0ed50099832ac06e2036d01ae8018410d60831042f81ec41022086f043882b7c0bd20d41042d83a2c26ea085902db83e440b1a05830659844b42d1a0ef306f18199c154e0e6d0528832f200c3053f0a458114400b6059b0a7082a34172e0637031c823ac1fce0936802dc11440a7e084b0471824c4125e0ff302f483a64116a063705648180c1d16137502ca85a3427aa0e8106ed8221c1966147902a7827540b7a0d130333839b409b20e56800cc522c138a101f04308052c24be0ed50099823f406da0369003040056026e0075010884db400d20217010d8082c029a0019000a823d400b6148b080f82184138a125f00998084c06da00618a70823e200b7020b010b8005411ee0211047a8006426da021b00a68019c00d20061009b802d400ea0089002d803cc1cba036d047c84e1c1f9500f3838581d241701005b81298082c042e0015047b8084411ea0019002d8086c00d2136d009b803d400ea0895022683e640be60ec1031e822ac0c2a0609047f80d7402260e5b0392803ca04a70075003084db400d20217010d8019c0422020b00a680064002a08f5047b80224026e00b502d682dbc04a61389044a809f41daa0133047e83dec1b01027d8385811d41fc10089809b8022416de0253044a811340be60f7d031d823fc0c2608ab0748809f41cb5) (ReplayFast.packedGroup 3 0x2b7803a826e4176a0ed501b880da406ba086f02ee821c40b6205b702d78216416520e8b042d80ace088e13be8158c21ac291609c5000a804dc00ea04e30159826e4176a0ed5015840ace10d604e30570820440f62085f04188388c291609c503f7853ac2a3203eb067583a8c056502b58435806fc038201b100d481fbc10c60865054982b842a320ceb076a80ace026602b1843780d741b4102ab8435820440f62085f041882184152202ab00df806c4035207ef043182194161a03e907fa40aae10d6068d054881d1c10be083104308005404ee0075078d821bc15460adf01558570406ba156305de84d3410ca022f043183c3409c613f48155c21ac10c2))
def a13 : List (Nat × Nat) := [(10,0x2220990308164082019), (12,0x2220f906a832013206102080e0050019), (45,0x14008003e41e00d506002a413207e03e01e00e004101f80d4060020), (48,0x8883e415009903881840aa04902080e0050019), (51,0xaa814807c83c41d20cc05402280b004f02480a0014008), (52,0x11107c83541800a804c81e00c204902080e0050019), (68,0x5f01f20f106a83401600a904c824410007d03801b00a803c01700a0032010), (121,0x2500e9060826408203501800a4032008), (122,0x3fc1f20f1076039c182070), (152,0x10007c83d01d00b805082640f0019), (161,0x2220f105802bc150088042012406a028012006402000c), (168,0x3c41d00b005782a414e08403e01c008203f), (257,0xff07e83e41e20e8061030414409903e01e00e0019), (261,0x1fc0b6054010407e028), (264,0x1980a803e81840ba028), (267,0x10007883b81d80b003801840a2049), (269,0xb003c41a20a804882000fa0610248104050019), (297,0x16007001fc0c20580278124082020), (318,0x5801c00ce05401fc0c20580248104050020), (319,0xe805c02a414409004400b8050010), (334,0x7f83e41e20de06b82f815e07e), (338,0x10007f83e41e20e806c03541840b805802880f0070), (339,0xbe03f010007d03d018409a035), (341,0x11107c83201820a804c82580e006102a8104050019), (344,0x8883e419e0cd06002c015009903801840aa05002080e0050019), (345,0x7f83f41f20f407402dc132078), (346,0x14007c8300150070030814409204101e00e0050020), (347,0xa003e41e20ec07403081800b00540288132070030810407803801a80a0032011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75701ae81d4c089e0747000a80cd404ee00750aae809bc11ee033f0a8381d3c16a9021383a9814fc11f208fd056f852dc1dfe058d03a180b6a003308f9000a809dc00ea001903a381a34042608ff01ae80b5c11fa0adf0117816340bce1325070581d040e8602688117c23f4154608f9034682a440e8e08d7041f8005404ee0075016d808bc045210a3047881d0409c602e18ab1823ca05b7035d047c82a440ea6044f03a38235c107e0015013b801d42aba02690697823dc0e8208f3029c8545c1e3a05e105ac40b5e06ba075303a38003413660335009b809dc00ea09c903ab808ac1c960e9105d385574067e08ab047b82d540a7202e707604084e11f20019054881d1c001a00150072809dc00ea021302c68160c05ae0363011582e841a5e08f3063483f6c20bd02d7846b820fc11fa0aa3056f844b41d76074f044a80b36138a024b801c8324204270753047c8235c107e02130101823f204270747047c8005404ee007501b1808ac17420d2f03a082ee411e500198030823e4001a09b30072804dc016a0075076a823f4003204470226822ac112a0eb105f882714130600390745823fc01c6087d007383e44270e00aa800cc23e4001a09b3009b801d41daa08fd056f819fc00c20015005a801b4042600190537829b415120a93043e81ff40016024b047f80b0606ba02ab808c82dda049708fd0125822540bd60d370213810a407860637086381ca426ed024b84d98260c26560e8b09f7802b4023608ab0028802141b450213847c8003413660137003a83b5411fa0adf033f80184107a08d7041f81f1c11aa00e5005a84e1c0b1a058300d7823fc1d76089504e28260c1cba132b001c82e0401560369006e8038c00020007017580b64137a00e70806822ac2626060b07a8835040dfe03b9072c406be001a09b3009b801d41daa08fd046b84df4107a081d03e4820fc0f8e08d5005a80d7425660e5b009982ddc112a0d47045582674138e09c306c0804741e0e10b701d583d0c0156000100038406c1f26101105fb84924203a014b851c8504a003308f90006826cc026e0075076a823f415be067f000a809dc0bae05dd0786823cc035e0019047f80d742566156301258535404ea0895011e83aaa003308fd056f819fc11ae083f0006826cc002a0137013b801d40b5e05b105948006406d207750aa84006611fa063f031b84f140cbe0545000c4018611f208d7041f8003413660015009b809dc00ea071d038581144260a12d902cd82a3404260ed5033f8538415be0d0507868177411ea071304798558c11fe0c9b02d782ca41f1213c5032f8006604e2022f05c140036026e00750a458271400320061092f81144028201690006820fc11ae101f047c8052c0b360a8d0a3583b5402660a75052f823f406e2035d092a823fa02d30451092f8522c138a08dd042281f541046091d05a48166c151a135f05c484504110609b106554050613760ed08006c522c0072006102288472c002a01750072801b400ea000d00df80704035211b5089b8096405560827047184e2c0fb202b508a58201c12260f450545828bc072a1683003580ef420660c21052e83a5c12a2040900a08169c02d102ab812c8166c151a146b05ca8341414f20987052e8176c18ae0e830824823ac271e082b01fd80fcc2835025983ed81e94151a0cce8006c522c0072006102288497c138a0015009b801b404ee0075000681eb40f5209fd0502828a40f8a103f03ed8406c0b360a8d002b801ac027607cd05e382b841e361049033f8556c1e1a05dd09b781f4413720bb50ab1832ac06d2107309558326c0b5e0b2905b44015e0f52103f080d828a400270003000484e0a001b000d03ec80ad40555000d8a45800e400c20451000c82714239600150072801b404ee007502cd82a34172e005700358004c001a00090a3582e5417b60a79053a8261c14ba0a5f006e8315c25de02df01758444c16e60f89033f81944159e155b02ee8195c19b60ad105758197c04e2026905608096411dd005780308006400a2005704a2825440096004901608280c11be08a9029c8184c21ad02c1822880ae413fe0a35051b8205c104a053903098462c0a5e052d01fc8129c262902b9822882e5c14160b49052e851aa056b0827047184e2c20350057802b8522c0072045104e28472c030a00e502cd82e5c056a099504cc8266c137209b1006e8315c299e11b5013f80bac28d60a79053a829742226067f03288556c19b60b1b096f40ad60b36148b001c8114424be09c508e580394026e0075076a804cc1956037101b480d74056a02b90a3582e54130e03f7006e84e4c05d60b68815cc166c08a2037701e683694272502b585468166c08a2148b04e28472c056200e900718261c170e146b087080dec255502b1822882e5c151a059b045c822a4102e08bb056f82d24193605dd0a35816bc165212ea8155c522c0072006102288497c138a11cb000a805d401ca01370036801d41e8a006b009d80aac1842138304fd80ddc2b8a14cf071c804fc01c6099904aa80b7c05d601650099832ac299a0371007482e540c6e114501fb80f24116a0d9503fa40aae29160039003a8005400da0f4500358018408a2125f04e2805d4026e093f04a88012c00920c230744805b414ba037b0a668050428d60d0f0204837d4124a08b5076a804cc07860613049780da427910061800c8522c138a11cb000a804dc00da007504308219c0f6215b903d7800e41e8a006b00288018410d602ab015a804ec10c602b104d482a24152601330655821640fde036901ae83a2c02360871042d8111c0c160439015b825140096094f098c821a40b0605390b3d40ade1842138304fd8571423b5013b80ba804ec02da095109c18571412b614ce8158c01d4026e148b04e28218400320867003081ebc0f6215b907a28005400da0039003580144055602b504358204410be08310711805d404ee0ae10158821942c6214cd015b81fbc29d604f701f5834141e36086e815bc21ac10be08310a4582714056d) (ReplayFast.packedGroup 2 0x11100848043c10fa05b70112809bc04d2074503a0819941b5215128112c235c26fa083d041f823540449022f83a9814fc136600e5005a8182c2a8e0eaf03a7822541922005d00794084e003208f5047c8235c26fa083d041f82354001a09b3009b801d406ba021304e483a44034e0ba7045580434045e02258112808dc046208f1090784b8a045f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8fd0551817a42259022f847c8006411ea053f05488113c0ea6083f046b81a34042608ff0152816340e8e000d04d980054026e0277003a8272406c60ba70094808bc1156) (ReplayFast.packedGroup 0 0x109c14fc11f208d7041f8113c0ea60a9103468084c11fe02a502c68160c045e))))
def a14 : List (Nat × Nat) := [(6,0x11107c832013206102080e0050019), (9,0x5540248064014009), (12,0x4441f20c804c81c00c20550240104070019), (43,0x458124032009), (48,0x4441f20c805482640e00610240104070019), (157,0x554088832013205802a814009a04900c805c014008), (160,0xa003000e206102080f0070020), (165,0x1980b4e0ba05102740b6022), (180,0x5001f20d405482640e006102a0104070028), (215,0x8884001f20ec06403001700a804c81fc0d00610240104070019), (265,0x8883e41aa0c806082640e00610240104070019), (274,0x1aa0c806082640fa06102e812007401e), (293,0x13405a01d00aa03c01c00d4052019), (300,0x1a00a904582200e0010), (341,0xa0030010007f02080e005e020), (344,0x8003e41e20b6054826411407e03e01c006c028), (346,0x15541e0070), (347,0x55404c8240114055028012406a0300100044014006), (348,0xf90788308152099049022810c028), (352,0xa003000fe06102080e005e020), (358,0x13405a01d00aa04101c00d4052019), (368,0x5801c00ce06401fc0c20580280120082020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66d00078005401ca006d013b8005c08a213050546834140bba0f0d00e080b64138a09830995800e427de00dd0071817b401d2031107c482da40cbe08b3045782e0c1f1a0b3c816cc538c043d001784d9804dc00ea0ed501738033c1f22066d000a8005c05b215590702820542a76021f03db8406c270609430ae2855a205b30075000a80b9c0cda0f9104d9804dc1daa00cf000b8003c034200e5005a801b4138a09830995800e427de00dd00568038c01da05ed016c80c441fd209bd04bf83e4410ea030f0459802ec017205b5045780c4e035211508188c14e415f9030f83dd8229c15be0b2f02ee8070414de0a93032b81fd40c86064709cd84c4c201a02f984a184762019f0adf0336811340bd60aa5085f83c1c0c6e0b69032f80f0c0bba0a6d0213810b4019e1376800bc2514001e09b3005a801b4049213ef0a9d8087c10e600170040852c41876088f00a9854da0493004904a78012c015a09830a9b8223a013b000d000c806bc13660137003a83b54001e0015005a801b41242092f047584e3c0fc2082b080d8027405f20937033a80c240532030b012484e0c1142030d84c18379c27dd0309847584e3c1056101b03f081f8c125e0175005a837c41ed2163104458242c211e0917054482b84215d024982268003413660137003a83b54125e0019004e80be4126e0675047584e3c1056101b03f081f8c10a601af049080b9c001e001500ff8061400da027701848222c061613830040852bc0236010f045c807241f1e060b0a9a83ecc079203b901e6817c4087a15b304948092402a6004b00fc801ac03a2150f013840c2e125e15c50a678255412b6080b0aad8242a0613044d0497819d411d2082b047581f8c10a609210544816dc1b0e136b02ee80704078603cd04d6829e414fe0add05708242c21d211ef064f8411205f309b3009b801d41daa0c070767824f411d208510415823ac0fc608530497806bc1242000f000a802d404ee035d0959804cc16ee08a104d582674134609c704e183604023a011902268533c279a029904458411404860221059d809d404de05f102f2807040d160b1d059740276001a09b3009b801d41daa082b047581f8c10a6092f022882d240b36009d049b80d7425660e5b05bb8228411720119052d80bae259e088a804ec003413660137003a83b54125e059b0415823ac10a607e305a481144271e101b03f080064035e092101738003c002a01750072801b40cea022f01e480f0c0a72150f0494853f4013a02eb045080be416d2063f05db82c3c20620a9d017ec1c1c273102f982cd82a340cea02f3022882d241ade0b2302f88326c23ce0a7f0570843a41d2d02f3856c816bc0bb902eb82cd81144138a139f001c84fbc01ba004d038c82da41171022f8497819d4151a059b0228823ac10a6136b06e3807241142092900e9c013427dd01af8173826cc026e0075076a814fc035e01d301178214c11d60937033a80bac08a2059b054680a9205d70675029f8003c13660137005a80bac05320f9500e4822841d16098309958222c015a13750544816dc1f8902eb847584e3c1056101b03f081f8c0a7e0b81079882284117202e982f98350205cf000f04d9804dc016a007501b481c741f09022f82f48074c0cfe01af029f8003c136600b5003a85384045e02e706a080ba405e6029907ca81edc1c0a02ea8179c26cc014e14c904c380bbe154a0f9a8175c14fc0cfe05e906a0853841f2a0f9103dc820542a76021f044784a5410e6101b0730852c205d3053f033f817a41a8214e10ae283ff4015a029907ca83e441acd02e7845181f9c105a07e50811834a41f2a101b061180b6e05320ffc8117c074c29c205e9033f806bc0a7e000f04d980054026e00b50036801d41306132b05c0802b405320ee7016d820b4117607e508118021c01da101b011740b96006a1382816dc074c0cfe053f02f485384001e00b504d982e040532063701e580f1c1dce064107ca80a34130600ad009b801d426560adf076a8005403fe01a10072801b41f22060d03048181c03ee083704548205c116607bd03dd821d402360081005d802e40426138d080d8543c18421383001a80b6c14de0f0d08a8822ba05b709fb0303820dc1152021309c681ef4102e05e9056f819fc1fee0657062d822b40cc20ca704ad804f424f6136e8109c157c154e147680fbc25fc00ea132b04c18271413660ed50745804440212008700768039c10f207b30442801ac27de00e1001a800c4201e10110178808fc13ee01f680e9c06bc0a7e09b3009b801d41daa000f000a802d400da027703ec80ad4125e093102f4819b403a6036906a0822d40426098309958016c05af00ad0043803b4045f1383001a801aa042702b503ec81f6c113a0f7b07ca80a641ff501d384d983b54125e05e9072e85354113a0ff707cd83dc422960907053c84712035f09b3009b801d41daa0015013b80d7425660e5b009982ddc135609c704e18047c023a011900d78212c11c608490470838ec125e089d045a8221c127a0d2907cd83dc4279a10330536829a41d5203fd020c806fc06fe080680d7c0464023e035d000a809dc00ea0061033f82b7c0bd20ff7032883e34035e05530134806fc038201b108a78355c2a3207fe80d7c0d240ef2026e8030c214c0fc6088b0475820ac114208b90544811341e7e0f9b07cc8282c14d20a63020e80ff41a6900198006826cc026e0075041f8235c11f20061000c823d404260ed5047e819fc15be01d3047f80d7425660e5b05bb85354112a08ab008c811341f360f99043e806bc14da0a63020e82c74270e05dc80e9c006411ea000d04d9804dc00ea0213076a823f40bd208f9033f814fc03a60f91043e808bc06d20e5d07db822541156044d0863408be0a7e0d4107ca822ac1d16089480e9c23e4001a09b3009b801d404260ed5047e82b7c0cfe0019047a814fc00c208d7041f80394016a138702c68160c1d761479044a826ac29aa0983099582e0406d200ab002e83b7c03a50213800c8084c11e9) (ReplayFast.packedGroup 3 0x30f83ec81f6c001e0b8107fe82274019f0d290611400ee013a066d000680064035e02e704d9804dc00ea0ed5000780054016a006d000b80a640b36058d02c183ff41b020b810053804cc1956098701ae8033c089a05eb0552834a415f213070213844b4282a03c3001d80ecc073a07c50504848941a82006b002684622019f066d04d9854742b320893041a85504299214f70a46832cc0c1613af059084c3a002f01af0173826cc026e0075076a8003c01ca00b507c88033c002e08990441827141306132b074584504023604470305852e416d203b9095e810f4087200e1004281c1c0159001784d9804dc00ea0ed501738033c15be))
def a15 : List (Nat × Nat) := [(11,0x4441fe0fd07c83c41d00c004c81c00c204902080e0052019), (12,0x2220f906402640e00610240104070019), (29,0x8883fc1f20f106403001320700308104070019), (48,0x3f01f20f106a82f817809903e00d806802e), (78,0x4441f80f906403001320700308104070019), (103,0x55407e83e416a09904500d0014004), (215,0x8883e41aa0c004c81c00c204902080e0052019), (233,0x23005802b815406e0350148080032008), (251,0x2ac14009a04601e80d606002d015c07803b01900c205802080e006e035014809c032008), (265,0xff07e83e41cc0d5061028813a07c), (279,0x8c03fc1f80f906c02a413207c03c01c00b00550148080032008), (292,0x4a02000f907402d015009903c00e006002900c805c010007), (363,0x2aa04a02300a802c00fc07003701a80c00520240100064014008), (364,0x4441e20e805a02a41320780380184082034), (365,0x9403a415004901c00c0052005), (370,0xaa803500c8054014006), (371,0x4441f20c004c81e40c204902080e0052019), (372,0x10007f83e41b00d505b82d4132078), (373,0xfc07402e016e0a905202200f802e), (375,0x3f41f20d505a8290132034), (377,0x4001fe0f107583a0160070), (380,0x12005502801240600240100050022005), (382,0x7902e816c0b30548264052019), (388,0x4442000fc06402a00fc07c03801a00c205502480e0052008), (389,0x8884001f80e804c81f00e00550248064010005), (390,0x12808c02a00b005501c00d40600290100064010007), (391,0xaa812807e83e41e00a804c81c00d004901c00c0052019), (392,0x8003fc1f20f4074035c132078), (393,0xa703380dc06102b813c09200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47d01de80edc079203e501ef84c2c0c6e121b03a7803840e4a09bd0073810fc114e08370184c35e4205d0153803a809dc00760747000a836fc0d1a00e5007b81cb4001a098308fe8006403fe009d03a98113c14fa0f0d00a98243c2ac6024504918246c04db053900c04054e00ea0015013b80d8c007607470134829f414f6120900068006403fe068d004e83c340462023703a1836fc01ee09c5009b826cc174e012903858003c016a0b8101448260c015a072d03a98113c01ca053f06cb8324401c2003504de8039c02a60837042183e742b3a0c6e80a9c1a340bba044f03a9814fc0c720acb031b8178c0bde0f0d04be81d1c002a0175013b801d4054a0b1d05608355c15a604d3039d8123402da12c3039e8254c2ac607cf0ab9403de013a003b03a98113c0e8e0019000a809dc00ea00f7053e829bc154604750550822842ab2089d0449820d41e360f0d044c8225c0a7e02a50ab3403de013a000d001d81c2c089e0747000c826cc002a0137013b801d402a6089d070281ee4102a154103db8087c1522068d080d806fc040609c901b183c6c1b7e00f705d383aa41132023704be82f94113a068d0548820d411260753022780f2407be02a50a438043411450203844e81a3415220835044981d4c0e8e0015013b801d411420203056f8228c1e1a157e80a9c027400760753022781d1c00320015013b801d403c2015301de80f2408ee03e9023c82e640c6e063907ca8179404da092f04758202c1242136b0973806fc126e035d0ab184d34248d026d801d8113c0ea6009d031b81d3c1f2a000d038581d1c00320015019a809dc00ea01f9013681d04037e07fb0a98409b60c6e05e5031c83c6c11ba140909b584b9c124604e30115c558c121d01f980fc8201a02a7009d001d8113c0e8e000d000c8003c13660137013b801d402a609c901b182e9c025201ff0aef82e3c0d1a0931042581f6c11c608490470838ec034e010d049e808ac104e00f9053082ef41416074100df83ad42295022b847184e2c0fb6084b07cd84c1c123a0f1b00df847d4161a136e80ffc1c2c15220a8f0661807e620aa007280a9c07840ea6044f03a38005403fe006d013b801d4125e07e303f08214c105608e9047582a440d1a138f0aef83e54203609210185841142706039f059d82984085605e5039282a54273204550a9a824dc1252035d00258054c2aba024700358074603a201f880f0c1d4c089e0757034183d040bd6063f01e480f0c084e0b0f053c829b40e4a0f070aef810c426ed009d8006800ec0e16044f03a380064001e09b3000a805d4026e00b5003a80a6401e612d7097a83ff4014e0d81057782684130e0703004e82a841f36130700f0809b40f560a2904af8259c12d2096103e181f640fa615db02c68160c0b5a0a9107b481f2c15c203090612808ac0fc20f07075d834a4190612c301ef80d7417ca14ea8115c4c1c066a0277003a80d8c1e36022b06d3806fc084e03bd0a7540c26154203e50aef8463c025207e101b1804d203c3000d000c8003c016a003b0385826cc053200a704c38113c01e60075057781c0c013a0aa1098383e6c1b020ffd00ba8005425ea12d7009b809dc056a101b02d682a44207e01e1018d8577c0252013501b180d7420460457022c82fbc1ed20309092c82b7c0bd611f2818dc113c15421307080d83e6c0e8e007501de80f9407d203df05cc8109c0bd6027300df80c6c11ba0f1b047540c6e271e0f1b08cf409ce26fe07fb08d04078615420703005a826cc01e6044f000a804dc00da007504a780204010e006b00228109c085606270392807842bbe03b701f2810e42719026d801d801d4016a000d000c8003c0e16029904d9803cc15de0703004e82a84014e098706c083ff4089e001500ba804dc00da13830a4b80204010e095300358059c008a01bf0213810ac1986062d031381c9403c215df01db80fa4087207f480f0c2a84084e05eb021584c1c02520a95009a84da406c612fc804ec26cc1ffa044f0a64853c41c0a08150aa081edc2afa0d8b080d8226c2be61382801dc00340032000f04d9804dc016a0075004e800ec03c20299013680b9c04e60983072e82e042c5e059b0860409ce13660137005a822741146059b013940b9e1fca0d288136c0a64035e000f04d9804dc00ea026d09828166c064d026d84d9804dc016a0ffd06c0809b4258501e1801d80274001a001900d780b9c13660137003a83b54001e001500ba80784016a006d013b80c6c089a05eb05528504406520983072e84acc273e00ad01b8843040fce08570491823bc105a07e50811818dc15be003909f78406c0792053901e681944129e150f049583e3427060271009f8449a06531411009b801d41daa0277069480c94064f091d03ed81f64056a10c10611804cc2b8a09a30a6740c96154a044d057c850440bd6067f056f8195c0c6e063f032882bac07860f8d00908109c14da0d0502ee8070415a20acb05de82b0406ba08ee818dc00ec013a000d000c806bc001e09b3000a804dc04ee0075018d82274114608990a9d8087c0cfe035d00df82ddc17e60d550a7f82a24235e0af10abf40c6e0076009d000680064035e02e70007826cc002a00e5009b801b400ea09c504c183974265612b301b8824c40fce08570491823bc105a07e50811800e427de101b006e8038c0bda00e9045d854d41dce092b01e480f340096150f09c1804ec299e090d04aa853aa0077009d000680064035e02e704d9804dc00ea0ed500078005401ca006d001d82474063603238026822740643031f001c8098a009b08e30425819b4089a05eb085f80c440c6e13bf03018181c124a03c3045a83d4c009a13ef009040c7e113a09c504c184cac007213ef05ef8038c0bda00e909df822d20637003b015a81f6411c6084b000680064035e091d004e819b413660137003a83b54001e001500ba802d400da029907b4858c4120e0913057180c3c0e3e058902ca832cc1d76089d04c184cac27de00af0384803b41cfa0b208187c0ad4061d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9308073c00ec01ee09c5009b800341366007501b182e9c0252001900ff80274089e068d007381d04037e01b102eb82eac15c2047d01f481ffa01cf003b0346803dc138a01370006826cc00ea036305d3804a401ca072d04c1847f4003201ff0385802d4001e00ad0381825fc013a0753022781d1c002a027706df809a41d52097d03a1808dc02a6) (ReplayFast.packedGroup 1 0xe7800a80394026e0277003a80d8c03fe11fd05d38039c109607db04138238c11c20e3b048e807e4127a053f01f482c3423ea0dbf0134825f401f209bd0086803842416))))
def a16 : List (Nat × Nat) := [(29,0x2220f906403001320700308104070019), (38,0x11807f83f41f20f007402d413207c03c01c00b00550148080032008), (78,0x2220f907483201320700308104070019), (115,0x4441f20e807003201820b805a02a013207d038018409204101e00e006a0300148090044019), (123,0x2220f906402640e006102080e0068019), (232,0x2ac0d602f01740b005702a811802c015), (240,0x1fa0f907403041780b504c8104068019), (252,0xf006402a013209003e81c00c204902080e0052019), (257,0x11107c83a01820b404c81f00e00610280104068019), (277,0x5801c00d406701fc0c205802a0140082020), (310,0x10007f83e41e20e806b82e016009903c01c00ac054), (313,0x2aa828813c09c0480108044010), (371,0x4a01fa0f905a826410a06801800a4032008), (388,0x169c1840b605102780b404201d00d804401e), (391,0x12807e83e41e00a804c81c00d004901c00c0052019), (399,0x14009a04601fe0fd07c83c01d00c005c02d00f007002c01540820380148080032008), (400,0xa004d023011107f83f41f20f0074030016809903c01c00b005502080e006a0300148080032008), (401,0x50026811808883fc1fa0f907803a018009903e01e00e005802a81040700300148080032008), (402,0xb003f81fa0f907883a016a09903e01e00e00610248104068019), (404,0x4441fc0fd07c83a01a80c005a82640f0070030812408203801a00c0032008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2390135849c4026e021b05bb826c413520175018e8095c067a0103019f82fa40669033f842782c1c0b420f768081c409c0206088c819ec13bc09ee090d019cc558c12010335800c80c7401ca0175000a800340076019504ca826a4137209b1009b801d404360b7700a18522c239611fd013b80b540eee0269012b82714065a00dd002e808c4052207390938809641a42033504108558c1059033589388522c1c3a03c705c485a240b420a0b05e88480402cd02d580728522c239600190006800ec032a099508fe826e40286127104d8826a4066a02d5016e83dd40667084f03ef820a411ce092d040485224111102dd893880a4407d6113908e88241c11b20841040f83dac10fd02d5809b8006400ea003b00068065404360b7704cd8522c002a0277013480b54125a084b04718212411c20e3b016e824f401fd02d5800c80394001a003b00ca82654137201430a458472c23fa0075000a809dc04d202310148809ac24e20137010d82ddc136209a900ba80c7404ae130d01998558c068a011f072082224121202d5048a40cce126a090d07bb84e142ab50257811880a44291602570444821fc1eee0ae1027b84e1419e50257811880a4424e205b702338390c052602570199828ac229a090107428243a06671083083080b5609c60d208149c288c13fa0a2508dd40a4624e211cb0a45820240ffe08030b1083a14006a12ee812bc08e40462148b07218095c15c21521027b828bc0b420bd1048f84fec20e9025781188472c2916090907ff81f2c103e123d083085884203613b3002e83084029f014f00b64050e137209a904cc826540076148b000c80034002a033500ba809dc00ea086d0711820c410be07b10408856e40f5e086b067581fbc1e8a0b0d00a184aec1286146109c182194029e156300b3821c4270a05b707c885484046f086f07ba8218a043709b904d482664132a148b000a809dc00ea0747092f802441062085f03d88204419d607ef01f482c341b2a0e1d08b38050c10c6021b0432827ec1456134d04378558c0732140b055185704070a1257062e40656291609c5000a80cd4026e0277000c801d40266013503a38497c27da02690754809ac12fa025700ca81d5c05ba02370147c419c06650195800c80c74002a009100ca81d0c1522125f042f820c427da148b043782a8c15be065509108194401fa031909c284724068a0ad10ae0846c40b6208590647845b4045a140a812bc0064063a00150a458271400ea01370099804d40122027703a3809ac032a026903a182a441d5213ed092f8472c01ca09ad04d0803f4270a0f0d04328558c2b8211b1042c845b4046e097504378037415460fbe80cac4fb424be148b0344819f410de15c10081c0d141c8100fd85e880c5410de02e30a6e400ee291609c5000c80034002a0175009b80c7404ee02c7003a826ec06da0141009a81d1c24be13ed03a68056c10ba07b10417856e40f5e028f018a80c5c1ee601bd07a28059c02ca09d9016a8277413ce0ea901358372c032a0c4f03a2825f4068e01ef012b40066020600fd0a4540036002a0137013b80b1c00ea000d04d98006406da003b00a083b541cba0b7704d582694133a00e7047e8351c112a10b70226817ac052201c300e2806dc035600f7063f823c411e6038105178548c072e03bd075c40a4611fa05eb014881dc40cfe0adf07ef40a4611fa05eb02268235c107e02bd07b780afc052614110134809ac1f1a0347047f84f64157a14768073c02d4058e029107da806f40e2e02bc801dc006406da000d04d981c2c0e9a003b004ec06f40655003b801d8113c0e8e001901b680034136600150072804dc04ee02c7003a8089404d200e703a1823f415460683004e83de414e60f65077f81d3c0bd608f5012582252013b0aa303a6826cc134a09c5004e80af2044b01c300db806ac01ee0c7f0478823cc151e12068073c006406da01370006826cc00ea09c905d3827ac0e9a075303a38005404ee02c706df809a4177e0f15015f825f4052608f501a3814fc044a08ff0084819e4195a08aa801dc00640e9a0753000681c2c089e074701b6826cc002a0335009b809dc058e007501e480fa408f200f70134809ac0656003b047e82724177e09eb078a82e9c052608f504be818dc044a074f05a2400ee016a003b007340cae016a02c7018dc0a441fd60fb48073c0fa408e603bd022781ff4112a000b02f583e1c01cd00f780e1806f40ff900e78385826cc1f6a00a7004ec2254052601e0801dc11e407d203c903a981c2c089e09b30072802d4138a0983039683ed40ffa000b0079818dc296e074f0125823d20033000d04d98005401ca00b5013b801d40032000f001d81d1c089e070b03a98027401ee09c504c181cb4015a0703007380c6c1522068d019580edc0792046f031b818e40e9e0ae5064880384006a0039039280ce4264a0adf07908179c03820f0d046e82114121e0d99019dc558c1245033983f18214c105608e904758411421be10bd09458021c087d032b834682a440e1609b3005a8003c130600ad04e281d4c089e0747000a804dc04ee0075019581f84105608eb09c78406c0672047d053e82eac0bba0f0d00e08245c2ac6093702db8222c00fe0081045c84e0c2a06030b049040ce6136601290235804d406ba0937064a8115c066f08b90198c01fc1115032b834682a440e5a09c50227826cc01ca0137003a82a8c15be0ec707bc8177406ba032b03a783244007205e90197c498c17dd032b855181d4c089e063f08f18371415d6066303aa80c9e152e12f2818dc039c001a003b0385826cc016a00190007803dc130600ad039682714013a075303a38005401ca01370036801d40fb607d9015a824bc0d0601ff01e4814fc02a6091d05478330c27de0249082a80ada03ff068303a98113c296e0637048e81d3c17bd0153834182a8c089e09b3076383de421820c95022b80436116a007f04434039e001a003b0385826cc016a00190007803dc130600ad04bf81cb4138a009d022781d1c01cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b5022284d7c1ea2146901f8810e41b6615b105f38297c1a8502d5815a81f640fb6092d0a45800d401aa0c23018c8297401d61469045a40a461c76093d015a81f6411c20849047181f6c109609c500c280394026e0019003a8038401c602df0022800d40062091d061184f342766134508978241a04af02b503ec81f6c291609c508e580064137a01090071822d4006a14e50a34408e601c200dd04de800c427990103809b8006400ea003b00068065404360b7704ca8522c138a11cb000a8039404ee02d503bb809a404d6032d04be8316401c209bd00818212c11c608e1071d824f401f10103800c80394001a003b00ca82654137201430a458472c23fa0075000a809dc05aa07770134808c40522) (ReplayFast.packedGroup 0 0xb56003202d500358014401d2))))
def a17 : List (Nat × Nat) := [(6,0x8883e41900990308104070019), (12,0x4c8104072019), (29,0x8883201320710308104050019), (78,0x4441e00a804001c40c204901c00c0052019), (115,0x888264100071036018409203801800a4048019), (123,0xc804801c40c2051), (126,0x5e01f00f107603701820a804001e40d005801c00d4050019), (129,0x44419009904001f40c20500248104050019), (134,0x1e00b605701c0052027), (161,0x4441900a804c81840a004902080c4050019), (167,0x14806401600a004f0248110010007), (169,0xa003f41f20f007003041600a004c81c008203c01c00a404e020), (202,0x8883e013208003801840a004902080c0050019), (255,0x4d01fa0f907803a01b00c105a02640e004101e00e0048019), (269,0x88830413208003801840a004902080c4050019), (274,0x64030414009903881840a2048), (283,0xbe03f01980a803c818406a028), (284,0x37704d01840b405101d00b404201f80f0070035012008803c019), (299,0x13407802bc15209904401c008203f01d80a0048019), (327,0x17c07e02a010007d03a01b00b403f01e00a003c01c), (328,0x8883c01800b4054826412208804001e40e00610280104074035019009003c019), (329,0x1dc0be058022c10c02e), (362,0x5e02300f807803201840b005782a4144099049024411408804001e40e0058024810407e0330140080032008), (366,0x9a03e01c20b005482640fa07002a013007002e0140090032010), (397,0xb804a01e00a804001c40a004901c00c0052019), (403,0x3f81f60f2077836817e07a), (405,0x4441e00a804001c40a004901c00c0052019), (407,0x3501820bf03f0150052027), (408,0x1f80ae03e00dc052027), (409,0x7c038413208803c01c005c010), (411,0x1f80b605701f0052027), (412,0x5801c00ce06601fc0c20580280130082020), (413,0x5801fc0e006a01840b0054028013c082020), (414,0xb003f81e20e006882440c20580280130082020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b10408833ac0fde0863043280e1c161a11468081c497c01220831042f81ec4102207ef043180fa429d100dd876a804cc06d2035d0436824b412660935048a82a3419a90003801d8522c138a11cb000c80034002a01750072804dc00da0075000180dc406c6036901ae81f7c105208e709f6821b4125a10350499824d4151a0adf064d800c4280a0f91045b801761112005184d883a2a006307dd03ef820a411ce1391080d83d1412660adf0427816840b22016700b2832cc0062006b04a884e0c2b8a013d009f803741212091f02ff800e60ab60b828018c20a411ce1391080d824cc206a07df03ee800d400720c23048f829741aca0009853d8318a0007003b0a4580064001a001500c2805d401ca0137018e809dc00ea019504ca82664133609a904dc826c404360b7700a1849c402060257000180144008a0035002e800e4006202df0134809ac0012035900848202c0fda12ef052e851a40fea01150089820340b6e0f91082c816140b22035081acc472c2916001905018237411ce126d006a80f3c062a138501a9c054417290109813583aa404d212710a45804240696044507a8851a407e21137053a829a414ba0b95020b85054222605c502e38158427e9010980898042406a60b0701ab82b7c1f22133b042a81f9411da034d048c8053c202103578603823a410a203558767824f4279903538089804540b42058502c880594069a05b7082c80d3c06a2092109d98444a06a3066f084940d3e14aa0a5706a840d36124613b3096140d2e04d608b9040b822dc0f7a08b1041b80cfc0b420dd100b38059403de13b304598282c094a034181d684852067f0adf099d83e44115e00eb8ab1822ea01c308b7018a80c64270a034507c8822ea001312710a4582714239608890409821ec0f6a0009007080c540632138500758501410e902df893880b7c07d612bb0282808cc282a11130695820cc10f614de816fc49c41016136f03f581fec0fe207f903f68200c25de0adf034382974268a12f106f7851a40ffe0c25040081fd426a601090aed4014604ae0103000c800340076019500a1804dc00ea021b05bb826c4137209a904ca8522c138a11cb000a80394063a0277006e8038c0012005103b9808cc1012080b034382b7c24e2148b016f8200c0aa60651053a851a40fea0113007582034062e02e389c283e420467127101f584aec0a0a0b7308ac832241ab20a7701bf841cc28d2126a8074c288416e607a48028c01d400320277018e80054001a003b00ca826a4137209b1009b8086c16ee014300818095c291609c508e58265401ca00dd0004849c404d2005105118288413fa0a05051281f7c0f4a07e308e88451c229a10eb016f80b8c078e03bd01e481f34210607bd03ea83284268e156301f883e441a650051800a801d404ee0ea9013480064063a000d001d80654135209b904d8804dc04360b7700a18040c04ae148b04e28472c132a00e5006e8002401c609bd04c08000c24e2006d002882fd4109e07dd0472820a411ce080909c8824cc1d9e101b056f824f41e8a13cd0035808cc045a00e904848247c116e04f70742811142d1210e28028c005400ea02770754809a40032031d0006800ec032a09a904dc826c4026e021b05bb8050c020602570a458271423960995007280374001200e304de8260400061271016f80b8c01aa005104078290c14820a3d04ff8281c14660a37040d8208c0fd2082b0606848640ac20adf060282fec0a4a13e105ff80f240a660c1506ca8427c18220c0b066384d1c26760820806ac0b7c11ba08eb02b084eea00a30015003a809dc1d520019018e80654135209b904d8804dc04360b770a458271423960995007280374001200e304de82604000612710036803540f4607f903f68576c17f2137f07a2801ac00a200e903fa81114280a0f510a3480fc41b6605910534834d201ab148b016f8005400ea02770754809a4137a0981093880354180e08530474824841d9e093d09e6808cc121604f7051783a14066b0f57050540356291602df000a809dc00ea026b093880c7401aa033f02d083744068a033502db8248a067f140507c880cf625a608b0819ac03ac068a08b1049183d4420f2105906b64035600ea0015013b809a41f1a148b017180b7c04d61271018e803540cde02d5019a816840ba60dd1007584e04068a0857045d83874088a0f5101f880edc0871033587c682b7c24e20015013b801d4160e05db05c480cf4078e03cf01e084d8424260ec309f0832840a52040b05158590407ea039909d480e14081e0a470641831c4156e050f091540b5624e205c502e582c1c1c3a029181e382e2201ab0adf0a4580b8c24e212970910829d4153e0aa70a348035416320a47032580a44160e05dd05e184aac2c820b1c8148c16841bb20dd10075820da047b05c70a4c40356070a03dd07084002624e2148b04448222c10660813043d81ed40fe202df017182b7c110600090134809ac1f1a023d033783234252e0aa7006a408f60f6a087b040982224111a0cdd01a2821d4066a12b6806ac2b7c0f6a087b0409820cc20b20c9b03218191416020cb306ec811a407ba164106538354a00130adf0343835fc0aa60a7b09104000e026e0019003a8065404360b7704d8826e4135209950a458271423960015007280c7400da027704b68258c12c209790088825f4023a026b013a808f405aa098103938035400d600dd00018002413f202910989821e4201900d589388522c006a00d50148822241026087b03da821d4062a0335822284e1426bd02d588e58522c01c200e3001a800e40522088904458220c102607b503f882b7c0d0e053b01f58141428190291893880a4425de032d03fa40a462576050508898334425850257800c800340076019504dc8050c24e20137003a8086c16ee09a904ca8522c138a11cb000a80394063a006d049681f6c0fb202b508a48201c04ae02d5007180a44006a01110611822d4065b0a5d0a3440b560fb207db015a83d1411c60827042580b541259) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x150b046d4086e0fd20813040f82084070e114680a1c295414ae07ed0419833a41085011580e0806fc036201a9003a80064026e148b04e28040c01ba01090938809641362011303ff8453c23720fff043f81f2c078e101b0a3085a2423090113803a80064026e148b04e28040c01ba0109093880964136209a9000a80c740226080909b781fac0ff2080103f880da41d2611af02dc82ddc127a05a107678467417a20dd106038200c19a20e850406831ac023e0cf9095180e34168e0b748089c49c429160d95089c8451c078e03bd01ee8044c1102091501bf82e2406d212a702d084674121d011388a3828bc1b2a007501c084534212e0889052e8392406d204090441816842339010984d4820c410be) (ReplayFast.packedGroup 0 0x95e11b2))))
def a18 : List (Nat × Nat) := [(1,0x11106402640c20500248104050019), (4,0x4001fa0fa076035411a07c), (24,0x52026811808003fc1f00f107483981900b405482640f807802c014009203c01c00d4040019), (28,0x4001fa0fa07a035419a07c), (40,0x50018004101b80d405e020), (46,0x14007c030015c07802080dc06a020), (106,0x30c13207c03c81d40ba035), (110,0x14007c0340180070030813808203c01c00c0050020), (112,0x5e01fa0f807882d815e08003a01c00be05801f80e006c028), (116,0x1e20e104c822c110010), (117,0x5801fc0e005b01840b0050027810406c020), (129,0x3041320700308130050010), (132,0xf1054026409c04c02080c4050010), (137,0x11107c03c41a00cd0610288132092038018409c04c02080a0032010), (138,0x2220f8078830814409904901c00c20510248104050019), (161,0x1e20b0051813805c010), (269,0x7882c0126088027013005c010), (281,0x7883841600af054826412207002080fc050010), (286,0x1e20ef06882c015e0a9052023c110028), (299,0x78830c15e0910440138098010), (328,0x74030815e0a905102841320920450220050019), (362,0x2020f107783081600af054826412409104500a0032010), (369,0x3fc1fa0f105781c00d2028), (406,0x2dc15e0a904c822010a028), (410,0x3401840af051024812208c0450220108010), (414,0x1fc0d405b015008203f), (415,0x5801fa0f1074038016c0af04881c00c2058028010406c020), (416,0x6b831815e0a904c8244110087), (421,0x5e02c014807c03c41c00c806102d815e0a904c824411008003e01c00c205802a014009204101b00d4040008), (422,0xfe054826412208803f015008a004), (423,0x7f83b81600af051810407e037), (424,0x3fc1fa0f107703981c80de06102f814407e), (425,0xf107402e01600af054822010807c038010407e028), (426,0x76a06102880b404201d008803c01c), (427,0x7e030814407c02d00e803c01c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88907db80204023608b709c180d8406be14cf0162c154c123d0135800c80034007600dd05fa83b3c127a0829047384e44203608e5042681f74109e00030007826cc002a0175009b802d404ee007503a381c2c0e9a0269013581d0c29960299009a824d4052e00ad04ce8261413060ba709c18227c0252097d04a282a84058a088900878042c116e00f901b0824ca058b0935033e81d141522074d02db855840e460fc3012285492052f0935033e81d141522074d04148239c2722101b03ef81f740e0601ef061080204010e0889045b809142ac10135801d8000c003200b500ba800541366000f0006803740fba0829047384e442036070b0a6580a641522074d03a3804dc04ee007503ac8558c122a0135048484ffc022a0932809ac2a44235e04e3081384c9421de013480f7c2a44126a067d00f780914116e007f04448095e0b6e045707e14091611ce084f030f818840c320d8f049383c3404630245048a407be126a067d0ab08222400fe08b7022183af203af0ffd0aaa403760006000f04d980064001a001500ba804dc063a00b5013b801d406d2029509a784a3c062e016704ec827cc13ba00dd03a381c2c0e9e073b03a8809a404d60dbd07fe8360415de01d700f782e9c01de0345018180c14060e132f011880bb201bb09dd04f98276406d209b3000a804dc016a0277000c801d41cba0ed5009984d5429b2099d06c0803bc2c5e0719038d809a404d601d700f780d1405da03070181400ee000609b3000c80034002a0137018e809dc058e0075047d80da4007613d303a681dc4062e01410ac684d5404d6077d04d2823f4068a073503b680b1411fe137106e9400ee0032000d047d80da411ae083f0001826cc002a0137018e809dc00ea003b03fe8037411fe02e102db8534406ca0747033e809a404d6074303a28095c2ac20667047982bac0ea20eb7018b823dc052e061d06c7846c206cb02e1006e823fc0006003b03fe8002c0032000d047d80da411ae083f04d980054026e0277003a83974176a0ed5044a826ac11fa031907c8831941dad02e1806e823fc0006003b03fe8002c0032000d047d80da4107a08d7041f81f1c11aa09b3000a80614026e00b5013b801d410fa02e1072e82ed41daa135505f983edc2a12089504d582674134609c7047e8046c022e08ab056f819bc06320ed7005680a5c0102035b01af83884256208f5047980d840aae08f109a9847e42021036181ad819bc15be0f6507e7833ec0c3e0b2f0a808374a06bf066f056f809a404d60f8d082c83d941f9e0cfb085340d6e0cde0adf0679817740b620fcf07c6815d404d10319833782b7c260a0a8d064d8445a05c3087d006e823fc0006003b03fe8002c0032000d047d80da413660015009b80c7404ee007503a381c2c1522067d013481d0c04ae08f3075b8007c11ee02e109b880c64052e0b2f02ee80d6615c2050a818cc26cc026e00b506c082bbc01760ba68170c1c2c10fa09b30065802d4003202df00948043c1156044301d781884087207030a5240b7e026e00cb07a74095e15220fdb012b823c201bb0003001d81ff4001600190006823ec06d209b3000a804dc016a0075006e821f402320b77009a81d1c0e160a9104e483604237a08fd014b823cc022b0adf034483c3201bb0003001d81ff4001600190006823ec06d209b3000a804dc063a00b5013b801d41512011503a381c2c04d2156303a1823cc04ae08f10570846bc09c60c65006e83ef204af007501b4809a40462145d047e823d415be14d5034483c340ca20c650a694045615120003001d81ff4001600190006823ec06d2081d03e48235c107e09b3000a804dc063a00b5013b801d41cba0bb5076a84d541cb6089504d58267411fa0119008f822ac022a023501358558c068a08f3018c8137c09c60f9709b1823c41d9a145d0127c0e9411e90235856f8267413560a8904d9800640aea06870b17839ec0ca2076f0573817ec19750115856f82a2411f609b3006e835f418ca162e806ec2a2411f6036901358558c068a08f3018b816e4052e05da801dc0064001a08fb01b48000c13660015009b80c74016a0277003a82a4c01ba003b000581b6c0db21403036e82ed426aa08fd06c082b7c0dbe0cf3047f804642ac6087d099d823ca00770075000c809dc063a0137000a8000c001a08fb006e80da41366003b043e808d411fe011503a380fa4049e0268808ac23ec06d20ed50099826ac0229024f8633836541a5608f1011880452046b00190006823ec06d20015009b809dc00ea011905bb81d1c18d202e0808ac23f415be0a930633823ec103a07c9046b820fc19e60cd50337831940bb20de109fa80c5426e20f8d07cb809a4225a065705be84aec0ab2115d08ac80df4216d00dd854980da411ae083f04d9813bc0a0a04f70479809a411e215630118808a4046a08ff047e823d40cde0adf0a6a8318c0ca20ae70a69817e4193a029702ee400ee0032000d047d80da4000609b3000a804dc063a0277003a800ec09de0505027b823cc04d2026b04788558c198e024f0118823fc11ee08fd02db83e4429a2066f0332831940c460316801dc2a4c18ce00190006823ec06d2081d03e48235c107e000304d980054026e0277003a8387407d203eb01f180f741cba0ed5009984d541d520895047e8271c19c2128c8001c0064001a0015009b80c7404ee00750a458472c138a003b0001823ec10c208f901b4849bc151a013305bb82ed4136207fd043e808cc01ba05070277813dc04d2026b0479823c42ac60cc70127808c411fe08f7047e816dc08ce0f9106e981684242100dd843e81ff410c208f905468407c11f6081d03e48235c107e148b070e80f1c290a0b8909e18168411fe0bd10668823f20007003b0a45827140032000d009b801d4000601c100d8806a4037e0103006e80454109607db04138238c10d6114904038452c12260b49071e4045600ea0019009b8522c138a01c100d4806c4037e0103006e826c41352010909388050c04360115043d8095c0ff5) (ReplayFast.packedGroup 2 0x135072e83b5402660b77044f824cc134a099d04e38270c15be00e7017080474023213cd044483aa4151206870b17808d40ede05d68170c0064000609b3003a804dc026a013304d2800ec133a00e704d1826ac001a00dd076a824cc1cba089f05bb820a411ce1391080d81f74109e000f000a805d4016a0277049a80c64299600ad014c80d6c1f22))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x101b03ef81f74010200bb06108065c22a203ab03ae84274124d0135800c80034007600dd05fa83b3c127a08e7047282134109e00030007826cc002a0137005a809dc00ea) (ReplayFast.packedGroup 0 0x23584148239c2722))))
def a19 : List (Nat × Nat) := [(1,0x4441900990308104050019), (29,0x11107883201320610280120082019), (110,0x11106402640f20610280124082019), (138,0x3f41e20e80678304160070), (154,0x11107883201320800308140082019), (235,0x15502500a8034012408e03801800a4014008), (247,0x3e01e20e806f030414c09904381f80f0070030817c052027), (280,0x1f00ce03c01840be057), (282,0x5381fe0f8070833816e09903c01840bc050027812407e02f014809c03200e), (290,0x8003fc1f00f707883a016e0b003c01c00c205f), (295,0x1900b504c82540a8048), (299,0x2000ff07883a01820b005782980e002e), (331,0xf807883a018209903f01e00c205f02080a404e019), (354,0x1fa0f807083740f0054), (367,0x44415c080037010407c03801800bc04000e), (396,0x5801fe0fd07883081800bc05a82a414409904001f00e006102c0140052020), (428,0x7883b41c00d10670320120050), (429,0x16007f83f41e20e806102f016a0b005102000f807003081600a0020), (431,0x5801fe0fd07883801840bc05b82d41620a204001f00c2058028010407e020), (432,0xb003fc1fa0f107403701840be05e02dc16a0a204001f80f807003081600a0020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd000a804dc063a007501b4800ec011a074d03a082a44016e00b9082f806b415c208f307ed823fc018a0c65018b832140ea202fb047b822ac075e000b0065c110c0e1609b3009b802d400320d81057782e9c0e060129021c4031620721325043e823f402320e4e805cc31fc0ffa0c6901f48365411e601a50478402de0076008d05488000c0e1603690010826cc0032000d000a804dc063a00b5003a8003c052a134f00df836f41ffa0aef018b8029c1b02074f038181d44130e0ba70094803bc018e0449055082bb4084e1307059d80ef4076603bf01ce84744087211888057c1124152200190a6a81a24084e03bd023e402360076036900108000c13660019000680054026e031d005a801d41cba0ed5009984d541356099d04d1802dc001e01bd014a84d3c038201bf018b8029c015e00ef093881c6c0e120719004680964017200c50063c55040fe500c582258296c1ef60bb7098382cec085203b301ce82964087208b10a6784622017301bd00df8070424e2025904508214c105608eb09c782edc077a150e805bc0da4000609b3003a80064026e013304e18271c13561355076a800ec0042000d000a80c74016a0277047e802dc0172000b082f806b4038e08f30062819bc0b6a0cd5059782a3418ca0d808062c0da413660e5d044a804cc133a08ff072d80464023e08ab043e82a24235e0c65018b83214014e1381047b84f0c1f5900b9847e82b7c13660e5d044a8235c26fa083d040e81f24107e0c7f03fe82a4c0a0e00b904798069411e20a2f06ca84b5407c603dd06978486c19c20f8d047f813541cb6011d008c8047c1946017d045583a9c10fa1413098e8106c0c9a12c0805cc1ff41a4e08ff008c8047c1a42087c805bc000c00ea0369009b826cc1cba0895040e81f2411ae083f03e3800640266099d09aa800ec0042000d000a80c74016a13d3038b8070c035600f7039a80c5c1e8600ab063f823cc22ce077d080d81c1401de03b701f180f741eb61090801dc0da40042000304d980064001a0015009b80c74016a02c7003a8415400620e5d076a804cc26aa09ab04d282674138e003b03e3820fc11ae07c9040e823e418fe07fd047e84f4c1ec601c500d580b0c062a03170478823cc06860f97051782b8c11fe0b850646821f40aa20563008b802ec25da0c250a6c8024e20360ddc801dc0c74016a000f00de80a54269e01a908a58029c109607db04138238c27160807044e81c6412260b4905db82a2c077a13b08018c41540e82003100de806a4109607db04138238c100e0cc3048982c3407d2135c8018c415411f207fd01f4808920043000304d980064001a0015009b80c7404ee02c7003a8008400620369006e823e427a60dcb07b7841a4062a031704d68269411fa0f9705d3804cc29aa034303a3823fc04d207430646400c60042000304d980064001a01370163801d411f6092d01b684f4c065602bd0385833da0043000304d980064001a001500ba80394019600b50036801d40076000f006e804d406e2036d01b180d7412660935056f800c41f220021044481c2c1522012f02ee84dc42b1200750036802d401ca0175000a80064001a0003001d80374026a037101b680d8c06ba09350018824cc15be00210548817741546074707c882224105208e709c88406c0fbe07dd013b81c0c01020297003f8308404e208b703a18110c08aa03ab032a8197c08710031849982b7c105208e709c88406c0fba000f04d9800640532016700b28532c151a0c9b02028021427721383009f8247c253e139f04e2800c2010b103504148239c2722101b03ef81f74130a098306118227c24ee004b81cf84b24123d0021800c80034007600dd009a80d8c12660adf01ae824d406da037104148239c2722101b03ef81f74109e0003000780054030a007507c882224012600c700878046c116e002104d08261c130a098309c18308c113e0945004082a940882039f059d842cc1cd20cfb048f81774165e0a71054982024235204e3048a84abc2386004b09648249c078a062109de819941bda11248010c00ec01ba00190006804d406c6093301ae824d406da0f9104448045c0216012d056f80dc4105208e709c88406c0fba000304d98005400ea002109c18021412aa095b04048556c12110085801d803740032000d009a80d8c1266035d049a80db41f2208890087822dc0fbe07dd04148239c2722101b003a80054000609b301b882b7c025a010b008b80084184203ab09c18250c0236000f00ba80394016a14cf048f80154299600ad005d802e4010a00b70621803140b6a0f0d069382cbc14de0a6d04048138c1212013d0029847742a360045022082f52018b028d01448250c116e08e504268003c034200e5048a84544124e062107ad8227c1be6003506488038c02ba013d04fc8066c13c20c54802ac22dc07560a8d081a8111407ee1277021f835bc006a12748010c222417ea0ecf049e820a411ce1391080d81f7c11ca084d03ee8213c001e01a100ba8032c016a093f04a280204184600ad0546840d414ba0f0d02ee82454240213710010805b4187600c500cb82d9c00aa0991012d8090424060c3f09e64031e007600dd000c80034026a0363049980d74126a036d07c88222415be037104148239c2722101b03ee8000c001e09b3009b8032c00ea132b06558227c1356099d04c78268c046a13830040852bc018e0a8d012fc4dc40bb90235849980614026e00190a678247c003a055b07c682424027a11628049c00ec01ba00190006804d406c6093301ae824d406da0f91044482b7c06e20829047384e44203607dd00018003c1366001500ba804dc016a007509d384ac42c7e14cb048a82024003e14b1045b808d4295e132b06558024c0102089f04d184e0c1c4214cf048f408d6007600dd000c8003411120915000f804d404be000309d380d74126a037104148239c2722101b03ee8003c136601a10065802d402360235005682634130a00c509c184dc4128a12af0a7680b8600960926811ac08d41229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8eb01ab402de000607630274800ec04ee0adf06b980032007705b505dc82cbc0043066f049940036204e032506aa4000e026e0019003a80034000609b30010800ec11f6084f03ef820a411ce139100de806c4035201bf09b7824b412120915058682a4c228e14eb01c380fa407d60ed504998349c011b0cdf081382dda007700210001826cc0032) (ReplayFast.packedGroup 1 0x1b01630754809ac12fa00dd005b826940ec6000d05448038c064a01af0698855e429fe08988071c24d42ac60914806ec214c018b))))
def a20 : List (Nat × Nat) := [(1,0x2220c804c8184082019), (6,0x5802220fe07883a01c00c9060026410007c03c01a40c2058024810407e03d01d00e00680300148080038019), (16,0x2020ff07c03c40f8078), (24,0x7803201820990308144082019), (29,0x7f83c41d00d006781f00f0070), (37,0x1f00d405a829013208804281e0092045), (42,0x2680fd07c03c41d00d505f02a413208703c00f00700360148090032005), (66,0x1fa0f805482901320780248114052025), (70,0x2800fe07c03801800ae03c0104070020), (73,0x15f812408a0148064014009), (87,0x5001fa0f4078830417c0b5052026410004101a00c0040019), (91,0x2220fd07883a019e09903e01e00c204902080fc068019), (92,0x7883201820990308144090010), (98,0x3f014407c02d00e803c01c), (99,0xc805a0264068010), (101,0x2220f606082dc13209604001a00820360148080032008), (110,0x1f807c02d00e803c01c), (113,0x5801fc0f807003380f006102c0140082020), (282,0x11107c03c41d00c005e02d413207e03e01e00c2050024810407c02400c8030010005), (303,0x4001e20ec07402c00e006f), (368,0x1f00d603c006402e007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d04d98045c279a012f00e2806dc18f20909049383a6c2322023f083a80884230605430137404be057e0ea9005d84e940159011d844f81104105207df080284fcc1f3e0909083a806dc2166091f011482c14165a0543008cc139c097500b785fa83b3c127a09b301b683974113e08e7047282134109e14b307a580464023a08b7048a82224279a13f3012182424036e009d8111809d200930075009b80064001e014104d280db416ee09b3072e800341daa0003016380274016e012f06ee80122025f054904d980db41cba07ab03d381f0c0f6e07e10585811340bd60d2907be84ed40fca14b307a5804640f7607cf07cf81eca016f00b70096c20ac258d00b78076811340006054902f583df402520fb1005b404a62046082d080d403b61c0a0815080d402de058e09a507a58000c0a9209ab01b68005404ee00750226817ac1a520af509e4802dc15520aab081b8236c098a03bf063f84c7c038a145d05bc402de1e9600ed0678802dc023f0fff008dc207c203500ed87a581524068e0247015f8070c038a0c7f025e849f419a600e585ec8427a016f0ae302a4809ac04de01c300e283e3418fe04bb025e8194c09020acd057582b0415ae04d5053b828bc260e13ce804ec000c0a920075009b826cc06da0e5d000c83b54002a027703d68288413fa0a05051381f140f7207e30226817ac1f6213c907be81f9c296610470aa7818440c0a109f07408091c2aba0cf107c682cfc0f99004980018152400ea0137000c8003c028209c304e382674134a036d05bb826cc1cba000d076a80054016a006d013b80b1c009208530415823ac1142009d015f8021c274a00ad005b824dc1e96011d01a38245c01ba027505e68088c121500b7822683df40be60921033b83ecc0392128b00768437c006e006a804ec23ac1056085300db806ac12160bcd048b4021e1d52026b04be803720093000302a4801d4026e0019000780504138609c704d18267406da0b7704d983974001a0ed5000a801b404ee00490043811340bd60d2907d882bd41efa0c2308c28215411de08ed0811820b418120379079583b3c127a009d045d80eac1f0603d9049180114073a0f1300358486c17960979079a807141d51009d81b683374022213cd07548070c038a0e1d09b74021e00060549003a804dc0032014104d580db416ee0015013b8567c11260835010f8228c0386066d0656809a404d6088f07c6841641f6e147704398181c00b705c107dc4012600ea0137000c8003c028209a501b682ddc13660e5d00068000c002a02770163852cc1e960119008e801242b3e021f00e182d0c04d50049800181524138609c704d1826741356036d04d980054016a0277000c801d4089a0d2907d882bd418461185049f80de400920f1305e5812fc1e6e01c5050f83e9421b5004985048281c009208830487822c428b6038d07384012606f2054907cd83dec22220a770053802b4050e0f93099b840641d5201c300e2806dc246e0f57043f4003e00320137003a826cc1daa0003000a802d404ee092d042581f6c11c60849047081f641c7602b5049781524127a0ddd00078397402660b77044e8271c1386044d02f5800bc1f620f7d0133824c4124a011d012385574279a0cf101108241c221e091c8017c4fac0b460ea48007c1f6c0fb202b506ee8000c125a0549000c804dc00ea09b3076a824bc002a00b501b880d741262000f09f58168c1e620b81045a82274002f05eb06a04003e126207db03ec80ad41bba092f0496801b4001e089d022683ec4009a02148007c24c40fb607d9015a83774125e092d00368005c123a004d00074005e026e132b04c1824c4125a0cad045a81f6c0fb202b506ee824bc136600b5000c817a400b6063700568098c010e02e48007c1f6c0fb202b506ee824b4136600e5009b801b4003203208006c0064026e007504d983b54000600150072802d400da070f000781d84001a00170017824b4061e01af014c824740092032308604012600320003038780034005e092d00d782474016a09b3009b801d41daa0761000b80c3c0532000f000a801b41cba1539002680ca2005f09b301b680272002f09b304978430c0139000d80078000c0e1e0019009b801d413660ed5000a801b40ec6000d01b880d74002e09330429820ac0fc208eb09c7824dc0a9201af02cc852e4203601c9049080c2c21be1383094580124295e13ef0087822841116044d054484daa002f000d01ae8000c0ec6000f0387802d40032001700b9816640fba07df04148239c27220935080d84434003b0df104444005e15be000d01ae80dc40006076303b08003c0e1e0019009b801d413660ed5013b832bc016e002f000e84434002e0cab0a57822240fba082904738227c2722080904d58267413460081080d806fc046a1382805bc000c0ec6000d01b882b7c195e035d000781c3c13660015005a801b40032007503978260c170200ad00b180584016e01af000b8248c101a102303f2820b40fce13ef091a8406c04920c20805bc1f740fbe0829047384e44126a0809080d844341112008109c18250c23b9001d80068000c0ec60761000c804dc00ea09b3076a809dc016e002f000b80074035209148017c0d7419be032504514007600320137003a826cc1daa00b70006804b40006076301b882b7c195e035d03b08003c0e1e001500d0802d404ee110d000b8222417ea084f03ee8213411ca07df04148239c113e1391048a82024021e0117008583b3c2036001f045b824f41be2044100af801fc279a096b04ab80074187e002f00198308c01df10b3048f40076154a075f01168007200ff02410138827340339000d800181d8c0ec2000f038780064026e007504d983b54002a00b5013b8397402660b7704d582674138e09c306c081cc4015a029900b1809a41d52026b03af825f401ba000d01a484434002e0889044f801fc116e084f047380d82001b0019009b801d413660ed5072e82ddc0006070f005a8003c02660d81014c8271c13860015013b81d840019) (ReplayFast.packedGroup 3 0x446168e0037086e801ac1d52097909e64011617ea0ecf049e8239c11ca084d04278005404ee0075002284f34013b0241004e40116113e0933000a801b404ee0019003a825e40222097d0035822dc19e202750022811040ce20229048f838840bfa0c96808bc1f7c0fba0829047384e4420360ddd05fa83b3c127a089f049982394109a084f04e18271c1346099d04d280db40006001500c2802d404ee02c7000c801d4022e0889008e822dc022213cd009a82424036e013f8111804f616560274809ac20a411ce1391080d81f7c200a07dd04278268c133a0e9b08c88138420ea0c230249804be1e2604c0808bc2fd41d9e093d041481f7c200a08e7047282134109e))
def a21 : List (Nat × Nat) := [(6,0x11106002640f00610248104052019), (7,0x2220f006002640f00700308104052019), (11,0x10007f83f41f20d805b82d4132078), (14,0x2aa04a01f00ae05402280f006801c00a4014008), (23,0x2500f907803a419207001e80e0052008), (34,0x4441fe0f805e026410007c03c01840a004f026810407e03a01a0070032008), (36,0x4441f20f007403001320780308104052019), (45,0x10007f83d81ce0de057810407e037), (63,0xb005381c00ce030816c0b0050027811804000e), (67,0xb003f01c008003e01840b005001f80e804001c), (78,0x16004001840b6058028013c09a020), (91,0xb805802800f8078030013207f03c01c40d806102c012008203f01d00a404001c), (114,0x1f20e8068033c19208804302100ac048), (118,0x1554168034), (119,0x7e83e01700b504281e00a8034), (136,0x1bb82c011807703a019a0c906102f815e0a204c822010e08003081600aa050024010807e03a01c00b804402000e0064010005), (139,0x11107c03c01d00cf04c81f00f0071030812008203f01e80d0052019), (140,0x7403841b00cf0648310110048), (141,0x2bf155419804c), (143,0x155419804c), (148,0x15541fc07e), (150,0x15541f807c), (151,0x2220e8068032418c088042015409002400c8030010005), (154,0x2220f8074033c19a0c905a82640f807802400f4032008), (158,0x1600a6033010006c03081700b6058028013404000c), (159,0xb0053019808003601840b6058028013404000c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xaa503ee81f7c105208e709c88406c1bba0adf0427802d4014e0caf0404801ac121209590036813a4122a001f00558247c253e03a502fe8318c1eb214b1065b822dc1dba0e308055c003c00060019009b801d413660ed5000081f740fbe0829047384e4420360ddd001b80dc406ba0935005a8029c12660adf06578202400d6090904ac801b409d20915027c806e4221a0889055282fd41d9e093d00068401411ca084d04278005404ee02290676809c4124e02410126814dc015604bf0a948125c20ea14c501cf82984116e0df508d683b320157022900c2804dc00ea014706db8458c021613cd0019c25ac00660c3e8036c24cc15be08e703ef8213c0bae0b2f0536816c419f60cef065c83d64197e000707898247a00d70933056f832bc101208e7041481f7c109e04f108c883a6c0bae0b2f0003829b40b620cfb0677825541e260cbe801bc1f740fbe0829047384e4420360ddd05fa83b3c127a000d080282394109a084f000780064026e007504d983b5400060015005a801b404ee013305bb82674134609c704e1802ac121204f108c883a6c000e0f13001b801ac12f213cd01108029c026a04bb048a8150c1a5d00a789f58167c014d00ab84d9801d40032013700998270c138e099d04d282ddc001a082903ef840141daa093300008003c00060015005a809dc0156050100d2806e4122a08090693824d429de10268055c1f740fbe0829047384e4420360ddd05fa83b3c127a0933056f8401411ca084d0427801240a8604f90343858bc0eca0e2109f58503c1ad604bb0114820240eb60f6c8024c33c41d52001184be84f320003000f000c804dc00ea09b3076a8000c002a00b5013b80db40ee20141072e82ddc138e09c30ac080004036e0cf1004383aa412fa000b05fa8213c109a08e5047380d520003000104848002c1215000184ce81c5c0ee204f1000083604015a02bb04bf8021c1d52026b0134825f40ed60be9000582fd4109e08e501aa4002e0a92044d00224001e0fba082909c88414a00030ae1027880004000e0011000583524222612ef051782eec211a03c701e4801140fba082909c884f42008b05eb08954003e001a0019009b801d413660ed50001802d4058e000f01b6805041cba0b7704d282674008a13eb07aa80b0c057a019f00e18071418fe004902a48168c0b0e0593063b8029c0156000100038551401761373022682bd425b60d49008884bbc19a60881008bc28bc1ead011186a48444c25de0ae3051783aec170a12c3066e821d418e6109707c9859c2016f07cb03e781e8c1c7a07b28024c26cc109e07dd03ef820a411ce089f09c882424122a0809080d83a6c1e861683083a4011600ea0137000c8003c028209c304e3826941356036d05bb826cc1cba000d076a8000c002a006d013b80b1c00920bf5042781f74109a08e503ef820a411ce089f09c883b3c200a101b049e83774016e0935008b8245403560ef9015f822240b8604670022824241d361191083a804441845) (ReplayFast.packedGroup 3 0xd75061f82454048213cc800fc1f740fbe0829047384e4420360ddd000780064026e007504d983b5412660adf042780004000600b50552800dc06e2035d049a844341112001f04c184cac00a2072b09cf8029c116e00ad0657801ac08820701004082024121213830610806e4128611dd01d5805141eb6043f048f8187c084a0f5908964007e00320137003a826cc1daa093300018003c0002003701ae824d4221a088901b882a9415be000d041481f7c200a08e7042780614003e09a104c382674133e098506558001c021e0d4901cf822dc121204410766842cc19f6091f0718808a415260df50404806e41659001f800c804dc00ea09b3076a824cc0006000f0000800dc06ba093508868222406e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53d05c9824240372095904738213c04ee0c6308bc819440c86055302af809c4006a03a10b20839141a35003585fa83b3c127a08e703ef82394109a084f0003841d4006a) (ReplayFast.packedGroup 0 0x1bc02b413f20083017880bd405350035849982b7c195e0809041481f7c200a))))
def a22 : List (Nat × Nat) := [(0,0x11106002640f00710308104052019), (3,0x1f00c204502100f0004), (5,0x3f41f20f106482d4132078), (7,0x11107803001320780308104052019), (8,0xddc0c2051017c0b404201f80e804401c), (15,0x2220f806002d41320780308104052019), (25,0x8881700aa03c010007403200c), (26,0x4442000ff07c03d01e20e806a832417809903e01e00e006102c012007803a01a808003c019), (27,0x4a01e80e805401f00f007503801a40c805402400e006603001780a4048008), (34,0x7e83e41e20d806482e016a078), (36,0x37705801c00c205102000c2058028013408403f01d008804001c), (83,0x12807883a419203801800a4048008), (91,0x34011004e02600b802000b), (139,0x34019a0af048822010e010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2908 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2908 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2908 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2908 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2908 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 28, outRef (320+i.val) < 2908 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 348) : outRef (i) < 2908 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 348 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 348 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 348 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 348 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 348 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 348 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 348 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 348 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 348 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 348 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 348 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 348 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 348 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 348 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 348 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 348 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 348 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 348 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 348 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 348 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 348 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 348 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 348 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 348 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 348 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 348 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 348 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 348 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 348 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 348 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 348 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 348 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 348 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 348 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 348 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 348 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 348 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 348 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 348 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 348 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 348 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 348 → wantedMask (newAt (2624+i.val)) = get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 348 → wantedMask (newAt (2688+i.val)) = get4 s23 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 348 → wantedMask (newAt (2752+i.val)) = get4 s23 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val) < 348 → wantedMask (newAt (2816+i.val)) = get4 s23 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 28, newAt (2880+i.val) < 348 → wantedMask (newAt (2880+i.val)) = get4 s23 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2908) : newAt (i) < 348 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_23 : i < 1472
  · by_cases hp0_11 : i < 704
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
      · by_cases hp5_8 : i < 512
        · by_cases hp5_6 : i < 384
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
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases hp9_10 : i < 640
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := newPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases hp11_17 : i < 1088
      · by_cases hp11_14 : i < 896
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
      · by_cases hp17_20 : i < 1280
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
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases hp21_22 : i < 1408
            · have h := newPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
  · by_cases hp23_34 : i < 2176
    · by_cases hp23_28 : i < 1792
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
      · by_cases hp28_31 : i < 1984
        · by_cases hp28_29 : i < 1856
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
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases hp32_33 : i < 2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
    · by_cases hp34_40 : i < 2560
      · by_cases hp34_37 : i < 2368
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
        · by_cases hp37_38 : i < 2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases hp38_39 : i < 2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases hp40_43 : i < 2752
        · by_cases hp40_41 : i < 2624
          · have h := newPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases hp41_42 : i < 2688
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases hp43_44 : i < 2816
          · have h := newPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases hp44_45 : i < 2880
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7871
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7871 < 348 := by omega
    have rr := routeEq (i-7871) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 7871+(i-7871) by omega]
    change Replay.Sat f (wantedMask (i-7871))
    rw [ne]
    exact good _
