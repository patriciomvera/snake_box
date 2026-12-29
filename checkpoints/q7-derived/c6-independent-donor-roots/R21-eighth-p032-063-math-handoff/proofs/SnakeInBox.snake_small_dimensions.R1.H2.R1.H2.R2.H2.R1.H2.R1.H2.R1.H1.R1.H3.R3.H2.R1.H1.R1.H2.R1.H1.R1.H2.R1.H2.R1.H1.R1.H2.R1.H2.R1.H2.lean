import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xf52d20cdc914313189533a63d4832738c7e9073110ba122a9133ef21790c48770f207883be865431a1803b21d83f29ff41d80e33f39f801ba0dc10d887844823a276846c23811d1ce84843781b627286d03621af001846006c3841be8de06ee0ad055829c34419d else 0x782b465f2cef9496afb5258bcb493af297ca9294a5af1f7bc8295b037616bfbcede16e80f1eaff3c81e71ba6dd26e8b743783b9f250128c9704ab27b3230a06b5b27aad6b73cc625f9afc0622bf11c5ac5070cb545a82c3d6b212c55904b425c1300f62d383d6b49) else (if page < 3 then 0x23291388b03dc1ee8f787bf24cdf8ef8378bba38fa0d1a19e3491a60d7c6ae3911c80e4c71f11e85604c82661340fe44c03f21f889307da23f0ab02781400a210f086042c21410987704221d50e7083c3977bfbc4ddaee8941ed6b50c26fda5af1068d3fd9a4ef0e else (if page < 4 then 0x8fb25e92d14488ffcf823ebbfe421a12508d133dfeef8a7f13eb86b1ef8f7e7c13e24fe50050fe87ec3f100d3a287d6f6e73939e9cece0cebc7318f99cbce5d1ef9711d2e5c071f8eec770ead343393c7a4e932db8eceff268a4be26693264abbfbdf0ef1b74844c else 0x6d2b6d1b51388ad5cd71a7f5b26a64d6e6b35629ad30ad8bcc2aabeb16a446c5662ab1618afbffde4cdb14f0a75a302a855509d89a4cd413b344c9a44d3a8949929fe26a25d12e7a4726aa5dd3f74d3cfca5c9476976cfbd2f920a4b5481d2ea9678fc4fa92e93e7))) else (if page < 8 then (if page < 6 then 0x7dc3ec5f6d495a49dba9f1947ab28708b835c16e00efdf7dbbe6debef2f754f54a2cbd81eb0f5c7acbc89e54f21b3d3cb28a76689da39fdcf340f73f3a26800e96a0639f5d11663747d015cf8e8e746f07b833c15e077027801bf6df66f977adbcadde6ea5b42db9 else (if page < 7 then 0x3e820590257f9bfc651b28b7f7c331768bbc77f3bc63fc9a24d2269935c9a8527c81610b1f98fb1cbe236fd37e8c19e0cb06109ba9b420a10b63584854bac77094a9954dec5d096a99d8c2c6d6d3e1252c20074aea57d2ca003c25e11f05f817c02df3ef33756fbf else 0x63db2118f4c8363cb2098fcc77640b1e1900c7fc08acf5684b3e59fad0341fa0bc2b6829616aae556aac32ff918ccc64672e7915cbba6570e08e1481238d1e08e84c2a613289962c08213109a8554272141106882cb021ff093848440e5772b9847be69f38f9e7d2)) else (if page < 9 then 0x805403335ba4acd4e933509010804e6be017a4dcd5403750b9acd24e92f506fc27b33d91ec79847c1e60df05987cc0e609dc0ed376bbcdde6b968cb5e85b2cf969d0a3909ca0e47c97b715b8cdc76e437a5bd0de7d32b6ef1f2cde67e33819d790a6a9684b20d87c else (if page < 10 then 0xc86e447221b0796a4ab257b2ad9596b42601acfc79eb3b18f245923491e491263d7e6beb1011ad8d7c6d63632419206bb2477acad62e04e23311488ac45a22f1428a345070bf85e8a261775b3ad886ec3661b50db884c42301910e883e02b01310bc046b1e0b905e else 0xa51ecff62fb19a41520f33fb0ba4fd26f61db0ad86ece361945ca34d1af32998da356647317993d79664b31f96ecb865b72d93d99e7cf46827415d6964c272f3989ccce6b6593779c7ce5725b38e9c9649b5db394c94ec27249ae7c95e4975d3928d82ec5264f32f)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0xb70ed2f6f5b78b3959f6cff681b406a23515a8eda2d95b4f366db386cf36dba7bd3d6e32c4561fb0e5906c8f645b2356eeb7d5c1d29e946b89a57aded7034a5b21acb55bb451589d13d62f459a25d1568a744c000d15d462a4351dce46c9738db48ce5e71f393b56 else 0x3621b08d806bf35f1ae8d726b73591abcd5a69b317186cc2e4f9277debaf597b3bdaeac2f697b6d58ed82f6fab7db1eacf571b64dc4ed9772daa6bd25e82f3d79dbd4deab557aaddc2dd8aec175fbae5d7b54176cb73dbc6de16c9b63db1adbb6e2da65b83695b79) else (if page < 14 then 0x60f304d81ec0e606b02d814c06602b00d802bff5fd2fe57f0bf55f3af7d7babda5e82f19784bc15e02efd772bb74a325152889434a1250528093f49f24f527893a49c24dd26a934499a4c125e928492a4910e2870437a1b90da86c435a1a90d08673f91fc4fdc73f else (if page < 15 then 0x2025a508075e420153988003fe9e20ff66432a61fdc7107f38d3867102a0863f67668fd1c743f357990247de3eb63ab1c58d0c66632b18d8a4c516283131896c4a623b11988ac446213105880c3f61eb0f1874c3961b30d1866c32618b0c185ec2d613b09984ac1f else 0x660b2e596ecb4659b2c595cca35b9de2d5e1746577da915dd5f4a912bb15d73d65754cda5911c6573c1995caede7272b899f3782b965a56bdd4eaa16cf1658b1c582238f95e85b72da96bcb565a52d01670b2058e2bf181cae45702b2958caa460629f981480b72a))) else (if page < 19 then (if page < 17 then 0x93645d22e51708b5c5922bf15b8aac53a1977668655b32193625864548e18f0c69ebc3165a31c986040d606502f816c0aa04d02280fc06a02d06d8093b15d88ec075c3ad9d6aeaf7573ab5d54ea471738adc52e1c70b3851c22e0d705b805ca6dfa6fa37a9986cc2 else (if page < 18 then 0x4cfd1edf3a9dd4d5be647ea3ee1f6921c17647805c0fe87e23ea1f487c03ba1bb0db839817420108b06940c9c4be25711edf368eb44d75eba95cba69533a989423a10d0828394199ddceea7713b59d9ceba63731898b4c4a617306981ca2e513287942c9fa4eb271 else 0xacc5562b2158f64ab25d92d5925b2ada6207651aca556a4b747892d4e9a1890be85ea68dcd6fc57353e55f28c926edb241bb46f66deaef8d34bbd6879b2976759c7e7370c90cfcc241ac708fcb1958c32608fec9364cb23563ab1307cac415c2ade4eb13cd39e9cd)) else (if page < 20 then 0xd01600b4019f6cfae7d33e79b0c82640f2cb964c8065431db8a0d4ce357271936cdae6bb34599bc6664d332d937c9ae4cf2658eebfa5fcb1d97f0203e3531a38c9c64616b09b84bc21e0faffb7f3bf8def70b9855c2360e700f801bfb5fbaf9cde16efcea25f52f9 else (if page < 21 then 0xd886c0f47fb02d0be86b433b70db76b5b5abad4db467a36e99f9d5f6da7603b31d7f6c0369dabdd5e6aef57599dd3a666b53d99cd39ea5b52ba3cd1cea63475a69c91e97f245a1fc90687b48d921d0de3871edaa3c7963bf40ba60c78e97b4098f0d1ee8ef46fa36 else 0xcedac6ef26e3d446476dc58365b60a22d9d20cc2f3a97a21e81b230b27a85513647e4d791aeac6780428d7323554bc5d1713e94c300e47cf698a7d16cba45d6daf53856c29e794dc5d3a0192882d41b36c06ccac54f2584d9e846d72f4b4f669b8fd35ee2f625b11))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x19621e1a838156bebd5a0927c22f04185cd885250e34252577c79f160610b4dc4b5e0d48d9ac206cdb675f551ec8fed4313dd89b51bb421c24856650373199b2979454cf8c88647261caba57314d7193171470cd413e12288ae6b32e9a94845025040d11a48279ee else 0x82a33aabf4a196c636acdd1c45a8cbeccf3f623469e4edb16e48b5da65a487553b0090da1a4277c9eb905293790729236d1e969fbf11c4aa018af141e8730cf6292ffd796c1d3b7bac09fe230b923212be6ed1222233b616a391c732ea8488c8f9a96d4d044db9bb) else (if page < 25 then 0xe22710387fc3ce1df0e386dc34e19f0cb8616d0017b668be2b53407d3b4c815049691628c1212279418c29f33f1b1c399aae0bacc6f153193a5c2b30459d1e732d317a320f92d798f5a47f1b488d304566e796d868f2c791e8424d390ac30eb45742baade40c5191 else (if page < 26 then 0x947415dc1896c808a46def23d21ea2ce40dab0803490e486243521c10dc91c1610ad05482b21560af81f40f206e03a81c80e207c03801ede76b44a532c36b2a22c4de2665330042093d92aa9d55faaac1bdf22e56857c2ee173444a95d1d27bb7a6bb4f127891c46 else 0xc58e2aa0733f574a50791745f745cbd18b90561bec5c52e37751462967a9ad2dec3cbf3549f7b1beb3fe63105d78303db0ba5180b89e75cf6d9ea2bcde05ad4eb7cf5a39cb8882a7f3466af9f5f547cb4ad1957d0baecdacf32f4fc4c468e35119bc03237eb4a5b8))) else (if page < 30 then (if page < 28 then 0x106e18d57836d0139e7437379b741ccb1b3e8bb2b9cdc99c554d8cb22b2eb6ad712f29db1244b5c61d9da4ec8de29a3ee62cae1570eebe5efaf7e7bc1ead57a79a5a6baa5db70cd81c14dcbfaeedb13be1ef1105b47b5950f5b60d3d64415ea37bc63e9142f7e8c3 else (if page < 29 then 0x282e0d98b2ced9f0dcf51229e779244188b6723c1bc6feaf0f39b164d541ffa9fa88bf41af4d826db99fd1440cd824411b16f04c5955f49554884c9e2dfcb7cdb538886ae0ca5b1823ba183328cb72a0865f5b1951b90316fae28b1882a6efb760882b4b19afcfae else 0x822a360ea2ce44d936da2f97ec2f1e1463af187044585e36679318208be56f754937462c27e1cf560080c67ed8487a62b544bc4dcdf46c83ea8ad490c63a7f49b7477dd4eaf382cbf6da72e7d7eb1512b54f123a8a0d8d72fc37dabc667c70f0fc7bc703ab0f40da)) else (if page < 31 then 0x37636405bb1a42ea0c4ad3777e7df5abaa0ed0c828a2acddc46aa8155410f36d4b331ad8cac6b4a48a8d542c8536c38b9a304bbc816417d68628d26b49fc6c662320d365a3fd8765f4365dff4459cf336c8be7692b51d3551dad6f5e68888f488f11635405cf08cf else (if page < 32 then 0xf006402e016009002cc0600e00280900700371de882a160ab785942c6166aba55c2ae45193228df00125aa4464e10fe133d755c135a611f48b0b4f288ee2a2a582c34630e760cbc4cada0ba6b8c729c944c0293d225720f94e8b3709040f4d8246bc1a79a16f48 else 0xd3cfda5292a70cc1b51afed8071519f295a2d4c678a99b3ca2181bdbf5d914d416dcef01b0d7c0e8501a5471d502908fe5ae3ec6838ad6be78e2b47c6b2d275db246849b15d2017a23989d0a703480d5b6ad46fd4ff5e9739a6c9c988f187740081da8040042020)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x98aa1da8613ada14c7e5dd6d16908bbb29ef744af6a1094c74e3c364294cf21859b81c88e67974759c5e02f221070f094684d408751bb759912a41360b7262e8b6447a3dd5e419a32568cd16272428fcc765802458a65a46ee1653bead01ce9c499c4812330c586f else (if page < 35 then 0x123cdb440afc89788e7d4d0b469a069883e4a98839910667a7bb75fbfa1a241fe2c15c91c717322f814b2e806f4bc2cd0834c368018295e134d721700ce0eaf0cc95512c202ad2e463939e9e98290a1407207901491a00a45bd409372a0cc0fe13c02f359633c16e else 0x58040dadab5865d885231525c0c63631241b17d9b54da644345a663e3905ca1c5c5a47681d610e685536ab7400a0303664b3337d6b34e36b9a977ce0632d14c831b1a6306b510ec5694fb4bca1c632607fdb9a40102728e4cfa3e8b198e9c5723afb9080fa6542b7)) else (if page < 37 then 0xa090bc277a14c81f166acae2e4951355e6fe11106508d817b1d12c39790f519a59462334f672aba9a9582a639bab91cfa64e92730b502c2e3a7aa0e41ec81820bcb7fe6dd94a787916932c9996b9089d33f37f5b738e4fb8ff85d89e1c080747033074a045c60d49 else (if page < 38 then 0xa2042d005802330685cacf129036e23d4abc8942fa16523e459229dac11612b022ceac0cf520803c935c12415ccaeecac4aad631716d8c84018d6933a54276d27da6edf7a0a716cbe21600aaa5842d7162e6f915c3cab64c5c72123948f9625608c04ad8df04f7c6 else 0x9f9cfd038ecf73dc814c6ce09d81d9e940880cb1870160ff7662a46df169435b17ec08baa729f3b9156b8f6253e3c8d4b48791b08044a3dab06d936dba1d988cc53354e084ea893019803eec63393062b6533460441758f4144a3da669616cf331fcbaa8ceb53270))) else (if page < 42 then (if page < 40 then 0x5a5893cdbe0949ec2fbc6f62f802d9ebec72bd72ad37c0a5409f5ddc568674bd66c898549b37be2fe05f634eb15afb24c488a2481691da29c25622d90b329ca17f3dd1f44fb120f405ca7e3a529230f957e7805b090305e027b2088b05760e6a4061c080b9cde5c9 else (if page < 41 then 0xafcca224db5e126db82229e5ac0b2e316e4a651161da5cb102f9afc4619d2a05a0268ec903fa7d49916f50969198d33634a7adaa6d74dd22b255d5aae5c429f03a187b59dfdcfef45e5902c75a5aad78268c58dac4450bdc49618944411e5e22773326993a60a37c else 0xe34f183a1fc91e69f357b35cd0e46758f8ab6851ad86340be18e43f06303161410229e34d1a3ad0648724feda470e58730d421ca0b5b1d031e3145ac61dd86abd39e0af242962da39a39d417c31c3fc9f358f8ef377285bd9500c00418234adf06e0061e62032835)) else (if page < 43 then 0xf62fa3fc4be51ef2fa27d1de65ee2f757ba9db7eef7887c81eaaeda7a53bb7eaef5379dbb5de22f34f9dfc57c9de75f1ab9fbce2e70f4ff947ce8e6c73b79d9c5ce85f323a27ccce5e742babdc82e62f4fb913cafe36730f8e1c5de72721b8dfd9de4571e3909d58 else (if page < 44 then 0xf8e7bffe17f0cfbc7c03e1ff02fadfb9fee7ee4f72fbdfddff55f7b7bc7de5f52fac7db3f0bf40fb5fd43f19ee3f82fbf7dddf83fc47c1be87ee8fb27d23f55f19fa57d17dc3f8ff81fcf3e21f12f90fc63ea7f1bf8d7b8bf25e9ef4b778bca5dbcf17fb63c1fe6e else 0x3f5df2e))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x38074068f032a57c5b9342f46343317750e3642d1833883fcfeb9c080290528a60881142304837a2f4382de0240500a8162265140501b156a58671163387696189913426ca62e96da025bf3862a41b4359052504cc05864 else 0x2da38c2f188240c1c8c35a1103315a97c5e215cd00ec1f672c9f0f40ac43c870e2224021cf9601a24b88ab4103e3a42690b2ca17c5987315031c568c21ec4c1a03476d819db28cf40a0dc939b715256c148f31a637c500e6) else (if page < 3 then 0x670b6447ae265cbac1d8aa00c258d482b1d4430f11e0058e0549b1e322c44b786f0e40800d1070d010807aed23e7ec3cb4368854459022408614c30ed0b2498a18582d80b47711e0ea640d301335c6b4d79b03623186418e else (if page < 4 then 0x3a0ab4e71cf3a2748d9032066bd5aba8b3d6700df9c138428c5f0010082300c99615c0d81c96b1204e02198b09e0f05095d2342888a110194124458503726d0919b30628741c1c865a2d010b25068c409e8831b830c7ab31 else 0x2bc4b01785407a2781f93b3082084a8815b8c55c41a108e7c4f71ef3e07c93f8cd684ebc8c8ac3d079d628d2694bd9942e852221c4ea835462607eb5033ab20173228cc784bf32054a6896005b0a618cc0a2469c89c1326e))) else (if page < 7 then (if page < 6 then 0x214380778d845a8a915a5b1e283d08211424cacfd17464cdb8038915d81d0fa07107c1f09905512612d9daa41d0cd41a9f627e3dd91a9815e091b5ae700400c0b8230601380f0b00000949899b0a454c490101fc41030811 else 0x584b19462f07669b4428a74a69bd2aa4e49e9408189c49a93123a4970a2e45d0bb178b696bb7f2804a50e0d03b655cc492b0d83006d8da0c43e44716942ee083505c55ce111284c05409c64b8a2e02fd1b2373cc9c0ebac7) else (if page < 8 then 0x5a8b484f841282ad0f1a920744201434616a3106b0b65347902523148c8c92e2594b49592c0b100a250328e4470d242e99822e7b23792a52e35d6c0b81964f14c8c15f45649a9660c09a932a5e4d21457517d25a03160ac4 else (if page < 9 then 0x57882dcdb093e69f080aa6458879112763ea5a94527b3bce0d7d99956e68c0c2293a6694072823d270dd817510c3ac4bb8e2e2650a69a42386ac791222f01f9c9aa724246cb195c10869dc4a7157a3515d31f5b6e947c12f else 0x45088d2ea0a3f084cefaab))))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4e5674ecde2e5f7394cd128e6574c73dcf833d4f4f511238af2d18b115f5629015295654098324a617d4d0f83f060a53a6295441c0741e2201f50144286250f5c200419028665b4b778ceb549533b14b else 0x922129216692248276489224822d6a160a75a0212a2480199b01591920a3138357840041997505cb1687d775904203124c901c86b5913c41d47718d437d4e1758c589ed358244bc2509827384a27f02b) else (if page < 3 then 0x618ed089a76a1a96a9d40e5f07ccca164997914c55ce71552405cb811c576e0280a42a3b8da374417f53a465b00380f04116874b64d5e258d455b0e32f595920ea356489207746a1f6e60b311364d248 else (if page < 4 then 0xb943456481be4865a01568533046c112155dc3c5f48d25070878b31795f92040921e01f8689217e10a48920c3665980c97c759f19220610d2018da0130154a07674cd76248115882921f2308547419a else 0x56c6d315d24e248920e2922487343800965524528006270d3e671d86880312492922483461483c7b27c8c92217838db4947976c14184d906c67920d81a869920b21717f921f629248011426c6488e648))) else (if page < 8 then (if page < 6 then 0x9210d7107492037922130d248881709224886d872a6481fc8f3923265248921cc16e4883648920640e93f3720c11a4873a4867a48922485180726a48922488640d92248922489224806a48246487eda3 else (if page < 7 then 0x3c64808e489224834e4812248920d2340f920c842148721a4885a482d6488288989a188a90a4c0719224844c13522488b1dc920e80ee1a922482ac8a920800da48382486747c92095259370c24841648 else 0x922480b64827971922439215c8cd698ed2a4b92b4b12d921da3ce4888d2348983921ee7e4b1438b09062f9224867c1292248606489224889cfa3ecff3f0fd922481ba48920cc922489202f888ef3c0f2)) else (if page < 9 then 0x922489224892248921df6118592248921ea7b248922485ee375e57a8a24740a486350491a359224892236339a1922489224864e4892248909735d1755da48922488fa44922489224812c979224892248 else (if page < 10 then 0x4a6489223a8c24892248922349224892248821826d9006ea48921ca71e4892248726489224892248921c8915e95e1e77a1e5921e66d6486de48921b26cdb46bdae922486b2486b5eb922489224892248 else 0x9224881e3f92205922488ae481d5fa92248922489218f3fa4890248922488423842d6045e48922489224892248921ef7455875c16922482b5f846e4892248921bd3d231922480ce48922484622492248)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x92248922488b5cf922489211e3da48922481cdbc922482816b2e9c50311c5524892248920bc92248920209213380da62f9d569648921ff921fe9224892248922489224892112601be485c0045bf70509 else 0x922489224858648920bf9224857a489224830248920bb32e485ca489211d9216f32248565109210c810ac922489224892248922484ca48922482a8c69224892248922488f2481ea48922489224892248) else (if page < 14 then 0x69009922489224892248922489224892248922489216e02c4f556489224892248136489224892248922489224892078922483d64892248922489211492103922489211f77a48141f49209b2712718051 else (if page < 15 then 0x9224892248922489224892248922486ee489222149a489224892248922489224880a489224892248196489202c8f64892248922489224884648922489221c922489218882531920086ad8e8b9922ba48 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248))) else (if page < 19 then (if page < 17 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 18 then 0x9224892248922489224892248922489224892248766489224892248922489210f92248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248)) else (if page < 20 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 21 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248) else (if page < 25 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 26 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248))) else (if page < 30 then (if page < 28 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 29 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248)) else (if page < 31 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 32 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 35 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248)) else (if page < 37 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 38 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248))) else (if page < 42 then (if page < 40 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 41 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248)) else (if page < 43 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else (if page < 44 then 0x9224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248922489224892248 else 0x92248))))))
  (v >>> (10*(i%64))) &&& 1023
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1780a404e007dc05e029013e102080840238408202100ce1010806402304042019008e1020808403b8404201d008e101080740338408202100fe1010807c0238404201f00cc201f00c80463005801c008003201600a0022640b202100ccc80e404201999010806402b3202100c805e6412e01900bcb815c06e0179702b805c00f2e03700b801eb80dc02e0079702b807c02f2e03700f805e5c06e01900bd700c805c00fb806402e0079904a806402b2a05501a8056540aa015002d501a805400b5406a01d00ad501a806402b54032015002ea01900a801620050018008002200e006002220090018008002200e00600222009002800c002200e00600222009002800c004001100600224411e011007c3809c02e00f004001e00a00343811c02e00f004001e00a00343811c04e00f004001e00a00343811c04e017007802000f00543811c04e017007801e00a00347813c01e007bc03e00f003c780bc02200f8f008803c00f3c02200f003de011007801e10088024006002000900300121008802400a0030010004801a1008802400a00300100048012480a403200992029008802648064022009a4032011004c9014802400b48064012005a4022009002c9014802400f48044012007,0xe450e180deb0dbd0d8f0d610d330d050cd70ca90c7b0c4d0c1f0bf20b8e0b5f0b300b010ad20aa30a740a450a1609e809b9098a095b092d090008d108a208730845081707e907bb078e072a06c6066205fe05cf056b050704a3043f03db03ac037f0350032102f302c6026201fe019a016c013e011000e300b50088005b002d0000) else (0x7f02080fc06f0407e037017ff02080fc0770407e03b01bf901c80a4033e4082039014c101c80a4033e4072035014f20350148066080e406a029f203901b80a7901b80a4033c80dc06a019e406e035014cdc26b3605b01d807c03801b809802ddc06e033013f701f80dc067f80dc0660279a84be6a1299a8446680b401e00e006a0320120052680b403a00f00700350190092680b403a00f006a0320120052680b403a00f00700350120053a80e406a033b301b80d4067cc06e035019f603701a80ce5e1299784465c0ae01f00c005e02a013003a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003bf017809c01f5e03f01780aff01780ac01fbc05e02b013de02b013803ff01780ac04f29088f482a40d2029b905480e4053e40d2039014ca00d003801800a404c0240045481a4072029a901c80a4013520690148096a4052025004d481a4052027a901c80a404f520290138096a414e029013c980cc03601700a004e02200349814c06601b00b805002701149814c06601700a004e02200349814c06601b00a004e02200349814c06601b00b804e02200367014809c00f9c06e029013ee029013801f380bc052027,0xe030dd50da70d790d4b0d1d0cef0cc10c930c660c380c0a0bdd0bb00b830b6d0b090adb0aad0a800a6a0a540a3e09da0976091208ae08800851082307f607e007ca07660702069e063a060d05de05b1058305560529051304e404b50487042303f403c5039603670338030902da02ab024701e3017f011b00b70089005b002e0000)) else (if page < 3 then (0x2980cc03601700a004d0250032980cc036017009a04a0220032980cc03601700a004d02200329406a02d013809804b021002a940ca02d013809804b021002a940ca035016809804b021002a940ca035016809c04b021002ad813c09a04ba4850692135a484a692111d106481440934803401600a004902301100114806401a00b005002481180894806401a00a004902301100114806401a00b004902301100114806401a00b005002481180114806401a00b0050024811001164092045004d1024811401364092047004c902381140134409e049023d1818c06602b013809004702151818c066027012008e04200351818c06602b012008e04200351818c06602b013808e04200363813c08e007c702b813c08f9c092047003d7024811c00f9c0ae049023cf024811c00f5c09e049023d1018806402a0130090045021510188064026012008a04200251018806402a012008a04200251018806402a013008a04200262815408a005c5026811400b5409a045002e2812408a005ca0490228017140aa049022d5024811400b940aa049022e281340920459a0490228016a8134092045a084d682129a0846682111a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101e00e00600209f02f80fc03f01d00d805c01ebf03f80fc05f7e07f01f80dff80fc06e02fbf03f810407ffc08203f017df810407e037,0x10120fae0f4a0ee60e820e1e0dba0d560d280d120cfc0ce60cd00ca10c3d0bd90b750b110aad0a490a1b09ed09bf0991096308ff089b083707d307a407750747071906eb06bd068f062b05c7056304ff04d004a104730444041603e703b9038b035c032e030002ea02d402be02a8024401e0017c011800e900ba008c005d002f0000) else (if page < 4 then (0x1840b2055024f902c815c033640ae04900cf903081640af840b2057024f902c815c0ab640ae055024d5c2935606b01780b0057029011802d5606b01d80bc05802b814802d5606b01d80bc05802b811802d7c0ae053023d542935509afd03a81740abe40ea05902ad501a807402e01600aa0520225501a805c02c01540a404400a5501a807402c01540a404400a5501a807402e01540a404400a5501a807402e01600aa04400a6a81d40ba055ba0550228057a81740aa045ea05902a8116e81640aa045ba0550298057a81740aa053ba0550298116a6133b205702a814f9815c0aa053b605702a814f440e2061028f10308144023a20510248047440e2051024f10288124023840a2049008f10308144093a207102881378814409a011e2061028813688134092011e205102681270814409a049e20510278047881840a204fa204f02480478814409e049a204f02680470814409e04da204f02681269e149e206f028813e9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e04ba685269a135a684a69a111a603300d8050026812808800c,0xd350d070cd90cab0c7d0c4f0c210bf30bdd0b790b150ab10a830a6d0a570a2909fb0997093308cf086b080707d807aa077c074e072006f206c4069606800652062405f605c70599056a053b050d04df04b104820454042603f803ca039c036e0340031202e402b60288025a0244021601b2014e00ea00bc00a60090007a00640000) else (0x5c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187103781b40a30207f03881bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce04ffe071037819f881bc0d604ff206902480a7a40e2069014f10348124053d207903881a7c81c40d2029f20710348127c81a40ca029e206903280a7c81a40ce029e206903380a6c2149b084a6c00e004001840bc05c02c0142c00e004001840bc0580280082c00e004001840b80580280083840c205d02ce102e8164043c206102f8087f817c09e01ffe05f02b813ff81840be04fc205f02b807ff81840be057c205f02b813f0817c0b604fc205f02d815eb80dc03e01740b40540260073740fa05d02afd02e815403bba05d02a8137e81740aa04ddd03e81840bbf40c205d00efd030817409bba06102e8157081740aa01dfa06102e8157081740aa04dfa06102e816f081740b604dc205d02d8157c81840b2019d90308164093840b204900cf90308164093e40b205500cd902a8124033e40b2055024ec81840b2055c205902a8067c81840b2055,0xcd70c730c0f0bab0b7d0b4e0b1f0af10ac20a940a660a380a0a09dc09ae097f0951092208f408c60898086a083c080e07f807e2077e071a06b606870659062a05fc05ce05a005720544051604e804ba0456042703f903ca039c036d033f031102e202b402860258022a01fc01ce01a001710143011500e700b9008b005c002e0000)))) else (if page < 8 then (if page < 6 then (0xbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd03e81d40bbf40f607502ec081fc0fa07bbd03e80fc07b03901a80b403afb03f81ec0b7fc0fa07b039de42e3790abde42ab790a4de42837909bde426b79097de425379088de010007903b01d00d005801c5e01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7f03b815c06ffc0ee06701bf903b815c06fee07f03c81dff81e40ee037fe07903b815ff41ea07d03add01e807c03c01d40e406402a7a81d40aa035ea06502a80d7d40fa07502afd03a815406bf40ea06501afd03a81940abea07903a80d7d40f207502af903a815406be40ea06501afa81f40f2075fa07903a80d7e81e40ea055ea07302a80d7e81d40e6035f207503980d6e2161b8855ee2155b8853ee214db88526e2141b884dee2135b884bee2129b88466e2111b802000e206e03601a00a0030b803c010007103701b00d0030,0xc200bbc0b580af40ac50a970a680a0409d509a70991097b0965094f09390923090d08f708e108cb08670803079f073b06d706730645061705e905ba058c055e052f04cb049c046e043f041103e303b503860357032902fb02cc029e02700242021401e601d001ba01a4018e01780162014c01360120010a00f400de00c800640000) else (if page < 7 then (0x6a02d013009504902100296a09904a80566412a08500aea826412a085b504c825410baa09d04c8256d413a09904ace826412a085d0058028012208e0460222c01400910470230110010d0058028012208c04400434412208f008c8823c112011d1067824411f5c09e048023c11408600767027812008f045021801d9c0ae048023c1140860076702b813c090047822801d9c0ae04f023c1140860076782bc11e00fcf057827c11f9e0af047821f3c13e091047d7827c12208fa904c8224013920a904c822724132089042d48264112085c904c822410f52099044821f24122089043c04102071020c04102071030c081c40c20418103c81840830104081e40e3020790388106040f2071030c0410207d038c081f40e20418103e81c40c30207d03c8186040fa079038c081fc0e20418103f81c40c30207f03c81c6040fe07d038c081fc0fa079bf85c7fc0fe06f02fff03b81bc07ffc0ee06f02fff03d81bc0bffc0f607702fc081fc0be03fbe85e6fa171be8556fa14dbe8526fa135be84a6fa111be03f010007d03d01d00d803c,0xc730c1d0bee0bbf0b900b610b320b030ad40a7e0a2809d209a30974094508ef0899084307ed079707680739070a06db06ac067d064e061f05f005c1059205630533050304d404a504750446041703e703b80389035a032b02fc02cd029e026f0240022a01fb01cd019f01710143011400fe00e800d200bc00a60090007a00640000) else (0xe90548224053d20b905480a6e4152089014f482c4152029b10548224053720b105480a7a41520a5014d48294112029e9054829c053520a704480a6e41520a7014d882a414e029e605b02b81500a7051021ad815c0a8053828810c026e605b02b81500a7051009b9815c0a8053828810c026e605b02a014e0a2043009b9816c0ae053828810c026e705b82a414fce0af054829ebc1520a7043db82bc1520a7e405a02a014a0a2042009384142091010e08284122021e10508264043c20c1050826784142099048f0830414209dc10508274123c20a104e82668413a099048f0828413e099dc05e028013a0940460073601700a004c8258128088b8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400628413209500ccc825c12a019d904c825c12bb20d704c825f5816c09e04c025c124086b604f026012e092043005b5813c09804b824810c016d605b0278130097049005b5816c09804b824810c016d605b027812e092043005b5c13209700bdb826412e017d705b826412f32097043805f5c132097043db826412e0879f04c825c02fae09f04c825edc13e09904bcf826412e087d405a02701300950490212d013809804a8248108014d404e026012a09204200535016809c04c0254124014,0xf680f390f0a0edb0eac0e7d0e4e0e1f0df00dc10d920d630d340cde0c880c320bdc0b860b300b010ad20aa30a740a1e09ef09c0099109620933090408d508a60877084807f2079c074606f0069a064405ee05bf05900561053204dc0486043003da0384032e02ff02d002a102720243021401e501b601870158010200ac00560000))) else (if page < 9 then (0x3fc17e09f01fff82fc15e03fff05f82dc13ffe0bf05b82befc16e0af04fff82fc1760afff05f82ec16ffe0c105f80ff0417e09f01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057e082fc1760afc105f82ec16ff80c005e82e816809c01e7c03001720b605a02a0071f00c005c82d815009801c7c03001720b40540260071f20b90548267e41820b901ce082e4152099f905c82d4073f20b905a8266e416a0a904cdc82dc152099f605f02e016e0b205300dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0a701bdb829c12e037f705b829c12fee0bf05b825fdc17e0b7053df82dc14e097bf05b82cc12f7e0b7059829ef01700b50590290128034f405e02e016a0b205200d3d01780b805a8290128034f205d02d81680b3051024ae816c0b40598288124032f205b02d01660a204900cbc81740b40598288124032f205d02d81660a204900cbcc1760b3019f982dc166033bb05b82cc067e60b705a82cfc01800b105702a0120030ee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbbc17e0af047df82bc14e02fef05f82bc14f7e0af053823fa01700b00548298148088,0xf1a0eeb0ebc0e8d0e5e0e2f0e000dd10da20d730d440d150ce60cb70c880c590c2a0bfb0bcc0b9d0b470af10a9b0a450a1609e709b80989095a092b08fc08a6085007fa07cb079c076d073e070f06e006b10682062c05d60580052a04d4047e042803d203a303740345031602c0026a021401be0168011200e300b4008500560000) else (if page < 10 then (0x37c19e0c7047f7833c19608fdf067832c11fc20dd0688337b01b80d0066832818804cec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804ced06e833418bba0d10668137741a20cd062e6832c18a08ded066832c18bd40da06703301960c20456d03381980cb0610228095d40ce066032c18408a0257503681980cb0610228095d40da067032c18408a0256d833419604beb06d8334197b60cf066832fa01b00d00648318188088d8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8324093d20d10648127a41b20d1064f4832418a049e9068832418bd20c90638317981ac0ce064031c184086e606b03381900c7061011b5819c0c8063830810c046e6067032018e0c2043011b981ac0c8063830810c046e606b033818e0c2043011b3c18e087023eb833c18e047c9063821c08fce0c9063821f5c1920c7043e7832418e047cf064831c10fce0cf064831f5c19e0c9063f203501980c80628308089a80cc06403141840840227203301900c50610210089c80d406603141840840226a831410a045cd062821408bca0cd06282175419a0c5022e4831410a045e5064831410baa0c90628217341920c5022e6832418a085d5066832418b820be05e02e01600a00204001820bc05c02c0140040,0xfde0faf0f800f510f220ecc0e760e200dca0d740d450d160ce70cb80c890c330bdd0b870b310adb0aac0a7d0a4e09f809a2094c08f608a008710842081307e407b50786073006da0684062e05d805820553052404f504c6049704680439040a03db0385032f02d902830254022501f601c701980169013a010b00dc00ad00570000) else (0x1c00df06d035819c09e02f7f837c1b60d7e106f835c19fc20df06d833f801ba0da06a033013805cfc06e83681a80cc04e0173f41ba0cd04efe83741aa0cdfd07083740bbc20dd0668177f41c20dd066f083741aa0cdfd06e836c19bfa0dd06d8357841ba0db066fc03801b20d606a03200b1b20c904c8167841b209902cfc83841b2099e106c8324133b20d504c8167e41b20d504cec8354192099f906c835c133f20d906b8327841b20d704cec835c1aa099f706b831c12fee0df06b825f7c1ae0c704beb834c18e097f406e03601aa0d20620153d01b80d50690310128054f406e03601aa0c404a01535418a09502aee835412a055dd06c835418be40da06b03501a60c20496d03581a80d306102480a5e40d606a034c1840920297903681a80d306102480a5e40da06b034c1840920296d835c1aa0d3f0070034419c0c80480143841a2091028f883841a2051f10708344123a20c90488147841a20c9028f08344192091f10708344193c20d10668147841a20cd048f883841a20cdd10668324123c20d10668327841a20cf048e8833c192091e1068833c193a20cf0668247841a20cf066f0837c1a20cfee068033c1940c6047013bb81bc0d0067831811c04e,0xe090db30d840d550d260cd00c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc0766071006ba068b065c062d05d70581052b04d5047f045003fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db00ac00560000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x3e41ee0e903cfc83dc1d20d98083e41ee0e9f907b83d41d3fc0f707903981ac0b603b7b835c16e077ff07b82dc0effe0f706b81dfe41ee0d703bfc83dc1ae0b7f907b839c16ffe0f907b82dffc1f20f706bfe03d41e40e406a02d00e9fa0f507282d7e41ea0d503afe83e41ea075fd07c83d41abfa0f907a8397f41ea0f305afc83d41e60b5fd07c83d41e70007883b81d80e805801c2000f107703b01a00b00384001e20ec0740340160070f107483440e30107883a40e3e20ed07481c7c41de0e9038f7833c15e06fff07782bc0dffe0ef06781bffc1de0cf057f783ac19e0afff07783ac0dffe0ef07582bfc41de0af037f883bc19e06ff1077833c15ffe0f1077833ff01e00ed075039019806cf807803a41cc0e406401a3e41d20c9054f883a4152069f10748324153f20f107481a7e41e20e9054f483941920a9f90748394153e20e907282a7a41ce0c9054fc83a41ce0a9f1074839c153c20de06e03601a00a00304001c20de06e03601400608003841bc0d806802800c10107083441430107083641a3c20dd0688286020e106e8366020e106f8287841be0d1050f0837c1ba0a18083841be0dd,0xd520d230cf40cc40c950c3f0c100be10bb20b830b540b250af60ac70a710a420a1309e409b509860957092808f908a2084b07f407c5079507660737070806d906aa067b064c061d05ee05bf05900561053204dc04860457042803f903ca039b036c033d030e02df02b00281022b01d4017d014d011d00ee00be008e005f00300000) else (0xff05482440fe029008fc82a41220790148047c415209103880a4023de0a904881bc052011e105482440c2029008e682a412204d01480472415209102480a40238e0a9048811c052011c10548244082029008df82a412203f0148046d415209101a80a4023660a904880cc052011a904c8244052019008d4825c12202900b8046a412a0910148054023820a9047810405200fa904c823c052019007c041fc0fc07c03801800808083f81f00f007003001010107083041030107883841030107883841830107c83041030107c83841030107c83841830107c83c41c30107e83841030107e83e41830107e83e41c30107f83841830107f83e41830107f83e41c30107f83e41e30107f83f41c30107f83f41f30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fbfc1ee0bf03fff83dc1de07fff07b83bc17ffe0fb07b82fffc1f60f7077c001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f506e82f6020fd05e81f7f81f60f2075036817407aff07d836c0f7fa0fb06d81ee000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20e906c81e6020f907481e6020f90748367e41ea0e903cfc83d41d20d98083e41ea0e9,0x100c0fc30f7a0f310ee80e9f0e560e0d0dc40d7b0d320ce90ca00c570c0e0bc50b7c0b330adc0a850a550a2509f509c5099509650935090508d508a508750845081507e507b50785072e06d70680062905d205a305740545051604e70490043903e2038c0335030602d602800251022201cb0174011d00ee00be008e005f00300000)) else (if page < 14 then (0xcb06482a4096049014f8831415207102280a7f41820a903e8104053f60c105481ec082029f906082a40f2041014fa830415207502080a7c41820a90388104053ba0c10548174082029d906082a40b2041014ea830415205502080a7341820a90268104053920c10548124082029fd05f82a40fa03f014fc82fc15207901f80a7c417e0a903880fc053920bf054812407e029c105b82a4082037014fc82d415207901a80a7c416a0a903880d4053ba0b5054817406a029c505a82a408a035014fe82cc15207d01980a77c1660a902f80cc0539a0b30548134066029c905982a4092033014e082cc15204101980a7f415e0a903e80bc0539a0af054813405e029ff05482640fe02900cfe82a413207d0148067ec15209903d80a4033f20a904c81e4052019f705482640ee02900cfa82a41320750148067c415209903880a4033de0a904c81bc052019e105482640c202900cef82a413205f01480677415209902e80a4033aa0a904c8154052019d105482640a202900ce682a413204d01480672415209902480a40338e0a904c811c052019c5054826408a02900ce082a41320410148066fc15209901f80a40336a0a904c80d4052019b3054826406602900cd782a413202f0148067fc15209703f80a402ffa0a904b81f4052017f9054825c0f202900bf882a412e071014805f8415209703080a402faa0a904b8154052017cd054825c09a02900be482a412e049014805f0415209702080a402f6a0a904b80d4052017f905482540f202900af882a412a07101480572415209502480a402be20c904881c4092011,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 15 then (0x1f807c005fc022c0f1f0078005f8022c0e1e0070005f0022c0c1c0060005eb0158017a808b02a6a01500179c08b02766022c0999804c005e4022c09190048005e1822e2c0878600bc004581030008000bb604580dad806c00bb404580d2d006800b8b011d1802e3005c80040017fe0fd05481fc0fa029fd07c82a40fa079014fc83c415207903880a7dc1e20a903b81c4053ea0f105481d40e2029f907782a40f206f014fc838415207903080a7c41c20a90388184053de0e105481bc0c2029ff06e82a40fe05d014fc837415207902e80a7c41ba0a90388174053f60d505481ec0aa029f906a82a40f2055014fb835415207702a80a7c41aa0a90388154053f20d105481e40a2029ff06682a40fe04d014fe833415207d02680a7e419a0a903c8134053e20cd05481c409a029e106682a40c204d014ea833415205502680a74c19a0a90298134053e20cb05481c409602980832415208102480a7f41920a903e8124053f20c905481e4092029f706482a40ee049014fa832415207502480a7c41920a90388124053de0c905481bc092029e106482a40c2049014ef832415205f02480a7741920a902e81240539a0c90548134092029,0xdad0d8b0d690d470d250d030ce10cbf0c9d0c7b0c590c370c150bf30bd10baf0b9a0b850b700b4e0b2c0b0a0ae80ac60aa40a8f0a7a0a670a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036d032402da0291024801ff01b6016d012400db009200490000) else (0x3e015c0780177002b80c002ed4057015005d9c0ae02700bb3015c04c0176402b809002ec0057010005d680ae01a00bab815002e0147f028c0fdfc07e011fe028c0f9f807c011fc028c0f1f0078011f8028c0e1c00a3030700180047ac056011ea028c0a9a8054011e7028c09d980a302664028c09190048011e0028c08180040011db028c06d680a301a5a00d00475c0a30177f024c0fdf809303e7c024c0f1e009303870024c0c1ac09302b6a024c0a99809302664024c091800930205a024c06926023fe04801f8021f809003e0043e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc04801300219009002400430c120010900218043001200400085b024006c010b404800d00215c09001700428c1200109001180424c120010fe03f002ff011607c,0x99e096f0940091108e208b308840855082607f707d507b30791076f074d072b070906e706c506a30681065f063d061b05f905d705b505930571054f052d050b04e904c704a504830461043f041d03fb03d903b7039503800351032202f302c4029502660237020801d901aa018801660137010800d900aa00880066004400220000)))) else (if page < 19 then (if page < 17 then (0x19c0cc0270133f819007e0247e03200f8048f806401e0091e00c80380123801900600246b03200ac048d406401500919c0c802701233019004c0247f01f8087f80c303e7e01f0087f00c303c7c01e0087e00c30387801c0087c00c3030700180087ac056021ea030c0a9a8054021e6030c099900c3024640120087fc0c003f0103f018007c0207c03000f0040f006001c0081c00c00300103581800560206a03000a8040ce0600138081980c0026010320180048020618300081800430207f02d80fc036fc05b01f006df00b603c00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006d800b602000dbf816807e01a7e02d00f8034f805a01e0069e00b403800d38016806001a6b02d00ac034d405a01500699c0b402700d33016804c01a6402d0090034c305a00d2d0086034c005a01000696c0b401b00d3f815c07e0177e02b80f802e,0xac90a9a0a6b0a3c0a0d09de09af09800951092208f308d108af088d086b08490827080507e307c1079f077d075b0739071706f506c6069706680639060a05db05ac057d054e051f04fd04db04ac047d044e041f03f003c1039203630334030502d602a702780249021a01eb01bc018d015e012f010000de00bc008d005e002f0000) else (if page < 18 then (0xba02100eed816eec0773e01f9d00edb01df600bf802fa00b8d006cd00680166804401b100680165802eb005f802f40171c04e0079c02e0078e00f003ce00f003c500a80162803400b0e00785002d801f8017811bbf771b6f621ac7f81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fe07001f80c1f80e003e0183e01c00780307f03580fc056fc06b01f00adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804c,0x91408f308de08c908b4089f088b087808660854083f081e07fd07de07ca07b707a60795077407540733071306f206d106bc06a706960686066e0656063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xfa071036f10368197e81b40d7c40da06bd604b015fb03580af781ac057ec0de06bce047013ef033809fa819408be6073eb035f28197d816c097ec0be05bbe05b025df02d814e9810e3810e2810fe80f403bf407a035fa04101ec101e80d7e80f40770407a03bf603b015fb01d80cfb01980aff01d80cf880c4023c4082031e2031014e2029008c101880a7880c405f880bc023880bc053da06dbd01ed880c768037680f7d006ed012ca00df404b88097680aeb006fa02bab015eb01780ae9404b94052025a404a005d4052025cc0473808ef80fc03ff807c01f7c04201ffc04201f,0x70c06eb06ca06a90688066706460625060405e305c205a1058c057705620541052004ff04de04ca04b604a204810460043f041e03fd03dc03bb039a037a035a0339031802f702d702b60295027502550240022b0216020201ee01db01c701b401a1018e017a01670154013f011e010900e800c800a8009500820061004100200000))) else (if page < 20 then (0xe50548296a414a085b50548296cc147560a3a7051d2828f7c17e09fdf04f823efc13e08fdf04f825efc13e0979f04b823f7413a0959d04a82376817409e04e0248115b60bbdb045ed824eec127b609fbb04fed8276ec13b3a08b9d049cf82774c1276609397049ca824f3413a08dcd04682167411a085cd04882364411a0858b005e5822eac1171e08b8d045e3829c10f8e097043d3825c10f8e08f043cb823c10f8a095042e2823410b2a08d042e1028812408a04302130c10f4608793043c5821f0c10b4608593042c582161c10bec0e6033ea073019f5039814fe81b409bc40da04d,0x71c06fa06d806b606a1068c067706620640061e05fc05da05b8059605740552050904f404df04ca04b504a0048b04760461044c04370422040d03f803e303ce03ac038a036803460324030f02fa02e502d002bb0299027702550233021101ef01cd01ab0162014d01380123010e00f900e400cf00ba00a500840063004200210000) else (if page < 21 then (0x7683ac19bf60eb065f783ac157de0eb065f3831c14fee0e7053f7839c14fee0e9073f783a41cfea0e5062f6839418bd20e5062fa83a41cbe40ea07303901840a2f3073f2828f94187d60e5fb06d832fec1b60d3db069832f7c1b60cbdf06e836f4c187960c3c7061e2830ff417a09dfd05e82d6f416a09dfd06082f70417a09dc105e82d7f417a0bbc105e82efec1760abbb05982afec17e0bbbf05d82aefc1760b3f10588247c41820b1c10588247c41620a9b10548247041620a9f105882bec415e091b105782a7b01780b00550290119da08ded05ede82369411b7a0a5ed058d88236f4163620a5ab046de82afac1760abeb05782aeec15e0ab,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05d405bf05aa05950580055e053c051a04f804d604c104ac049704820460043e041c03fa03d803b6039403720350032e030c02ea02c802a6028402620240021e01fc01da01b80196014d01380123010e00f900e400cf00ba00a50090007b0066004400220000) else (0xf907a83a81cc0c205a828af80fc04001f40e806c02e0096000ff07d03d819e0be03f5e02e016a0a404980d3e41e20e106102f81700b50578288132092048822805c018b0038010006102f01540a004d024c001fa0f707a03cc1700b503e00d2900c803401840ae05002781240110007f83e41d00d806b82e00f1dc0d806102f81700b50578288140099049022811002e00c7702f815e0a604700ba500a803400c005202600880174014009104702200216007001f40e206102f014009a020a403200d005702a814009a0490236c03581700b605a828013a099049006002d4c07403601920c604401b00b8055028013409000cf806082f817009903c01800800340177b03781b00d7067830816a0a2050826412a092045015bd81bc0d806b825810e056023ec035c1840b805a82881400990490244114018f007782b80de04fd806b83081700b5051028013209204502200313f03901a80cc064021008bfc1800bf02000fc06f820af05181f0083d00b005182200512906401a00b00500248110011a809c04c025412408402a8067c01820af05181f3f41ba0d505d02781380920455e01f008003c81a00aa03801a80678419e0c1058024411c08c0087e83341780b00518246680b403a00e006a03200a7f83f41f609e04e0248115f40be05e02ec1640aae406a033018a0c2042015409b1105a02600e803801b80d404e0240100064028008b803c010007f03881ac0a0030b0038010006102f01540a0020be05802bc1540a603f81c40df0007c83841b80d006082640c1a80b4051827012bfa0e106e82e813c0920456a02d013809504902100aa035bf03f810007f03b01b80d603e015cd816c07f03c80f8070037013005a6c0b603b00f807003701780a402d1107802000e206e03601400614806401e40d0057028013c0920089981c80d4066032010804540060010407c03501800a40410007883a01c20cd05801c3b81b40be05802bc14c09e04e024805df80ea07203841a20c905e02c01540a404e02401140840360032f00f804001fc0f207403400dc06bb80d0066832818804cfb079834fec1ee0f3f507982cfdc1ea0f3fd0768337c41da0cd,0x18b4185e17fa17a3175a169c162b15ba154914e5142713de137a133112c0124f11c5112010a30ff20f8f0ef80ebc0e250dce0d850d490d0d0ca90c460c0a0ba70b360ad30a8a0a3309dd09940931088c082807c4076106fd06c1066b06080597052604b5045103e00389032502ce02510186011500cc00aa00880066004400220000)))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then (0x1e00a803881b00d005002780e006e03001780a40112e08a04200dc02f9c0ae04b823c11408602780bf1814c096047022010ff00f004001e40ec07403881b00d005001c00c2520f803c81d80e806802c00e2000c105a82c01400990204d41a807402e01600aa04400a7883841400910460220021fa0f906082e01600a00204001820b8058028007a035ff07c83dc13c097049021802dc00cc06002000e206102e016009a04402080e0060020f007002000fe07103601840b805802b814006002fbc03e010007903a012407002900ce6027012008d0450213c81ac0d4069830812405702aeb832414c099047022010f3009704380dc030017f905e02e81700b605a829014409404900d00650007f83e41ce0d806482e00f14806401a00ae0500248110011dc0de068033c1940ae04f024011404e0178046e008003f81f40e20500278124053fc0fd07a03c01c00cd05e027813809204501fc0f807603881a00c2058028013c061e00e004001f40e206e03081780b005502800c2f80fc04001f40f406c02a80f2c00e004001f40c205e02a8140093c80d4064031418408402a8126000e106f036019a0a00307803800fa07103081540a00490148082000ff07e83e41c20cd05a827813809204578038010007f03881b00c2058028013c060020f007002000e206c03081700b0057028013c06002fbc05c02d414809403e81d40aa034d306382d813c097049005bd01aa0c205f02f01700b505802bc14409704a02481140340177d82d81660a204900caf81600af055025c12208701776033c19a0ca064823010a04c8003fc1e20ec06d833c19a0be04601f80996007002000c205c02b81540a004ff0054024010007103601400920300148098040011f00570240100071036014009e0300178098040011a703380dc06102b814009e04600776037019e0cd0620230099d80dc066832819208c02674036019e0c90618130091e80bc05c02d413208501a6c03401920c604401c40d2029f007002000fe07103601840b804f0180083b819e0c205f02d41600af052828812408a0177802b815009003881a00a004f01780a404c0200088022e20ae04801b80a0030017809804001100752419806c02e014009a04400678832012207102e016009a04902200a4023a00cf06102c01440a004902441140880085801c008003081540a004d02480829a09002800c002200e0060022200cf057824011e0500180044018008d8067832418e0c205c02d816a0a204f026412408a00c005a980c906282140d805c02a814009a00cf004802000e206c02801240520200088033f41f20f507503981840a2,0x1de91d451d091ca61c5d1bc61b621b0b1aa71a5119fb19a41941189017ec177b173216cf167916301599153514d1143a13c912bd122611c2115110ee1097101a0f8f0ef80e540de40d8e0cc30c7a0c170bb40b290ab80a14097008ff08a9085307fd07a7074406ba0623057204e7048303f9036f02fe029a021c015e00e000560000) else (0x1f20e106082f01520a00207703b415e0a604700bbe41e20e106682a40e149060020008203c01c00c0041e00cc04001f40d006102180c2e00f004001f40e206802800c2e00f004001c40d806802480c0023ac0d13fe0e106e03601a00a00305341f808003e81d00d805c01e5c416807401e00e006a02400a4001e20e806802f40e1f20e1060828013209404380638419a0bc0500274129e00c804001c40d806802c0140086030f405e02e016a0a904a00d2000f907383601ae0c905c01e3f41c20a004e825011801cec075037019a0c4061027411804c0257c83c41ca0d506202900c9fe0f107603a01c20b005781c29a06c01e00c005402400653019805c02801340940449a83c015009004001c40d805001c00c005e0290120080022008fd07c82f01700b50518252f01700a304a00d2800c004001e40c204101f00c0033fe0fd07d03b81c20cf05b81fbf41e60bc05b82d4152034d806b83541840b805102801320920450220031b00d706082e013e0990440062000f907b03a01920c104c81e3541920ab04c822010b4c06601b00b804d02481100230007e83841b00cd06482800c1fe0e106f82e813809204578030012008003881a009204101c00a40400110044001e20ee07603841920b0054f883841600a00488238118088f907883b81d00e106781c30815e0a905282881400990490244114010f107603a019e0b005782440e1fa0f107403401820b00387c83d41a807d03a8152000fd07d038419a0bc03e7802a0120071034013c07003001780a40400110046b03381900c7061022408dd00c205c02dc1600a9051024811408801444012006902800c00520250100047c015008003f81c40d806801c00dc06002f0148092000fd07d03d01b807cf005a82c013208803c81c00d2049a603300d806102d814009e04d0065c01e007903881b00a004902080c3f41c20de06c0340140060d8068032418c0c40548123801a20c004001840b805802080f0070020008f0030010006102e01600a004101e00e0060020a603f41c20dd066030c0d80500248032f80fc04001f40d806b02e00eec00e004001840b6058028013c09b6007002000c205c02d81600a004f8c02600c204901c006402c0110047883841820be05e02e01600a0,0x19b91963191a18d1186d180a17a61735171d16c7166315ff15b515521509148c143613d2137c12ff12a9124611ef119810cc1076103a0fc90f660f100e790e160db20d690d050ca10c4b0ba70b430ae00a8a0a00099d094708fe08a7080307ad072306b2060e05c4055404e30472041c03c6032f0298021a01b6014500d400630000)) else (if page < 25 then (0x66031ce36307e34306e0e2e9e0c2e8da62bfc5a219c32205c0a1f1fc43bbe386cfdac1f0078aa80860420018009e00e003f81c40d806102e01600a004f01867832415e0a00488220021a80c105f82b80fc054014809fe41780b505482740ea015e106e035c19e0cd05002640c12e05701b808203001780a803e011e106e035c1aa0cf06682800c1b80d00618133701a00cd050025412208c0428130021b80d006103041440a004e82440210e06782bc0de04e00f003c014006bf03f810007f03d01b80bc037a004001820bc05c02c014008001e00d4032011ff070835c1aa0c105002740c17c07e02000fe07d03a016c0ab820bc05c02c014008103e81c7e01820b903c00e406bf00f007583a4190068e806102e01600a9051027411a028e106a82f016a0a004e82330417e09001b00b8021820bf05a00d806802e9d0468218021780b805a829012807d03c81d7fc1de0c803881bc091c20d505c028013a0990440063fc1dc0e1067833418c08e027600260100055024810407803500c80476016e0a9050026411008700c5501a807d03a01600aa04d0248053e01e008003c81d00e206c03401600a003801867032018e0c2053821809e0499a03c016807403801540780380120067f41aa0a004e82501193a09502a00d0031a00a905002741320910087803300fa06ddc06c035418609402a5c01e007d03c81c40a004902080c3a41980c8062830810804d024f203301900c5061021009a049bc03e010007d03c81a00aa04901c5202200c804801a00a004f025812408803000880300114c06601b00b80550268124023c80b4054029414408901267027412008f044813c023b80d8068033c19a0c906202441180880260120021d00dc068033c19a0c906202441180880260120021d00dc06683241880a904882301100870260120051aa0cd05482501180880428013a01b00d0064831010e048,0x15a3158b1573155b1543152b151314fb14e314cb14b4149d1478143913af135912f612a0123d11cc1169113a10bd104d0fdc0f780ee00e7d0e190db60d6d0d240cb40c5e0c150bcc0b9d0b3a0af10a8e0a2b09ae094b08da084307e00762071906dd06870658060f059e053b04d8046703b5035102fb02a50201015d00b900560000) else (if page < 26 then (0x33012408a0430210099820bc05b82d415e0a002070837c16805602700d3e01a80590248066d3830013a0420204d016807d02a80e006a02400ce082e40f2039aa03901a80cc06402100e805c02b011002a1e0aa03500e805c02b011002ae20e603b01b80d0067023009b9010807403601a00ca0440120050018008002de41c807403601a00ca0440124201b008803c01800a8048014006002000b7d03600f006002a01200322206c01e00c00540240065240d803c01800a804800cbc81b007803001500900197103600f006002a01200322209e02f00f804001f00b003afa086023009802c00e004001e9a086023009802c00e004001e22086023009802c00e004001e92086023009802c00e004001e6a086023009802c00e004001ee2086023009802c00e004001efa084022009002800c0040016ae084022009002800c004001622084022009002800c004001692084022009002800c00400166a084022009002800c00400165e084022009002800c0040016f2084022009002800c004001652084022009002800c0040016e2084022009002800c0040017ba1c782f017003c01c6cc33d053009a4c116c1bc05ecf06260a401249907703b00dc06cc4811c08c0440038018008ba45a7051027804401eb5458104e0072d415fc13801caa808a0420028009550114086005001bb51d041e4072e060ea07303900d406603274038b83980cdc58dda0e403265e31a8300081980c6e0ba01d63830782d00699841900c2024010b451984184042d1065f061010b5983580adbbc1c0060db60da02d6b306a0153b583f80fddac1f807cdd86c5db46b3d6468b,0x12b21269121311ca118e114f10eb10bc10320fce0f6a0ed30e6f0de50d8e0d370ce00c890c320bce0b6a0b060aa20a3e09da0976091208ae084a07e60782071e06ba065605f205a705760544051304d4047c043003fe03cc038d034e031c02c30291025f022d01fb01c9018a01580126010100dc00b70092006d0048003000180000) else (0x3fc1b40c105f827012408ada06082fc15e09c049022b981ac0ce063830010a040fd076034019a0c404601840ba055fd06e03601aa0d206201e40ea035de06b832413208703f81e40ee056f906c02d41400990440214031a00bd0500244110010d806082d414009904402140317807c02000fe07903a015c0aa038e606b033818e0900430043f41f20990480214068010c405a8264122088042c001fa0f9076035417e0bc04f027012408a03e7f83f41f20f407602f013c09c04902280f90007e83e81e80ec05d81f35c1920b804c825011008700c4c825c12008702b00438019c0ae04f023c1140860307503381980cb061022809e04de805c02c01520a30444001fa0fa07a03b00f803df807002000fe07903401840ae04d01c0083f81f00e006002071016a094048822010b7e0bb05b010407fb00d706803241880880438123401600910458220021fa0f106082e01600a00207c82e416804101ce783241840b0051028012409104502200219c0c8057027811e0860244001fe0fd07a035417409e04e024811407cff07e83e41ea0ef073030815e0a2d406602d00e805c02c01540a004d02200f007003500a7f83f41f60e60720308145d00d80680324140091044021c0900108003fc1f40f606f02bc11e07ea003000c204101f00f0070030f006b826412e07001b7f83e41ee0ea0720308145ae0b8050026412808800c6b02d813c09704802180214105b01d807c03801b809802d69c19009e03f816809004101ffb83a01b00d7064831012e08802462029012808c0440216000ff07883b01ce0b005481c35c1920b805b828013208800c6082f01700b005001fc07e02fd806082dc140099044021c031ea0e504a0230110085ff07e83d01d80dc05e01f2820e004001840bc05c02c0143e016808003c81d00d005801e00e006a02400a5e01f008003f81e40d006102b80e3f41f60e6072030814409e04e0248115d00d7068033c1920990440123601a00c90618220091ae0d006783241880990440123b018a0bc05802a810bb00a004c824c110018fe07803bc19c0ae037480218108010,0x17fe17a8175216fc168c161c15ac15491500149d142c13d613801337129f121511be115b111210af104c10030fac0f220ee60e9d0e610dfe0db50d5f0d230c990c430bb80b480a970a4109c4096008fc08b3085d080707b1074d06e70677062e05ca0567050404a104580402039e03070296021901b6016d010a00c10078002f0000)))) else (if page < 30 then (if page < 28 then (0x2aa044012008a028013c0600200088028011c20c9058028012208e046022330169c1740a204f010407e03701155404500a402200a004d54045002800c004a082d00e803c01c00d4048014d00580244118088017803c00ffe0fd07b03b81bc0be03f5e01f008003c81d80d005801af7037819e0cd063023809d7007801f40e20680308140061b00c505c028013208500c6683141200490228042e00f004001c40dc0680285d82dc1600af053023805dc0c0e406a03301935419a0c906302641220880247c03801a80c805c028013209404401600310007e83d01d80db05e01f33015fc1740a204f02700451004801400400110070022c00e003e81840bc0580280083a01840b805802a414c0a4051026412408a9702fc15c06e01b80c005e0290077782fc1560a20457f03dc0fc07903bfe03b01c00d4068033418809c0460170099700a004c824c1100188902400600217c07c83d416a08003e81b00b803ccc06401f40da048be03f01f00e406a02e016a09904282000fa0740360170069f80f807203501780b805a826410a07401a7d03781b80db069032be01800b605400e7e01800b905400e7001720a803c80e6680b403e815407803801a80a40296ac1840a202100e8045f80b404001f40e806c02e00f00700350120053b81900b0055029811c04801b80a404ff20d706402f814c09902400dbe41ae0be05c02dc14c09901b61022810c084021fb833818e0c004b8214081b00d006102e01600a205002641240910450060021e20e106102881320920488230114010bc03e010007903a015c0aa03801bff83c41d00e1068033c0e18e418405a02100ea000ff07e83d81cc0e406f030817c0a203f7f83f41820af05001035c1920b7054828013208800c7e03e01ea0e406a02cc0e93405a01f40f203801a80a4029fe0f1076034019e0c105801c2520b403e81e4070035014805354148099046022010a045bc03e010007903a01a00ae038ce06102b812e08f0450218109cc0b605702a014e0a2014d3019806c02e013c09a0440066102cc1140860426c02dc16a09904a022010e018,0x17f217651702168f1643160415a0153d14e71483142d13c91373132a12d3127d123e11db115110fa10a1104a0fe60f5c0eeb0eaf0e730de90da00d710d000cc40c050b7b0b320af60aba0a7e0a0d09c1092a08ad084a07e707ab075506b1063405c3056d052e04a3045a03f703a1033d02da0276022001bc01590103009f00630000) else (if page < 29 then (0xff06782dc15e0a6017003f3c1920c205b82981440990490238114087f007481c00d2029ff07702ec1600af04700baf00f804001fc0f2074034015c0ab0007e83e81f20e606e03081780a203e6c03081780b805b82d41520a7051026412408a01a0062800c0040010406a03001480835816c097049023c0ae037d505202641220880428116980f006601f40c205002681100194c06601b00c205502681240239e0cd06102a41440a00490244114087d7068033c1920c406102881320920450123c01d207903801a7f01f008003e81e80f207603a01b00b003c01c70307801c2e00f004001fc0e2068030813e680b403a015407803801a8017e81dc0eb06502f6000e106e036019e0a00305f81fc08003f81d80e206102780fbe01e008003c81d80e206c03401600a00380187f03c010007f03b01c40d806102780f8061c0c2e00f004001fc0f20720388140061fa0f106082e01600990308084023d00d806803241700a004c822010a04800c5c40d803c01a80c0054011002ff830416a0b00500264081820bc05b82c015e0a004c8103f41ba0cd05d027812408a8003fc1820b705002640812e05701fc0e203b01800bc04daa0cd0520264118088042f00284122061010f0028412202100c7083341820a004e8253c41d20a803480a3401600a0048822010a010b804001e20ee076034016008003701b00a0030a483300d805c02681240880118802400a004901800bc02200c003c001820be05c02800810007e83d01b80a0048823811007c0086082f816a0b005002640817c07e02000fa079036017006b4806401a00c20570280124010007f906482dc140099044021c0315fc168034aa814806402280d0058028013c09a0490050023f01f008003e81e40ec07403601a00b805801e7403841920c404c8244110048aa808a02480a40140098802400a00490180080022005d506202a41320910440217c018009004001c40d005002080e006002000880222206801c00c00520260120023001420910208087101620940440216000f1076038419e0af0384001f20c105b82c015e0a00206ee06602e813c09c0267c03c010007903a01c40dc06c0340160070030be03f010007d03a01b00b603c,0x193818e21858181c17c6175516d7162615c2156c151614a5144113c4133a12fe1267124211de117a113e10e710760fdf0f550ed50e650ddb0d770d210cbe0c680c110bad0b570b1b0adf0a960a5a0a04096c09080897084d07cf0779071506a40641061c058204eb0488043c03d8038202de027a023e020201ab014700fb00640000) else (0x1820b705a82c013e09902070835c1840b805a82881400990490228110018b803a41920a904001c409a011be05e82c015e0a604700bb77169c1840a202d010807402200f5c01d20c905482000e206c02800c3a01c20d806683241100850246683241840a9051025012408a042f083241820910460220021b40c105f82bc138087ec074837019a0c90460130093b00cf06683241880880438122220c50420154048019006002000b0007883b01d00cf05801c3a01b00cd06483181100489a02d00e803c01b80d4048014a403200d006102801240880190045701c40a004f01f00c005e0260100044018008ec07583701b60cd06202300990007e83d01aa0cd05e01f3c01d80e006e03341900c404802300a004ce8070836019e0c9044021c09120086028011806002600b004401c00c004001e20090026812406002f008801fd00f807803a81c80d40660320150084022aa8110048022809e030010004401800a0047c032010007903a01a00b00500248110070008b803c00f20710268124082030ec06e035419e0cd046013008bc20df06782e813809204550018007d030810407003001076a381fe83e41820be05c02c0141b00d506783341920c60440122900c803401600a0049022001fc01b00b8050025811007000c4d816c07902b80f80700370130067a01c20d706803241100870244001c20d806782800fa05d02ae602d3836c14403a011007b541700a004c8258110018fd07d03d01aa0cd05e01f3e41e00e903801a7a01700af0548290110087cd064830816a0a204c82481140858003f41f20f606a82e01320788003fc1fa0f907303701840bc05101f3101840a90510264128092046022810b10048018409a0300100044011bb8afe0c20510108045800b402080f807003501900a4040014aa80cc04802280d805c02a81340920300100044015e00b704c825c0e0056a403200d0055028012408c008d506682a4132088042ea83341520940440216000ff07d039c1bc0a703f7e83c81da0e6061028ba016a0b005482981320888003f41f40ec06e010407b0007f83e81ec0de05781fb6017009904b02200aa015002f402e015e0a905302901114806401e40d00550280124022005,0x193518df184817e4178e171b16aa164715d71581153814d51472140113aa135412f0127f11e81185112e10a410410faa0f460ebc0e2f0d980d340cd10c7b0c170bff0ba90b460ae20a7f0a0e09ab094708ee08980842080607b0074006dc065e05e1057d053104b4040d03c40360031702ce0277022e01d80181012a00c700710000))) else (if page < 31 then (0xb802000e206e0340134060011b802000fe07103601ac0d004d02480c2900c803401600aa04d0248044011d00e106b833c19209904401238419e0c2058028814009204882281100109a81a00700300148098048008ff07c83a01c20b704c81e2000ff07d03d81dc0e1057827012408a03f5f01f808003f81f40e806c03580f3f41f20e807083601700b503c7f83e41c20d80678334140060b803c00fe07903881b00d0030017ff83841820b704c8103d81c20de06b83081700b7051028013209204501580317007802000e206802680c00234c06603140fa07102a814009a00c8003fc1c20d80678324140060e0607f03e81ec0cc064a304b80dc02f820bc05c02c014008103e81e7f41ea07903af8032010007103601600a004902300a4023e009003881a00a004f02680bc040011a403200d006102c0124088029008fe83740c205df007002000e206803081600aa04d0180082800fd07c82f01700b0050020008203c01c00c0041ac0bf053825c12408600b5c01e007903881b00c204902080c23005802080a404001900b0050011b00d0064831012e0880438122e00f003c81c40d806102800c0053e20e807083241820b805802800e0040fd07083041700b005001031c16c0ae053828804d9809003601700a004d02200c00400110046702fc14e08f045021801dd80e106c833418808c0308132900c803401840aa04d0248022200900308134060029010006402310048018409204101480440193507802000e20680308134061d20d4064031418408402a8127e41d00b005482981480990445e01f008003c81d00b004901b80a6e00f004001c40d006102680c2fc16e04101fdc419806c02e014009a0440067e83e41ee0ed073035c1840a29a83c010007103701b00a0030cd06482c01400910440042bf83e010a078afe0f806102880f15fc1c00850307c838418209904a02200314005f82dc15e08002080f0070030a003000c204101f00d40531003081240820300088038018008f805a01f40f207103401600700350120053841920c105c026412c08800c44012006102681040600110047e83e41c20cd06482800c17c07e01f40e206102a80d7841920c206082dc144099049022810e018,0x195018ec186e17fd179a171016ac165615cb155a14f71494142313da132912c5125411f011a41175111210e310590fdc0f6b0f3c0eb20e0d0db70d460cd50c720c010b840b2e0ae50a5b0a0509a2093e08cd0869080507a2073f06ce066a063b05d70574051004ba04880449041703c1035002f9028801fe019b013700e1008a0000) else (if page < 32 then (0x57408402200500180094702100880140060024cc084022005001800927021008801400600243c08402200500180095406a02100e805c02b011002800c004b0055504902400218806402a013008a042011002800c0048c026010804401c0080034014006002580049022810c08400500180096808403a017808803801100780280096007002000fe07d030814009e04201d008804001e00e004401e00a0027f03e81ec0cc064021008803c01c00552019008e03401600a004e026812408402e011007801e00a0045480e405a02b01500a60429901c807403601a00cc0455206901c80b4054029810aa40d203901580a80530215481a407202d01580a60429902c80e403a01b00cc0453205901c806c034019808a640b203900e806803301166032418a0c004802140fa05002000c00400110047703781a00cf045813ba01c20d806683241840b5051026412e0920450122f814c07e033012408003e81b00a004201e00e804401e00e003001400600257f0660132f814c07e033010007d036016c0a004d01e0032d482d806c01ea603300d8050022002e980cc036014009a0440108076000fd07c835419a0bc03e67832415e0a604b022010ffe0fd07c83541700b704c81e3e41ae0b805b828013208800c4001fe0fa07c83a41700a004f826411e08803f0062000f907a03a01920c104c81e2c20f006002000e206802801040700300104001fa0f407602fc17809e04e024811407c9a83c012008003881a00a00300100044011fe0f906082e015e0a00205001800790308104078037017eb83541700b70500264128088ff078833c19a0c105801c2000ff07e83d81dc0e6072030817c0a203f76037c1b80db066831011804cff06082f01700b00500102900c803a81a00c205d02c0154092029008f603ac1780bb05802901194c06601f40aa04d02480472012006802c01540a004d02480c002200e0046602400fa05502681240600200088022000f107603a01c20cf05802be000ff07c83c41d00d806102e016a0b005101e00e15406a01f40f205802a8134092014e0607f03c81d40e206f01afc03c010007d03c81c40d005502480e006001188026412005902800c00320110067e02d010007d03a01b00b803801a8090029b00b805b8280132094044021fe01e008003e81e40e206802c01540a00380184a02000e806082c014009904401a009204001c00d4052011f807802000fe07d03c81c40d005702a80c005f7807c02000fe07d03c815c0aa038,0x1c571c0d1bc31b791b2f1ae51a681a2919ac192f18c9184d176716eb161f15c81571151a14c3146c141513be136712c3127a11d610e310be10260ff40faa0f460eef0e990e360dd30d2e0cca0c3f0bb40b290ad30a6f0a0c09b6092b08c8087207e70791073a06a3062605c2051d04ac045303bc034b02c1025e01c7010800710000) else (0x1100480140060020008803000ffe0fd07a03b017806102e81573010c0840267603541a008b026444190068030815c0a0049004001eb813c090047822810c02f008fe03c010007d03a01c40d006102a8140078030fc07802000fa07403881a00b805001e00c3f01f00e406a02f01700b5054826410a07901a7c03801a80c805c02641280880308160042011ff06f81840bfc009004001840aa04d0248104022008ec05e02c014808bb083c012008003881a00a00300100044011f00f004001f40f207603881a00b005502800c3e01e00c004001e40e807103401600a004101c00c0041800860420103f010c08403e5b0218108036e004302100c1e00c804001c40d005802a81340920110046a0218108054b883200d005802a8140092011002fc03c01780b805a829012808003e81e40e206802c01400700308802400da05002480c005e011003fe82f01700b504c82140f207502afe83b019e0cd06202e813c0920460228099d80e906e03501a00cd064030811808402a8130093f80c2051024811408403e010800910067823c10e0300100044018008fa07703ac1b80d00678334099100480140060020008802ee010107803841800800340140080030017f80240100071034013404001100457f0780308144070ec05e02ec1600af0520233e012408604201e3a01b00c30440123e015209904481e3c010c08403844012007102680c004001100757e049022810c00a00370837c1ae0ba04e02481157807c02000fe07903a01a00ae049bc03e01ac0d404001f40f207403401240717807e03e01ac0cc04001e40d004c01c00d6f20fc04001f40f206c02e00d70016a09904402140e20510200047601700a004c824c031f00f00748320186068f807803a41900a30347f03e01e00e106e036014008003f81e40e206e03401800ae05501f00e0023e00c004001fc0e2068028010407002f01057f07f01fbc81d40e906483081520a28803841800a104c8248114050024810006002f008d7e2aa824a6605a01d007803800ae406a03301900b404201d008803c01c0055a02100e804401e00e002800c004aa035016807402e015808803c01c0057203501980c8042011002800c004bd810804400a0030012ea042011002800c004,0x199d193918d618a7186b17fa17971700167615df15481519149c146013d5133e128d125e122f120011d11147111810a70fdc0f6b0efb0e710dcd0d5d0cec0c890c320ba70b370af80aa20a660a2a09ee09bf095b090f08b9084807bd073206ce065e061505cc05830491040703e2038c02e702c2027801ef018001030094004a0000))))) else (if page < 39 then (if page < 36 then (if page < 34 then (0xf8077038419a0c605d027011c07802760026412e04001b805fd81b00d706182580adc20d904c81580a9fe0f6070835c192099043815b141700a004c82140b2055024fc03c010007f03c81c40d0058028013c070037f807802000fe07903881a00b005001c00dc05fac0d403c81640937807c02000f206802b8154070037ff07e83841b80d006782640c15fc1f80c205101f2000f107703b01c20910385581ac07f03b01600ae04f023005bc01c008003f81c40d006102a814009e0208003c41c20d806782e814009c04902280c1c20cd054828012208e0447f03c01c0081020f003201800480108046900c8034015c0a004900c802000f4907802000e206e0340142980cc03881700aa04d0248046980cc04302100fa06c02a8124023c20cd05a8274133f20be05c02dc14c09904302100ac036c80430210091c00c804802000d006102e01600a00490100044010007aa80f0076038019a0c8048021410007103401840b0055024810402200a0047e03e01d20d405e02e016a09904281d00691007082841320500180044018008d604302100ad780b5054826412807903a8157001520a7042010006d5fc16c0a204e00dab810c08401776034019a0c404581335019007d03c81a00b005502681240280110046603200fa06802c015409a0490088023f01e20ef03f01f009dc20b805a82a41320960440214031c20bc05c02dc16a0a9053826411008501a0063841ae0b705a828013208800c548264112023b883200d006102b8140092008003f802b8120080038814009e02f0130080023fe0fa07603ac19e0cd0556102e01440a004c82281100860420062e20cc03601840aa04d02480473c1920b7053026412408a043803f3810c0840277603841b60cf0668230099e009004001c40d005002780c005e0110060023841b00c30440130091f008604201e3f810c08403f7f83ec1f00f507303901a80c205101d3841920a904c824411c088042fe82e016a09904281e40ea055a6032418a08503881700aa04d008f8030015c08003f81c40d004101800bc04000ee106d02e8142099049022ba41920a904802000e204d018008002200ee106482a41320910470230111b00b80500264126088,0x193018b3186a182117e51782171f168815f115b5154414e114a2144b13da135012c5126f123311ea1179112210be104d10110f940f650eb40dbf0d350cc40c950c320be90baa0b7b0b320a9b0a1e09d5096508ce086b083c07cb074106eb066e060a059a056b0515047e0435040603d7035a02f702940223018c013600ac00490000) else (if page < 35 then (0x780240100071036014009e02f0088030011f20f007083701980c806082801320900300142aa0534114084022009002800c0050022980cc02e013c09a04401ec001fa0f407602f00c205d026d54048823c11404f007802bc01c008003f81c40d006102c014009e020a8053821c05e028013d801c0080030816c0b0055028013fe81ec0f40798348165ac0b604f025c12408601b801ee013209604a02441100610208086e00f004302100fa0680308124083f00f006a033010007803401840a00490180033c01c008003881b80d006102e015c0aa050027fc035010007903a01a00b805802a8110070014f806b826412e07801b6a02d815c05402080fe800c0040010407803801b80be900d5064029013208c04402140d0058028012400fd80e106d824011807102881240210007e83e81cc0e106102e816a0a204f024811407cd805e02dc16a0a9053828013209404400d2000fd07d03981b80c205a82880f9c20cd05482801220880086c02a4140099048022010e03600c0043fc1fa0f407883981c80c205e02880f97007802000fa07103401840600118003fc1f40f6077027c0fde00e004001fc0e206803081700b0050027d0419006802c01400920300100044018007a403200ea06802e81600aa05002480222c1080060025801fe0fd07a038017808604202000aa0500248083e01c00810388106920f006002000f2071028012408203e01c00c3c019008003c81c40aa04d0248044011e008003e81c40d0058028012408c04401800233813c090047821809e01186042010fb01c20cd06182300992e05701fc0e203e01800bc04c00ef907b83d41b00d406603181840c00440210090040e1066831818008e03881bc09c040017f0836016a09f04c822010e018c20580298124086042010407e037008803ffc1fa0e106e033c19209903067831814c09f04c822010f20086028013c092030013005802200c004001e000ff07083601920c0050018009c040e406a033018a0c00438103a01c20d706483001320880270120081c80d4066032018a0c2024d3019806c02a813409203a01100780380110030013c019008003c81c40d00550268124022008fd05a82a413209403c81d40ab1007083001420990268124080030008cd816c07f03c810406e02600b5e418a08402a809002800c0040017f010c07c0037e021c0f8004f807802000fa07903881a00b005502800dc061d00e1066832418c09904401232010c06802a813c09202600b0044010007,0x1c5b1bd11b3a1aba1a6319ff19a6191c18d31862181917b6174616d5163e15a7151014c7147e141a13751305126011d61165110f109210150fa40f4d0ec30e380dba0d8b0ce60caa0c120b950afe0aa80a860a3d09cc092808ab084807be075b0705066e05f0059a051d04c704220398033502b7025301e201b3018400ed008a0000) else (0x9a02e01680a004c825811007d03a015407003701a8093f01f00f007003041780b80580280100040f007002040fa079f007482a40f2069b504c80a3e019009004001e40e806802c01400920380180044018008003fd832c1820bf057827012408af107082801220880428043ec15c0ab0457502fc1560a70456082d414009904402140f2059024d7f06402781380850245801c008003f81f40c205b02c0142c00e004001fc0c205c02d81600a17807c035810c08404001fc0f20740340126f00f806102e014c096045021810808003c81d00d0058ee05f02c015408e043021005dd80bf05e02ec1600a40467c033019007d03c01a00b005500880238019009004001a00c205c02c0140092020008801ff41ba0cd05f82ac13c092045700320100068030815c0aa04f0268127601700b5050026411005500a8017a01b00c906302200aa045002dc010007f03e81c40d005001800be000ff070834019a0c105f82e813809904902280c1e20ef05701bfe81840ba05a02100e804401e0050018009fc08703f0013e01e00ea07303841a00cf064830416a0b0057029c14008b04001f40f2071034015409c030e1050024411c0880288042bf83901b00d406803301920c606102a410807102a8147e01e008003e81e40e206e03401600aa037018700320126071028f803a41cc0e106082e016a0b005002040f2070fc07c03c01c80d406602f01700b5054826410a08003801a00aa0198003841bc0db06c034019a0a0d605b025c117c20d806082d413208a04402180a8018f805f82d810007f03c81d80e805801c00dc04c016e106082f01700b005002040f2071ea05f82b81560a20457e033815c07c03881bf3011408702a812408b6041840a204f0270084022b8050026412c08803c81640ab9a0b0050024411c0880085202200c804801a00b00500248080022007f806702b812008003c01c40d80680130080023cc0c205b02b81520a70510278138092045021800fe40bf059829c124032fe05701c40de00bb6051027012408a04200d8009e00e004001f40e206803081600aa0500180083e41d20c105e02e01600a004c82501100610108046aa022810c0840056082f01700b005002040f2071aa811004802280a004902380c00400110055241e009004001c40d005001000440115501e00c804502000e206802c014009a0490220044015fe0fd07603701820bc05c02c014009c04902280f95501ac0b805b02d414009e04c824811408802b80dc03000a00277036c1a00cf066831811c04ef0070024010007103401840b80580280080022008,0x1d701cbe1c341bf81bbc1b9a1acf1a6c1a1619e719ab193b18ef187e180d178216d0166d1617159a14f61493141613a6134312d2122d11fe1175114610200fca0f160e7f0e430dac0cd40c700c410bc40b200ab00a670a1e09d5097c091908c3083807a106fd06b406780615057e04da049b043803ab032d027901d5010700a40000))) else (if page < 37 then (0x1a80b404e025412408a04201563009904b816007002000c8050011a80b4051027813809504902100a94d06402400d00550280124060011006002000fd80ea07083041780b8058029c14808c0450103501600a004b823011008402a0043f01ee0f50720350168074f006603200fa07003401600aa01100476038419e0cd05d02781380920460228099f80f003e81c40d006102a814006a030e006402c014008803881800a34c06e83300d8055028013400b9006802c01540a004901a80900220058803341920b0050024411808802800c00400110060023200d0058028012408802400a004400bfa0f007203801a80c804e824010c08402a8140098049f806482c014008803c0130021600a004e824411c0880084d016807903a01040780350120053f817e0ba05b02b813dfa0ec06182e813c092046022810c0840266b83241700a004c822010e018f807802d010007903881a00b0055028010406a03000a76037018608c0266082f01700b005002040e2061d005a02c014008804280d0021f00e006082e01600a004081f00e2061ff07e83041700b70580283fc1fa0f407603041700b0050027012408a03e7c03200c205902afe03801a80d0066831017a09c0308154099f80ec070035019e0cd062027012208c0308154099f80c805b826412e08603e01a00c20500130038010007aa809004502100a004401a80c0040019008802800bfe0fd066830417e09e04e024811407cf805a02000f207403401600820350120053c01d20c905482401000710268080022007f807802d010007903a01c40d005802800e006a03000a4802100aa05002480d4060024010004400b2008402a81400920300120080028011002fe83e41cc0cd06082c014809e04e02140f9fe0fd06082e01600af0506a030417e05401b00bad010007402080f807803701a80c004802000a7e83901a80c806102f01480a004e8264110085024f8033810007f03881a00c2050027811801d4e06701fc0e2061028013c08c00eff07c83d01b00d706082e00f1a80b404e0254108054002fc83c01c00c105c02bc14008103e8183fc1fa0c105f02e01600a08003fc1f40f606b833c0fc06fe006b826410a0710300144090011f8070021810805902aec02e0140099044015406a015b0050022c110010e606a02d815c0a70430153fc1f20e606a03041700b6054829c14008602a0102aa035011408403a01700b005502480900280110057c830416e0a004c821810807e0205c0280132096044015402a005c406102a4144099049023011408500ada0218108034b803c00fe07903881b00d002f,0x1da11d3e1ccd1c5d1bc51b2e1abe1a6819eb196118e41881181d17a016ee167115c0155d15071496144d13c3136012af1273121011ad113010da104310070f7d0ed90e280d810d040c7a0bf00b3f0ab50a2b09a1094b0902086b07c7073d06cc066906130596054004dc046c042303c00384032e028a01e301730110009300640000) else (if page < 38 then (0xafe0d6061028813c09c02b63706d035818405a02b010b580b405601d00780380060025701fc0e407103781900140060025c413805c01e008003a014008f003541900a404c822010a08003401840b80500248064022008003cc825c10c08403f81e40effa0ec06a830c11808604201328010007e83e41e80d806082e01600a004c822010c084040018406a030008ec02fc1700b7053828013208800c7803801980c805a02c01400880428140068010f905c028013208804302100ac03600c6783341600a00488220021e00e006603201600a004882301100500087003201600a004401c40a2049f007003301900b005002441100850280042c00e0066024010007d02801240400190087c03c01c20c906082e0168099044021c10007003401540780248083e01e00e106483041700b404c822010e0700340154049f00e106483041700b404c825811008003c81a00aa03c01a8093241700a004c824011008703c81640aa010f806c02e01680a004c822010007903401600aa04101a8093e016808003c81a00b005502080d4048014bc83341920c5042009002800c0040017e016808003c81d00d005701e00e006e03501200526a0fc07c03c010007f03e81e40e807103400f0070030f806c03501920b805a028814009c04c822010e07d03881a00a802400cf803841820b8058028010207f03c81c3fc1e00e606082fc1520a705102701240860387603841b60d0066831011804c8083e01e00e106b030412008003c81c40d00550178043841820b8058028010c08404081e40e3fa0c105c02d01600af05001f80690007303841840c105c02a414e0a2050024811408604081e40e3fe0e6061030417e0a90538288138092045021800f554117c20dc06c034018e0c4050025c0c00560270133e01e00b404001e40e206802a814006a019e106a03041700b005002040f207102a7083701b00d0067833418e0c40500180099c20d8068033c19a0ba050027813809204501831014809d04c822010bf20e106082a414a0a00207083201820b805802801020790388123841ae0d405c02d014009c04c822010e084f007082c01520a205002200e00510248042020f8078038418209004001e40e206802b815405e010e106802a4140091044021c09c04c0087c03401600a004402140f0010e106802c01520a004902441100860260043c01a80c8058028814008802a0147201700a004c822010e07902c81540913405a01f40aa03701a80900295501f80f807803841820bc05c02d01520a0045022010807803401540a004901878038419008b03e81e40d00550280044011f00e106a02e014009904a02200b2049a403e01ac0c8045021810a07803401540a0049008d5404502180ae049023802be019c08a04302140f0049023d3410805502200d404800c0040016e208402200900280110040016000f9074037c1b00bf05c021810808103e81c7601a80b805a029c14009c04c822010fb00d405c02d014009c04c8258110084,0x21f4219b214220df206f200b1f331edd1e7a1d871d171c801c031bad1b231ac01a3619ab18e01821175616cc160e15841506146213b012cb124e11b7115410a210250fb50ee90e450e2d0d960d0c0c8f0c050b6e0b250acf0a5209c8093e088c080f07ac072206b2063505d104cf044503c8032302ca026701f6019200fa007d0000) else (0x3f41d80ca062023010c08403081740abfa0ec06182300c205d02ad8419009003401600a0049010004400f5fc1840ae051027813802ed406602d00e805c02c01540a004f026811007003500a6402781380870240012900c803781a00be058028013c092008c803401840b004d0248090028008002e082f01700a9053828013a0870207c02d010007d03c81a00b003801a80900293c09c048021c020004c803401840b005502480d4048011002f0032010006803081600ae0500278124040008ce04f027010e04e0025c0280132096044015406a015d405a01f40f2075d406601f40c205dd405a028813c09c04a821c1097e07f02d810c08404001fc0f406e02f6702b80fe071037df81fc0d605b02000fe079037017807d5501f80f807803041780b0057828013209004502000fe07c03c81c40d005002780e00320110060023f01e008103c8187c01820bc05c02c014008003f81c40d005002080f00700300178083fc1fa0f406a83041700b0050027012408a03e5802bc1540a604701fc0e206ff807802d010007f03c81d80e8071034014006e0350180052aa830814409e04e02481200420110042680b401d80e006e0350120052e00f006702b810007f03881bc0d0061b881b007603501800bc04800ce806c033c1920c40440123041780b8054828011608604201fc07ffa0ec06a83241160860420132f016007e83e01e00e607003541920c306082e01600a004c824411408804302100fe06c03401840a00350187803a41c00d506483041520a2050026410c08403e01840a004d01a80c00234007f83f41820b8058028013208003c818406a030008de01fe0f806e03041400990430210100074034018006b820b7054822c10c0840176082dc1600aa053023810c0840177803a41c00cc06482a412008604282000e20600100047301200710308146e20fc04802000fe07d03a01b00cc064028012408403c01800880400110045e01f00d505c028013208a043021010007f03c81a00c205801c00d403148088035419a0c804801a00c805802a014009804902100880400110050020009aa0cd032015009804502100880140060027e83e41aa0cd06081f3c019008003e81c40d005802801240880300045c413805c01e0074032014008dd00510278138022b4c09c00e57e04902400213607f03e41ee0e605b00f8070037013005b841820b8058028010c08404081fc0e3f00c805a02000f207403401600a004901e00e006a0240040017e01c008003f81e40d006102b814006a020e006082f40f8060fe05802b814009104401f80e206f02600435816c07f03c81dfb81bc0cf066831815e0870276a833418209d04cd7e088024010e05002480c0041fe0fc067030417e07c03881bfd01d80dc06d83601aa0cd06202300a804c,0x1fb21f351edf1e611e081d571d0e1c901c131ba31b191ad01a5319bc1973191018d41898183517b7177b16fd15ba157e14a6140f13ac12ee126e120a118c112810d210550ff20e970da50cf30c410beb0b7b0aca0a8e099b08b507b5072b06e2064b05e705a80583055104c60449037e02f402b8022e01f2018f015300ed008a0000)))) else (if page < 42 then (if page < 40 then (0x16c0b40490218068029013c4015e08f04381400600110060023c018008003e81e40e20680308104070030008f8033012008403881a00a004f026811006002400a0044010005f406e03601aa0c302a5b02d0082039014da024811403401480440137106002d010006802080f006e03501800a40480140047f033813c09c04381c40de0049a02d00fa07901a80a4029f00c004081f40e3f00f006c03541700b4050026411008003e81e40e205001a80a66a0fe07e03e01e00c906102c01440a0049022811008003e81e40e807103401440780380180043841820b404c81e40ee05702000d3841b00c205c02d01600a2050026412408a02400d0030010b8821009a0490120050010005f807802000fa07903881a00b005001a80c0053a00cc06403081600a205002481140880388144091f80f0066032010007103401600a004902200c0011f00f006c03541700b4050026411008003e81e40e206802800d40537007802000e20680268124061e00b404001f40f207102680d4052014008d80280118088043021009e010007f582481140860425482641120108802400a004f02680a4022008003f883841b00c906302a4110048b404380a404b0007883841920bd05481c3e019008003c81d00d0058028012408802900cfe033010c08404001d00aa05002480f001910048014009e02f0088030011f80c804001f40e806802c015409a04901e00440110007c03c41c20d806402e814009c04b82180fa07803401800aa0118003841b00d006682fc1740a004e0248114060f107082d014008804300d0021e20e106082f414008803e0043301900b403e81a00b005501a00440110007883841b00cd05d02801380970450182900c8034016009e049008802000ff80d404001f40f205802a813409203500a6a02d01380950420053601a80b805a0288140099044021c10801800aea02e0140099044021c0f2059024ec02e014009904a02200b2015ec06803341880bf05d027012e0920460228099e20ec07203841900c204582181080550260127841860bd0430210099e20e106b83501900c105d02e016809c04c822010a07d03c81a00b004901a0060023c20bf05a02c014e0a00440214068010afe0d405d028813808502a7e038417e0b0053828814009204402140f8010e005c028013208803c81800b2049bc83201200680280124088020008802000ffc08604281f800df00c205c0288140099049022811006102c8127201840b8051028013209204502200f206102c8122000fe07883b01d40e807302fc1600a703f81c2980cc04302100fa0550248046a4132089005c58210092011004e6024811404c0030013f41f00f107303901c00c806082a4140099045021810a08003e01a00c205402400d7f41aa0a004e826410c010,0x1fa11f4b1eda1e431d781d2f1cf31c9d1beb1b881b311af51a2a18f6188617c8176416cd1629158514ad144913bf134f131312e41273121011e1118a10f3106910050f610e880df00d8d0d2a0cad0c220bb10b270ade0a4709d7097408dd084607fd06f10674061b058405140489044d03b60312027a021601e701ab016200560000) else (if page < 41 then (0xfd07883841920a90387e035415209904402180f804cf1070834409c04c8003c41c20c905c02a414c0880387203501980c805a02100e805602200e004401faa0b4054826411008602600d3c41c20d102601226412e09003f81e40ee01088821808c037014806401c008003f502e815c0ab0454001fa0f407603981c80dc061028813c09204501f3541980c0054826412008604202000f204902080a4040011c004802000c204d02080f00700300088023e41e80f1070836015209903c7e03841520a004401f0098010f806002d010007903a01a008203801b80d405202400a0023fc1e20ec0708324152070f107083601ae0c9054822010e0488003f41f40dc03c81d406bac0c2051027813809204502100ac004b404380d0009fc0fa07b032010806e029013808803c01c0056002d810007f02b810407803801b80c004c016fe07b83c81cc0d605b52019007903401400920440148067841920b005002441100850087f83e41d00e106c02e013c09704902180f0016f806002d013208003c81d00d004101c00d406002400cf883841b00c906202a4110048b803841b00c9063031015208804001c40d806802400c3c01aa0c0054826412008604001e40e206802481040700300100042e00f9070833415208003e81c40d00500185c01f80f006602000e206802800c2e00f006702c01540a604702000fe0710340143301900b0050022010e0710288122e00fc07803841980a9050022010e08003881a00920300087e02d810c07c014809ff41aa0cd05002741330c06802300e0060029013009002c00e004001ffc1f20f7060027813209704301025006801b80d40600290130090011e00c004001c40dc068028010407c03c01c00c3f81e00b8054828c132086038810407ffc0f006702a4146086038810407fb00d506102e01520a2050026411408600c7f03f0180081038ff030010207d038c001e20ee074038419a0b0ce05802a814c08e03f81c40df20068028013c07003701800bc0520110040017c01800a904c82000e204902080a4032011b803e01e00c003e81c40d00500186c02a414e0a004c821c052018888300168080034010407003701a80c005202400a0022200c0048023c10e05002000c002200c0044a00d003801b80c0052024004001ff01f00f006c03541700b4050026411008604001e40e206802800a4031980870088037581800b604f026412e092043010006f7007803381600aa053027812008604202000e2068008f8033016809004382000e206801a00a4040011f0066030013c09004382000e206802000a4040011c90638298132088043815809d6809201a00a4022009,0x1e241ddb1d781d3c1ccb1c351bd21b961b401acf1a9319ee193018a6184317e0172216cc165c16051588155914c3142c13e31372130f127811c7116410b20fda0f4f0ede0e460dd60d170cce0c850bee0b7e0b0d0a7609f9098908ff08c30887083007cd073606ac063b05d80526049b042a03450316029901e7015000ac00490000) else (0xf806c03501900b805a828013208804201e00d0055028012404800c0040016100d004401c00c00520260120050018008002d0018008002080f006e02f014d5407c032011408003c81d80d005702a81400920380088028011fe0f807803201680a904c81e40e0055026812407803801a80c0052011f807803201680a404402000f207002a812407803801a80c0052011cf06682bc1400910446c03501980c805c02d01520a004c822010806802801240680290120047c01d00b80548290110070014809c00ffa0e106803341920c2054828812408a0428133381840ba051027813809204501380440060024001fa0f907a03701b00c205c02a414409e04e024811407c03c4a419006802a814009204600453419006802a814009203801800a4048008003ff02100fc004a404a019006802c014009203801800a4048008003f8026412e07000bcd419006802a814009203801800a4048008003d202500c803401540a004901c00c0052024004001e920c005a02a410006a03401900aa050021010406a029011005002200c004001fc019a0c806002d015208003881a00aa04d024810406a02900a0044009e00b404001f40e206802a814007803801a80c0048014fc06c03201700b4050026411008403e01a00aa0500120046aa02d011408403a015409203c01c00d40480110055a02100e805502480f0070035012004400bf80f0066032010006802c013009203801800a4048011003fe03c010007d03a01c40d005902a814007803000afe83e817c0bb05902be000f907803841900b804c82200e006802c815409a04901c00c0052024008801f3019007d034015409a04901c00c0052024008801fc01980c004001c40d005502681240820350148047341900a903401600aa04d02480e0060029012004400f2803400e0060029012003c010007f9078838419a0a903c80a6500fc05701f00d003801800a4048008003d240d003801800a404c0240047403081700b005482901440990490228052027f907882a414c0a404c8223f41e20e106482a40920299a03841a80d006202d014809904402140f205402600d40535fc1a809c0428152520f807083501700b4050026411008504001f40f204901c00d40539009003401540a004f02480c002200c004001fe01980c803e81e00d00550248118022008a603e019807d03c0154092011f907a83500ea05401acd41080550248090028011002d241f00b403c81d00d005801e00e006e03501800a4048008d405a026412a08702a00d402b0007e83d01d80d405a025410807c00a708354152099014de01f007f03e81e40e806801c00def010107c03c41c20c003c81d00d004001c00de22086027812404c016008802000ffc0ee067833418c0c005b02c014c08e027010006e02ec804c824010806802681240520190088016d010807d03c811006a02900a0030010005d805c02d014009904b022010807d03c811006a024006002000be20e106002641100850200042bf83000816407202100e806c033011002800c004f805a01e40ec074034016007803801a80900290007883a01c20c005801c0098040c005b02000fe05702080f007003701800bc052016,0x24282336229f223b216d20881fb01f671e821e051d6e1cd71c0b1ba71b0f1ae01a3b19ff196718c217c216dd162c156e14c7143d137f12db1292119210ee104a0f990f280ed20e470de30d4c0cf60ca00be10ba20ac90a3209a8094408fb089707d8077506f706bb064a05b2054104900406037c02b1024e022901ac011500a40000))) else (if page < 43 then (0x2000f707903c41d00d006102c0144070f9070832015209904b82100f00700245301fe0fd07403841b00cf064826411008503881800aa04d024004730169c1fa0fa055028813c04101f80dc06a0330116a027010a0540148044013fc0d606702140fc0478003fc1fa0f907403981c80e106c03501920b805a0288140099049022811008704201f00c00488003e41e20e106c032415209904201e00e2048014c4410c057027809802c011004001fe01e00e105a82a414009904202000f2070034015c0900380148060018008bc83c01c20d8063022010807002a812005201400600233c18c0b50530284132095044021c10804401800a40400110040017e01c20cd06482d41520a004c825c10e08404001e40ea06802b81540900380148044011c20d806682d41520a004c824411008701480472416e0a905002641100860420158031fa0e6072038419a0c205a82a414409e04c824811407903a8156f20c50420154052014006002000b5fc19009c0438123c01c20c9054826411008504001c40d004d0180080022008fe06b02d80f207702b7e83b01cc0e4070830816a0a9051027813209204501f00f207502afc03c41cc0e407083501920c205e02d41520a204c823010a07901a660210098004e106c02a413209604a0244110029008f602f01600a404600aef80fc04001f40f207102e00d6680b403c81540820350148052820e906482a410007102800c00400110070023f01f00b404001e00d805502680f007002400a74832415208404001c40aa04d0120050022008002fc03601520a004c822010e07801b0063e41c20c9054826412208502400a4023d00e106c03241700a905002641220880428120052011e606b033818e0c205a021806910070832415209904402140e205002680c00400110046703300e2051008c4019c0cc05a02b812409002800d00520119a03f816c0b403f01f40aa02400a4d019c0b605a01f40aa04e0120053301240840260012680d805c02d014009904401d00aa03c01c00d4049e009004001c40d004d0148080032011b803c010007f03881b00ce030014d041e00a904802000e204d01800a4040011aa03501980c804201b80d406602e01580880150007e03c41c20d805c02d014009904402000fa07403601800aa04801e00e006a024a904c8224091f00c804802000f207403681a00b005002480e0060011004001e000fc07883b01d00c805c02a414808804301f00e006802a8124052016008fe03e01a80cd06282f01700b5054826410a07901a4b815c06e01f00c005e029008801e5006801c00c00520230047c03c01c20c805e02d41520a004c822010e07903801a00aa05002480e00480110040017f01f00d605b022810808003e01e40aa04901c00a4028011bc82100aa0490148050022005d404e02100a8004e106c02e015209904a0244110029008ca00d004101b80a4048008003dc410805502480a4028011002f403601a00c90618222200f807883841b20cd064031415207803801a00b00550268124060029008801eaa032012008a034015409e049018008002200a004001f0010006802080f006e0290120080010007f8052025011008503c0154092045,0x244223c42347226e21c7217121281ff41f4f1ede1dec1d3a1c621b491ab21a35196a18f918ba17fc17b316db160315d41557150e14aa144613ae1317127311f6117910c810650fb30f770eec0e7b0e0a0dce0d290cac0c3b0bb00b190a0c09dd0912081f077b070a06b3059a04dc0478043c03bf035b02f702ae01ae00fa00700000) else (if page < 44 then (0x70832015209904401e009202900855408003e41e00d406703041700b0050023c11408603e81a00a805002000d405200e0047c83c01c20c10548264110086034015409202900800270814409e04e024812008a02480a4020009f907083401820a904c82281100600207c83c01c20c805a02a413208804301c40d0055028012405201000455408003f01e00e106c035019c0cc06403041740b404f0270132092045021810a07d03881a00c005602a814009a049022010007803601a80a40480140057e03c01c20d406603201820b404c81f40e206802c01540a0049022010006a0300120050011c20c806002a413208802480a7e010807f03c8154092035014804400b7807c01fc0f207703a01a00b0038a603841980c0054826410807803881540a004402000d004800c00400169a0e106c02e016a09904402100aa05002200c00480110040017e019008003c81d00b004902200d4060029004001f2012006802c015409a04901c00a4048011004001e900ec06e032018008503401600aa0500260124080029bc04a01f00f706001e40d005802a810006a030014802000f900b403e81c40aa05002480e006a02900a002000f900b403e81c40aa05002480d4052019004001f0016c04001c80d4053c20a904c8104053f80f807203501820bc05c02d41520a404a01d00690007603841a00cd06082f413c09c04c82481140600264001f20e807083601700a004e825c12a09204301e00c0016fc07c03901a80c205e02e016a0a4049022810c08403a00d2b810c08401b80a404fc20dc06c035019a0c905001f80c0054f8062821010007903a01a00ae05501c00a402800c0040016500fc06482a414009904402180f807903401640aa03801800a40480180047e03c012008003e81d00e206a03401540a003c01c00c0052024011004401800a00478024010007103401340700300148090022008003c001c20d806683101820bd050027813808c0428180099c20df06683101820bd04f02701180850265c41f80f006402d010007d03a01c40d0055028012407803801a80c0048008d805c028013a099044021403171042013409202900a0017f01e008003e81d00e206802a813409203c0187c035010007d03c81a00b005502200e006a01dfd07082741320858003f01e20e106c02e01680a9050026412008003a01c40780380148043c018008003881a009a04902080f00700300107c83d01d00d805a82a413209704281e0052019f807803301800b405001e40e2050026812408404101b80d405202200a0040014004aaa0d404c825412408502a5c41b00d406002e01680a9053028013208804001a00ac05402080e00520140046c02e01400990440214042015a403381900b404281a00aa05002480d005200aaa814806402140d0055028013c0920290055c01e00e106c0310152090044021c1000680268120060010f807803841880b50548280132090042020009a04801c00c0052010f107083241680a9050026410e0840388154090035014f083601a80cc06482d41520a004c824410e08402400a4021c20d806a03241680a905002641220870420120052010900420040009f80b403c81d40ab0007083601a00a002e815409bc20dc06d83501a00cf06683201840b805482981480880420154098049f006401e40e206802c013409204402080c00112408a0430210047710420134092029012005000bf80d404001f40e806c02e01600aa04401e0053601a80b805a028013e099044021c109b80c4058029812008703f81c40de04c0087e03c010007d03a01c40d00550280134078030,0x28cf285f274326922608258b24b322c721a1213e20c120501f6a1e9e1dfa1d561ca41be51b411aaa1a611a25198118cf181017521709168c15ce14db13cf132b127911ef10fc109910420fab0f140ed80df20d5b0cc40bb80b5f0a5f09fc096408d708180740068f05d1052004f104b50451036c02d502990235019e012100970000) else (0x57f08003f01f20f007083301900c205d02d01520a2050027813809904b824811407d03881a00c005502801240780350148050022008fc06703201820bf04301f00d005502480a402c011,0x24f00a40000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2818 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (8111+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8111 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8111 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8111 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8111 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8111 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8111 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8111 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8111 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8111 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8111 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8111 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8111 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8111 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8111 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8111 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8111 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8111 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8111 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8111 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8111 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8111 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8111 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8111 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8111 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8111 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8111 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8111 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8111 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8111 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8111 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8111 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8111 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8111 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8111 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 8111 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 8111 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 8111 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val) < 8111 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val) < 8111 ∧ rawSeed (2432+i.val) = rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val) < 8111 ∧ rawSeed (2496+i.val) = rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val) < 8111 ∧ rawSeed (2560+i.val) = rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val) < 8111 ∧ rawSeed (2624+i.val) = rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val) < 8111 ∧ rawSeed (2688+i.val) = rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val) < 8111 ∧ rawSeed (2752+i.val) = rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 2, refAt (2816+i.val) < 8111 ∧ rawSeed (2816+i.val) = rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2818) : refAt (i) < 8111 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_22 : i < 1408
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
    · by_cases hp11_16 : i < 1024
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases hp13_14 : i < 896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hp14_15 : i < 960
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases hp16_19 : i < 1216
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · by_cases hp20_21 : i < 1344
            · have h := seedPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := seedPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases hp22_33 : i < 2112
    · by_cases hp22_27 : i < 1728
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
      · by_cases hp27_30 : i < 1920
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
    · by_cases hp33_39 : i < 2496
      · by_cases hp33_36 : i < 2304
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
      · by_cases hp39_42 : i < 2688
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8111, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2818) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8111, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2818
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x655051280f2c089a15d70240828642bfe000f079e813e4117e054702ae8476c0a2a05d102a6822b40ef6077d03de821940fca0f1708078329c16e6081b015b82434212a0a41051d8285c1c56128f00b6806540e3a068f04f08574c0ac6109b039b813cc112e04d9000d808dc031d068f83478206a0e3b016900f38003c0aba11db03de81df410ca07e5049d8526c1856150709024151e2bae15ef01e582894089a0f3d027c822fc212a07bd03be8090c0caa04810520828ec142e0a190715857fc001e149b02a38476c0a2a13bb035b81c7407660de909d24151e19f201ff02a341a562bae15ef051280f2c0486065505b9813e41036090d022683cf4117e109503de81df409020a41051d828641c5615ff000781aec0e7201b502a3815340aba128f08ed805b40a2a071f0ae981a3e13d2046109b184a5c1061054789de80eca09f315ef01e5811342bae0a2501218195409020a410509824bc14320e2b05b9857fc001e0f3d0a4d8156c0b4614650a5a842041aae060f0049829d4150a043501ee83ebc1f2e04050a288174c284206bb039c80984036a073f078980ecc0d0a069502a384eb42c0205930398813e4220208270408803942bb904f984bf8233c131a138509c983e7406460bec8121c57fc001e093b0aeb857bc07960a25022683cf40486077b03f2821940efa08b903de83c5c212a08bf0130806d4201e097f0653813e40a9a055d045684a3c0282016b07aa8196406460b7304608206c1ece090d04188143e01ca1410827cc57bc2bfe093b00078090c2bae03cb0512811341e7a08bf045c8098409f2077b03be81ef410ca07e5078b8403c194e109504fe806d42936050f03478196417ea028d014984a3c11de037709488540402b508ef840d8576c121a121301d984a5c22bd068f84df822e404c203cb079e822fc16e60e2b02408206c2bb60a41093680ecc1bd20b4504f4856fa0a1f15ff045c806d404c215d70af780f2c144a044d079e822fc001e093b035680ec41ade037b040d85774056e09530072856dc10620659019183904118104f983bd81df40f7a086503f283c5c201e0ca7045c806d4212a03cb04448476c294e14a904748157403e601ff014a84a2c24f208ad05fa8143c0af6065902c84090e2bae15ef01e582894089a0f3d02ad8193c17fe108105b9838ac125e0a1305208090c014200990130802a410c207e103bb840ec0ef208bb040c8183c0802100f0909836d414ea043506538038c07ba12c70417811ac262e14df002483ae2048715ef01e5811340ab610810aff8575c09f2086103f081ddc2076077908188403c194e024300d9806e42bed02438af781de4089a03cb03278575c144a0f3d045d82dcc1032068f04788156c2102086103f0840ec201e077705ff8290414760a17050c838ac001e093b0477823cc0d6e03b306f4827a413c20563084d813c4112a04d9000d85684027a150500ca8090c032108f38477857bc0ef2044d01e58193c2bae0a25079e822ec16e608190347823c4056e090d02ad8420410c207e1081d8403c0eee0bff05208285c125e0e2b0007824ec2bee0b450283827c4112a15bf0ad0854141bd2016d00308309211e315d7033b8145c2bed08ef8af7811340796064f0aeb828941e7a08bb05b9820640d1e07790007824ec11d20675038e852ac2bee08df8283822520d1f090d02ad8003c127612710443807cc041214c7045580ecc01ca0d30827cc57bc2bae03cb05ff82904144a064f05b9811340ab610810aff8003c1e7a149b00da813e4131a075303c082a94121a0f1301048576c24ce113e827cc57fc036a15ef0aeb80f2c17fe0a41051d8285c1432044d0327838ac144a0b7302ad84204001e093b079e808ac0a0a068f027c81d9c0d6e0deb093680ecc0526075104f4849bc2b45076784bf80f2c17fe0a41051d8285c089a064f07158156c210215f705a28141c1772102b04f8856fc13460495087a837a40776015b002d80a4c073a1441013f8117c0646074b844d81a4e04e60802827cc575c2bde03cb05ff82864142e112f0520828ec089a064f07158289416e6055b084083cf42936120304ce84a0424da0a6104f4857dc168a0b4704f0813e41f49068f8aff814140456074b00da857bc2bae03cb05ff829041476092f02268193c1c560a2505b98156c2102000f049d83cf4293608e9035681c741e2603b30afb82d1424fe09e903478141c1772102b01ce810dc0c2202b90adb80c8c113614ab09c9414160456074b00da8575c2bde03cb05ff824bc144a064f05b9811340ab610810007824ec1e7a0505040783f2c0ece02b70909849b4201e117d0653808bc2bba1071007280c8c104a0e410446414160456074b00da857bc2bae03cb05ff829041476092f02268193c1c560a2505b98156c2102000f049d83cf4293608e9085a83e7403fe020900c1849e41e2603b30019849fc1552037b04f48238413260ca70b018403a0457074b00da857bc2bae03cb05ff8290414760a17050c811340c9e0e2b02ad84204001e093b051283cf42212022b028281a4c0a0e109b0afb827840d6e08cd84f480eca0d2715ef01e5811340ab610810aeb828941e7a086903f4843a4201e077f08848417417fe0a41050b8193c1c56000f049d822642c021505002e80ecc1bd209e90349857020a0b15ef03278156c001e093b0aeb80f2c144a044d079e823a40e3a14ab0afb82d140a0a08988115c06d40796088b04748260424f210d50734808ac22f9074b8af78575c07960bff0520828ec125e044d0327838ac144a0b7302ad8420412760f3d0a4d819dc0cce150f0afb80ecc24fe0aa901bd8145c0a1e066504f48233c1326160104bf8580c201e15f30471823bc11e608cd047881d2c11be075103b384454121a0bd48af9c575c07960a25022683cf41c56160100da82dcc2be615a30407806241f3915f386538575c07960a25022683cf41c56160100da82dcc001e149b048685774012e00e50880821fc023a10b500f9857ca2c0701b500078580c1c3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52304448529c112e040504748060c278207fe80c7c13e40ef6077d03de821940fca0f1708078329c2bae15ef051280f2c0486065505b98206c121a044d079e822fc09020a41050c838ac2bfe000f02a3815340aba08ad08ed81454031e01b300d48574c08da0461023781a3c1182083100718014e010602cd00298039401c1018f834a857bc0486) (ReplayFast.packedGroup 1 0x31f0a25022683cf40486065507158120414320a13027c822fc031e026100548100417d20a9507728174c0a4a))))
def a0 : List (Nat × Nat) := [(41,0x13605b01fc0ae03e01b80d4052007), (199,0x3841900c1054828013208804301e00aa04902000a4022008), (277,0x7c83c01c20c8054826411408804301f00e206802a8124052011), (642,0x7c83c01c20cc06402a413208a04402180e206802a8124052011), (647,0x12803400dc06a0300148090010007), (839,0x2680f806082fc1700b4050027c13208803e81e00aa024), (841,0x1fc0ae03f01c40de04f), (933,0x1fc0ce05701f80e206f), (947,0x3e41e00e106683201820a904c822811008604281f40e206803001540a004c0248100060008), (1126,0x6c02fc1700a004f8264110018), (1135,0x1e00e106883340e004e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2501e584844031e02070132811342bae022b001182664132e08d104cd8026c0eee103b095281e8c201e114f070b837dc110e0c1d08d48067602b60229047582c4a0137002304cd8262c132e099900c78575c2bde044d01e5808ac054a0a250908806cc040e0265079e824f412fe032b004d8453c2b2a0125000484c84033a01b700f382dcc1c8e0e27086881ea4061200f7007583bf425860c3c8184c1e6c059e0e030173809c404de015f03c5812c406aa118307764079e121e078d00788055e0082136c804dc0cac127a02070132846a4287202ed06098027c27b6019d00db8069c254207988011c063c2bae15ef022680f2c045602a5051284844040e0265079e8526c013607bb043081f840eee103b095281e8c2062100f08a783ddc13fa09b9070b8329c110e0c1d044a80db4023a0229070e8008c03ce0189018483e4c22f2037b017d8348c0cb211170715829a41e6e0400804dc575c2bde044d01e58063c04560a250908806cc040e0265079e8526c127a097f01958141401360003000480044013e0dc907c3806dc034e0157094e84e140f12079503a4834041c2e0ff302918389c21a210b104f4857e20a47079303c381e540f1202a5016780c4405c203cb03c684db412a615b501bd80c0401a20e3704a38141e1b660cac8282c063c2bae15ef022680f2c0456032b049e80a94144a121100d98081c1e7a149b02828453c0f12079503c381e4c0e9207850680827f4137e0507051f8389c06ee10d106918379c09260dbf03508579421620ca704f484d220a0f078903ca81e4c0f0e0785098c83a74119209bf0195825fc127a026503c68243401e20953068980b3c295a0e0301bd80b84062200a30691803440602096d06f38124c131209710674837820a0b1211028280674034e087f03cc8214c0fa607b307bb414160656093d01038099427be13db0093804740f32107b06b38203a04570a2509088081c04ca0f3d03d3822ec28c607e9043481efc0efe10e908a783ddc127a01a7008e82604201e0899070b8387427b60293032c80c9404fe0e2b09818230a0367018f0103809942bae15ef01e582894089a0f3d0a4d8156c0c9e06c1039d82ffc21020b73078980ecc14320a13051d829040d0e069709d682634119e098b00d98003c045605a30a5a81d0c297a10e100498547c216a087f088084e12045701b300078156c2bde03cb00c781b04089a0f130aeb82ffc14820a25032782dcc2936068709d6837a41c5603b304f48285c0e7602070132808ac216e05050ae0849c20a0b01b300078063c2bde06c1078981a1c040e149b0132808ac216e093b0aeb81cec07960bff0520828940c9e0b7309d6826342bee072704c581d9c0a09022b80d9857bc031e06c107898575c07960bff0520828940c9e0b730a4d81a1c275a098b04c680994089a0f3d0115822ea0367018f0aeb857bc0e7606c1078980f2c17fe0a4105128193c16e6149b034384eb4131a15f703938262c089a0f3d0ac9828ec0ab610810103806cc297a10e1029184edc2772079903cd803c4023a0243811484dda0367018f0aeb857bc0e7606c1078980f2c17fe0a4105128193c16e6149b034384eb4131a15f703938264c13160aa902268156c21020207013283cf42bf615f503bb840ec0f4608bb040c8403c229e0f7709f68221c112a016d070e4063e2bae15ef01e582894089a0f3d0a4d857fc031e08a304528156c0c9e0bff05b9838ac1432092f05098285c148208130486806cc0b4614650a5a8183c294a0a850941810d414ea05e5082a820a4241a120f052e8346401ca08a707cb80dec019a138d044780a34036a0209819182d420367149b00c78575c2bde0a2501e58228c0c9e0b73040982ffc14820a3b050b828640ab6044d079e822940f6a07d903b7857fc001e093b045084a6c04c2020900d98262c2b0a12a70a88849ec13c2089d07898543c16aa149103538090c110101b38a4d8575c2bde044d0aff824ec001e018f045180f2c144a0f3d04528193c16e6081303ec84a6c11420261010482ffc14820a3b07158156c0f6a076d03b7841542736100f0653813e40d6e01b30afb822040a0e0b450447840ac276201fb80fd8227209f3149b03b781db40f6a07d90aeb80f2c11460bff051d8290420aa139b08078329c1142026105128193c16e6081304978156c089a0f3d04528003c12760f1301d980dec09f200970072820a41c820e0707dd80e64114e07fb044e80c8c00320141066782fd209f30e2b01d9827a41142026105b98204c121a08a30007824ec09b20e0707dd80e640ff6089d003f8006402821432826cc22841026090d045181ed410520083002a8028c073a0289006b82fd4019a046f819185294244208a68104c2284121a03cb0327838ac0526016b05fa80c8c114e0f6707d7820a418c2142e80d9c228404c2090d0007824ec089a066700778570c064608a707d781fec18c20e0f07684063e2bfe000f0aeb857bc07960a25022683cf42936018f04cc8265c132a08d104c58266c0366077b078b822fc201e0df704878049411ce0209032a82dcc1c560481040d82864125e0a41015b82a94008212890a6784a4424160cc50a538028426d20229034780b360a2a15d28104c57fc031e01b303bd8265411a2099704cd826641e2e100f06fb8239c121e15d70af780f2c144a044d079e822fc1316000f049d8526c1172026100da80824147e14ff06238157420a60bf48104c22e4036a03cb022684a5410360a41055284a4424cd01b384cd8262c132a099700078575c2bde03cb0512811341e7a149b02ad8193c17fe0b73050c8284c142e0a3b052084f242b0a1283093f82784296a0f290789802a41e5606b70104857dc037214d30121806cc24e10243835b8158c0d5a0fa505a2406ce2bae15ef01e582894089a0f3d04c582ffc1426055b0a4d829040c9e0b73094183ca4015213c904ca8265c24fe0f13035b857dc037214d30104852d4001e093b08d4853c4242615f080c7c57fc001e15d70af780f2c031d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cb069d83b2c008a003d09b180c841a5a09e903d483d9c1a55009b80c78575c2bde0a2501e58008c0caa0b73022681204142e0b6f03c6803c4121a078503ca81e24276e0a41051d8284c125e0a19079e8564c1c56121100d98081c04ca032b07858079c059e15b1034284d8c2b2a02e702a68348c13d2079f037e857e413c2115705aa4008e2bde) (ReplayFast.packedGroup 1 0x8ae0b9e05d103cd816740b62111703d483a840642037b09d7406de0f320229008e81e34040e))))
def a1 : List (Nat × Nat) := [(17,0x1e00e106402a413208802a8124052010), (77,0x1c20c8054826411007102a8124052010), (171,0x7c02d010007d03c81a00b005501c00d4048005), (199,0x70832015209904401e0092029), (206,0xcc06401f40d806802c01540a004d0248110010005), (217,0xf907083201520990440154092029), (219,0xf807083501980c806082fc1700b404c824011008603e81e40e806802a814009204001e00e0020008), (243,0x7c02d012008003e81e40d005802a80a4020005), (253,0x1ac0d402c8150092019), (260,0xb801fc0fa071028013c092029), (277,0x8003f01e20ec06a03401980c806102c01520a204c824812008c04502140fa07903801600aa04e026812406a010), (289,0x1a80cc05a01f40e805802a814009e04d02200e006a014), (358,0x2000f1076038419a0c105e827813809904902280c004c), (567,0xf906c035c1a80c105c02040fa07803a81c40a8035), (620,0x1e00d806a03041700b605a027812e08603e81e00d005402800f00700300148050010007), (636,0x1e00e106082a413208804301e00a805002480a4030011), (643,0x2c0830814409c02100e804401c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81e8258c06e42bde03cb02268575c144a0197032a8120414820a3b049782864031e0f3d05b98564c1c5600230007806cc040e02650a4d8243401e204b109df8344c059e00410022800f426c602dd06e4827a41f0a059d028b81466131a076109d14145e1276000f0132803c4040e02cf016e85464142e0a13050c827840a2e099104c98348c024e11170af283b2c2136019f0a754145e142e0a19067f84e840a2a05630824412c6031e00f1048681024037215ef01e5811342bae0a2500cb8195409020a170497828641e7a0b730ac98008c001e01b3010380994064205170258826c4131a0761095c82ecc299e0c670af1854c42746059d054a4145e0796098f04e2842040f82136302a683d9c290a07b701648416a0963018f00dc80cb4064200f10486810242bde03cb02268575c144a0197032a8120414820a3b0497828641e7a0b730ac9838ac0046093b00d98081c04ca04b1028a84eec0a9a11cd0849822c4272614c10ae9827a408c21363041a80b24290904b18078824340796065505b98003c127602070132842d420f6088d046783d9c270a08250a5084ec428f60d91043f41026037215ef01e5811342bae0a2500cb8195409020a41051d824bc1432018f079e82dcc2b260e2b00118003c0366020701328526c0d76073900da80cac1b9213bf011581d4c240613b5070f81d44273e05150807820542ba613e50230853e4061300eb0402408ae06561593010380994121a00f1078580b3c1d96031100e985532037315ef01e5811342bae0a2500cb8195409020a41051d8285c125e0a1900c783cf416e6159307158008c001e01b3010380994103a11090486803c40372022b0445814540ba203090170805b405a613b10af5842ca0613088b040e824342212078103df80f2c019a152f09b18153413d208af04f08015c213616008115c003c127615e307bd8439c1766016b0204852ea03cf007f0400406e6031e15d70af78289407960197032a82dcc089a0f3d040e803c4121a078103df812041482092f050c8564c1c5600230007824ec040e0265039c806d40cf614dd0af18033411161363028a806de13d215d280cbc008c0366018f0132857bc07960a2502268575c032e02a500db82664132e099504c58266c03ce022b03bb840ec201e0ca901848391c117a01b9007b803ac1dfa082f045580e441cee12070a89406e6036e098b04ca8575c2bde044d05128063c0366002300cb808ac0eee099704cd826642076100f065480f2c06120e47045e857b4001e02070132849c421a20e2705b9828fc13f6090f00f380a941276149b0a8b80b3c033e01a900dc80b742a26089500518010c23a612070049810b40b1209e905188563c13c1030983bb832a4121e02a5040c803c412a614d08115c079c1336098b04ca8265c1332000f049d8081c04ca03cb00da83e3c27be106309908441401ee11a900928515c1c8e10d1077e8471c232e02c3077f8516203cf099b04c582654132e0999015280f2c0cb2032b07ac82dcc0eee103b049784f241032100f007885342036f018f00cb80a940046000f049d806cc040e02650aeb857bc07960a25022683cf4293601b700f381eec10c207e103bb840ec0ef2127108188403c13fa09bf0653808ac147e037701848348a0457093b040c803c412a614f480f3c57bc031e01b300118065c036e02a50007824ec040e02650aeb80f2c144a044d079e8526c036a111307c784f7c20c61293088282fd401ee029301768372403ce0a3f0723808ac09620b1f083780ddc0a0b09bf068c412c620b6109308568478a045709fb083d82094218e10af02004079e04ca03cb070f81d44101607c7090184f94100a100f0ad08205419f605f507b2406de054a000f049d8081c04ca15d701e582894089a0f3d032c80cac26a6032107ac82dcc1c5607bb043081f840eee103b03bc8206424e21031045e82864125e0a1705208403c121a00f107b3811b41afe14f704178574c213614a1028c85684112901978011806cc031e020701328575c2bde03cb0512811341e7a08bb00da8065c220e090f009283a0424ce126301738207400861207051f84304072211af0793820ca032f00230aeb857bc07960a25022683cf4117601b50007824ec0366018f01038526c20ba110904fe8065c111601b704df8079c04560a3f01bb8348c2182030980938124c2bca0dbe8115c22ec036a000f049d8081c04ca1593040e803c42a420c2880f3c0f2c1e7a088b04df81efc10d207e908748403c0f02077f0103809940cb2032508c782dcc1c5608c3050c824bc14821593040e83d9c1afe090d0078820cc213614a10ad082262036f15d70af780f2c144a044d079e8063c004601970445841740f0207bf045d806cc29360677028b8437c036e01e7051f819ac2a3a0d6680f3c417413721109045d806d40f0207bf043481fa4001e093b0103809942b26081d007885794246a0127033183a82036f03cb032c8463c1c560a190520827b42ba50197845d8003c12760207013280f2c226e0f7b032c80c9402d60b730461820741ece090d00788026e286e00a28011c06cc031e020701328575c2bde03cb0512811341e7a149b09088008c0caa0b730715812042b26092f050b828ec148213b705b781e240f2a078703c981e142632078d0486803c4032e0dd90afc8325401360c8104c584a9c26d60c9100f3801040642148503d480b241ece078e80cbc1e3408da09e903d484d8c0642136c804dc008c2bde03cb02268575c144a065502408285c16de0d0100c782dcc0f1a00f1048681e140e92079303c381e540f1213b70520828ec1426092f079e8564c1c56121100d98081c04ca009b028a8065c1a2602cf0022800f426c602e70691834b413d2012703cf8469c02be0ff309464065e0f0a03210196847340f51009b8011857bc0796044d0aeb828940caa0481050b82dbc1a02009b00c782dcc0f1a00f103c281e540f1213b70497828641e7a15930715848440366020701328526c0f3201b702928065c0455) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cb02268575c144a0197032a8120414820a3b050c8063c1e7a0b730ac9838ac0046000f00d98081c04ca149b00dc8102409620753090184ed41c3e075103d681454201e0ca7028b8042c182602d7007b84f94273e08148085c19540a2a05d10007824ec05be02e709d8820441c1205b507d481fc4103e010b0a8d4145e0f5a0753019080cb4239a) (ReplayFast.packedGroup 1 0xb7e132e09990520828640caa000f049d8081c04ca032101968471c1ece046d08cb852841ef602cd09c2406e62792098b0ac982074220e00f10a674042e2bde))))
def a2 : List (Nat × Nat) := [(17,0xe106402a413208802a8124052010), (77,0x4a01f80b604301f00d003801800a4048008), (133,0xe106402a41320880430154092029), (203,0xf007083201520990440154092029), (219,0x4001d80e106803341820bf05e827013209704902280c004c), (220,0x1f80b404381f00f205502480f0052011), (243,0x1f80ae03e00a404e007), (277,0xfc07c032016807d03c81c40aa05002480d4052008), (367,0x3e01e20e1064030417e0bd05a026411408704202040fa07903a015409204001e00e006a029012004400c004), (388,0x16c0b403c80e4068029), (642,0x1ea0e50668250110085), (651,0x2000e106803341820bf05d02d013809904081f40f2034), (652,0x1e20ec072038419008b0430154098049)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cb002882dcc0caa0877012e824f41c8e087d022683cf410f60a3f07ac82ffc1c4e10cd0a4d821c40fa2085103d881d940d420efd0858821cc0d1209e907c180e741c8a07f48028c008c2bae083b01e582894089a0f3d043d8526c10e2002101528433413fa07d104068243401e209530028819541c560481050c8285c14760a41005f804ac02a201a900c78026404ba00a902008173c0ba614730539810140452098301ee836c40866136280d4c21ec101a0953015281d940aba020108d28549427660dc280c7c24ec101a00f10486843340ec607b103b28344c059e0045001e84d8c05ba0d2d04f4821cc23d2100f0653837e400ae00a301ce801fc02bf045f03fa405462bae0023041d8195407960a25022683cf410f6080d04a9803c4121a149b043880a940ab6073b0a5e8370c2a49012b80118575c29360871041d81134144a10cd04fe8008400a203cb032a81204142e00bf0520828641c560f3d043d8203412a600f1048680a940ec607d103d881d9406560321043e83d9c1a42046d02348208c23d207f50807824cc00fa0ca701ee8100401520df900518035c2a5e11ff02a6845aa017f07d1042881ec40eca0da303cb40146107603cb079e821ec101a0953007882434054a084f03b181f3c0fa2085103d881d9410ee093d012e84aa412fe00b9005f8191410fa12cd09f6854bc008a1363001f815340aba058d043983e1c059e0e0309ee80b0c05d6026904df8386c1cc20d2300e98072c062e049300f6833a400a20fe6805fc20ec07960f3d043b84aa40172087b04bf8203412a602a503d881d941c560481005f82864142e0a3b0520815741f0e0f0b01678380c26c6031100c9827a42a9a086f04f0808a40217109b0436402e610f6080d04a980f2c0ab6064f005f40086004610cd04fe8575c107603cb0512811341e7a087b0a4d821c40fa2087902ad8193c17fe0b73071582864125e080d048680adc242600210a5a8168c0126060f021a829d4104603dd007284a5c1f5e04050183821f40ba60f030191825fc2a4900218aeb8008c107603cb0a4d821c410f2055b0226828940c9e0b7304068484c1e7a087b015b8243417fe0a41051d824bc1c5610cd04fe81f440f620765043b825fc004200a1004c802a42a5e040103068183c060e0435053a82a141e0603dd07d7821f428a203230815836c40073022f02c940086004615d7041d80f2c144a044d079e821ec10ee097f049e8526c10e2087902ad8193c16e6080d090980adc121a0bff0520828ec125e0e2b0866827f40ec607cf03d881d94007200bf004b8039401de082301d983d9c1c0e04610232810cc086e0431043e81fd423d209e102008184404de100f047e8167c05020ca702f280a2c051a030f04b4838fc017200cf017d800841fb2022d0806402fe10f6087704bf82034242602b70a97853541b62028d075980a040326086e801cc008c2bae083b01e582894089a0f3d043d821dc12fe093d0a4d821c40ab6064f05b9820342426090d05ff8290414760e2b086681d8c0fa2085103d881d940646032f043e857dc1ece0bb90236811a410460b4508f481fd401ca129704368403c00fa028d006b806bc194e027f0051809cc0002086f07bb81e5a004715d70a4d857bc089a0a2501e583cf4031e0265001181dbc0fb2085703da82294017e098b09d4800e413f60a3f05b98391c1c4e0bff07ac81954114e08a1094d8042c127a0bf501498054406e600c30a88822040012132100ae804ac02be00f7007583bf41052089d077f8116c1a360a9b04f0816340b12088f00cbc13541519015f8450825fc0f6a076f06148394c055202c5016180b1c08560829087c8227414620391081582b6202a302650450824f417ea02ed03da8215c0fb2076f061b84144205200f7077e822720187037d01b9856e42a2100398af7811340796018f0a4d802fc2752098b0aeb828941e7a0023045281ed40ede0265040984d84279200f104a98030c0216065507158120414320a17051d82904254e1511044e80024243e01970190840a426da13130173823540072015f01dc8054424ea09e90447806a413c2109b04404065e114e0f670234820a40ff60c610164824cc16ea00a28085c1f641142129b049e84acc27bd00c384c58526c0f6a07d901e5811342bae055b05ff804842b0a0a41093d402fe2bae15ef01e582894089a0f3d0a4d8008c114a07d900c78099420aa09fd0085824ec017e0a3f05b98389c06ee11eb05ff83d640caa08a1094d8414427be00f70075810b4077204310414402fe0046149b082a8042c001e093b0aeb857bc07960a25022683cf4114a07b503b681f640ede018f01328204c121a00f100cb819541c560481050c828ec1482139b08078329c017e00c30a568028c0106007f09154030e0caa00f1013280f2c144a15d700908168c0d0e0d8f07c2402fe0caa000f049d80994256603210453811c408d207fb063080064014600ab0061802fc0172091b08e58439c0ba2052507164065e2936002304098042c127615d70af780f2c144a044d079e822940fb2018f013282284253612b305fa80a3427da037b009084a4427bd0121836083c4a021709fd0aeb857bc07960a25022683cf42936002304528063c04ca079d08a7847c41c6609b90293822041142093d0959850fc051a029301768042c147e0b7301bb8359c23d60bff061b81634024213c506b74042e04ca03cb040984d8401e213ed01bd8348c0242144f0789834b4204d002380c7809942bae15ef01e582894089a0f3d0a4d8081c0366002300078065c0caa0b730715812042b260a190497828ec1482010b04cb82654131612a700dc80b7c276a1457040a81454024a13e5028b80b5c277e02e70a8983d44036e1206816fc0f2c1e7a065505b981204125e01b909e48266c131608d104ca8265c14820a17050c8564c1c56000f01038099401e214cf016f84efc059e0d1309c280b7424261363028a83e1413d20f2b079a8574a05bf13c904978262c01e214cf04688265405bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf50054857dc051a00d70357809fc014606b906d740086004615d7041d80f2c144a044d079e821ec293608710866827f4004202a50028828fc16e60e47071380ddc17fe0f59032a821f410ee093d012e825fc01320b1f08378431c085a0a6d068c81004085e0d4f04df8208c0f2e086d0162806b4025700eb05bb40266004200230aeb820ec144a) (ReplayFast.packedGroup 0 0xf09a50abe84dd41e2614b502008208c127a097f035b8001c01de))))
def a3 : List (Nat × Nat) := [(3,0xf907083201820b805b02d01600aa054829814809e04e026412e094045022010e08403e81e00aa04802000d4052024), (16,0x3841900a904c822010c029), (17,0x3841900a904c8220092029), (28,0x10007083781b00a003e81800ba055), (92,0xfc07c83c01c20c806082e016809904402000d005502400e0060024), (95,0x3c41c20c804c8230090010), (97,0x2e20d405a826412a08402a0134092029), (133,0x7603841b60cf0640230098048), (144,0xf9070830415209904a02200f2029), (149,0xf807802000f207603a01c40d806802800dc060029), (175,0x1900c105f82dc09002e), (203,0x3701b60d0067833418804c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5eb05808343c174e018080e3c575c004203cb01e481e44001e0847049e8417c107207cd03ad81ebc079a01a900038071c03a6022d8753807b61f32083c80e9c06a4004215d701e58417c038e0093042380f240f2201b5000780984127a084903ad81ebc100e090d00e98194417ea0285014484044014607f3007280f54104101d380d4800842bae03cb082f8071c100e0953015b8211c12fe000703898024c0792079100da8003c04c2093d0424816ac08a207af0a448403c0eb207cb041b81d6c079a05590a4d818340c1e0a850387829d40bca096500e982134284a0bf5014284cac231a026906764074e004203cb0aeb8201c0352105f00e38024c0792079100078211c04c2093d0003821240b56045101df81aac0ab2034d0a1883dcc076a082100e5c1a0c017d01c780038575c0796084902d581144107207cd03ad81ebc078603bf02ac8212c0c8e060d03078176c0baa0a75068783a34160201810380806de0a2214ec80c0c575c0796084b042380f240f2201b50130824f40f5e1489080781d640eb603cd0003820f4023a098104748443c1d32028500c1815bc04fe0181031081c240dfe0e588010c06a4000e0707035581564069a15d7068280084125a03f9051280fd4143e0a2703ad81d642912105f04248211c076203b303f981e44201e0377013081a0c0d1a000f00da8329c100e007f000c806dc109601b304108365c1ee6084304268509402820ccf08e7406de0f2206470782820f413020ed100c185254181e083f00d7c142c2b2101a9800381c1c0d56034d0aeb8526c0ede08a30420857dc0a3a0167027c81e720043000701a681aac0ab20d050aeb806a4089a03b100d780084147e037705ff840da035f0007022681aac069a0f09034681c1c2bae086103f081ddc20760779045c840c4201e15f702d5827f41c2e0ca702858147402ce05110a77822540f4608870a4a84f320043000701a6815640d5601a9022680ec40d060f090346800840e260d0503838575c127a026104bf806bc0ef607e5043281df41e2e081b080780adc12a60e170653806cc10620f6706cb82304115a032300f9805042b6e125f0444806d417e605110838844d40536070300e3816540e0a01ee80d9c020c017d01af8130824f4000e034d02ac81aac0352044d01d881a0c1e12068d001081c4c1a0a07070aeb8526c0c9e05ab07db82ffc1c56060f0ae881c34125e0a13051d827a4086e13ad020080e742896098d0049840ac2bee059300b381c0c20e20323040f84e4c106a0003005f406a6000e0021038980d340d560559068281c1c2bae075b03e681d6410721489082f82124108e100f04fe811440b560d73049e8098412fe0e1706538374c076203b306f48201c0126068304cf81a34056e0953005f820841b2e0f7301ea80f6c1086084d0a1281fcc028215b70137820f40502051101878333c09a602fb000c837cc1ad607030958402fe121a00e507ba84a5a0043000701a681aac0ab20d0503838575c0042044d079e83c2420ba08bb045f81fa410d20781088481a3413fa093d0327816ac2bee000306e9838ac0a16051d00b38144401261399044c8222c11d2111e8010c001c069a06ab02ac834142bae075b03e681d6410721489082f82124108e084b0807827f408a205ab06b9824f404c20647070b80ec407660dd30403818340c1e099f021c8024c121a070d02ed8175414ea082101ee83a3414ca00e505018028c143a00d70497854ba000f15d70a4d8001c069e03f701a280d2407fe03fb09e78548c20be105501e583cf420ba002101328081c017e065505b98480c02a214bd054a8063e036a022a80a8c42d420f500bf800380d24068a15d7082f80f2c07ee03fb079e8417429361055001080a942a460207013284f3c127603ed01a7840c412fe032b00da82fcc26421293014680bb4061e0023051f8391c17fe10930831840a425e602c708618478400a3054d087d4008e20ba120309f68074c1c490021800380d24068a15d7082f80f2c07ee03fb079e84174293610550a9184f3c271203ff085580d3c2066055b032782ffc16e60e2b03068183c1432092f05208480c05720a8504868179414c20a5f00288533c0046002100a880984017d015185fd855fc20f60525047484f0a017f149b000380d3c215603f701a280d2407fe03fb09c484f3c2a4615d7082f80f2c1e7a103302ad8193c16e60e2b05ff824bc1482105d082a818340572060f05428179414c20a5f00288008c2406090d0a67829b41432093b01f880fb40d76097f00da8407c1ba6113f0a728434c0a2a071f085c400860c9e105d082a8008417f605d3083d84e2c0c56022904c180c2c212600b9817a80bf200430739001040146240610550072803bc20b6101f021b82a94076d0023882a840c404c2093b082e8480c036a126d04bf82434299e00210ade82fca0043026103278417412761055089884c54250a109302c982d1408da022f02ba841ec234e09db04ee853141fd900078aeb8526c0046083b03b281ec410a207d1043881134144a03cb079e821ec00420007015284a6400a20a3f05b98391c1c4e0bff07ac8195410fa0877049e8097412fe00b9007b803ac1dfa08230439839141f0607f4805cc21dc07960a2503e8821440f62076506148380c287601930138809bc21a2086f03fa8399c07ae0355077684d340f2e0bfd0504806b42135005180118575c107603cb0512811341e7a087b0a4d821c4000e02a500108262c0ec607b103b28203401e209530028819541c560481050c8285c148200bf0aae84a9c24fe100f04398048419520df900208396c11ce02e10a47804c4025a14730436813bc0ac60d7f043e8026606420f808028c21ec101a0953007884f24079612990152821dc127a025d0954825fc01720c290689850ec0082004509b1838dc071213748003c0084131600230aeb820ec07960a25022683cf410f6149b043881ec40eca087902ad8193c17fe0b7305038284c1482080d09e484a042b0a127f094180e44000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84703c88403c13fa045102d5824f404c2000f00da8329c038e0401074182844141a07f30808801fc050a00ab00c082fd40e2a14230307850c41ee610b101da820840396080680c0c575c079603c903c88003c108e0261049e8001c109205ab0228820e40f9a075b03d780f0c077e055904258191c1eda060d03078201c0bb6090d0051803941042) (ReplayFast.packedGroup 1 0x71e0c1e01a98542855fa00430007035581564069a15d700d480084079603c901df81ebc0eb607590a448417c1092))))
def a4 : List (Nat × Nat) := [(3,0xe106402a4132029), (16,0x78038415209904301e0092029), (17,0xbe04d01f80b40430210100079036015408a029), (40,0x3d81c20d7061826412c056), (76,0xbc03e00fe07d03c815c0aa038), (92,0x17c07e02040fe07d03a01b00b803c), (95,0x2d00fa06802a80dc06a0300148098028008), (168,0x33019008604201f40d005802a8124022008), (192,0x2500f007603841780a905082640f807802a8124052026), (199,0xfc07c032016807d03c81c40aa04901a80a4022008), (212,0x2000f707a83c41d00d006102c0144070), (215,0x100070836019e0c905001740aa04d), (217,0x2d00fa06802a80dc06a0300148050010007), (219,0x3f41c20cd06483081520a2049022810a04c), (227,0x10007c83d41e20e806c03401840b805802880f0070), (246,0x33018009003e81540920400180080022008), (278,0x1920c206002d4144099049024011408503e81540920400180080022008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3d04c58526c2792135d05208278c17fe048108418228c117e0831045c8206c0cb207a504a9824f4036a00e50a6a405960042098b04ca8265c000e06ab02ac80d342bae149b042081d642912100f070b832a4121e012500e580f3407920791049d8239c076e03ed05088283414520a1f042381fcc04c201b50918848cc260a068307428201c050a00ab00b48060c1abe0d8104d5826941086082100f9801f402ca00a3009d803ac2bd20181089480fd612fe027e81dbc575c088a045104108212404ca03b681f6c575c0eb2002104c582654132e14890807832a4039603c903c88239c127603cd0a4d82104024a090f070b8001c0ab2034d01f68169c0e1614b300e38212c04ca03f107458024c135210bf0742803ac29f903f1840380104291d03ed83c8824ec0eb2098b04ca8265c2912100f06548243c0d56034d042380984036a1231091984c140d060e85040380a1405b60d5f06c0826a41d1608430410816ac03e608490a0c803ac0592084b088880b4a039715d703ac800841316099504cb85224201e0ca904878526c1082099b04cc8001c0d56055901a6830b4282e082100e5828a40b4e051b0385852cc1d1601c704258564c100e026500758254c076e14cf014d4072e2bae000701a681564004206ab0616820842936084103ac8262c132a09970a448403c1952012504878385c0e0e0847049e80984076e03b101d98072c0d0609ab04d28287c144e07f303c8801f4036a08e70a85845ec197e0cc909e08028c107e00eb0072821242bd20f0507b5844a4284a0de481dbc526c2bae084103ac800841316099504cb85224201e0ca900928243c1c2e000702238029c08a20807042480104040e022d038780b140592084d0157c43dc108501cb8aeb8211c04c2093d000380d340ab200210355830b4104214170a4d821040eb2098b04ca8265c2912100f065480494121e0e1704cd82664076203b3092a81a0c0712084300f98072c109200eb0164808b406e60e8b02638166c0b42029b00da8544c2a1615e70169843b40e2a1419015781d641316099504cb85224201e0ca904cd8266410960a470687855842aae0623041e824c424d1029b86d281e42045b0849040380ab405a614850493833020397149b0aeb82104000e06ab01a68008424aa084300f981564076609a501d881a0c04c20c2d04108505c0eb2098b04ca8265c2912100f065480494121e0e170383816ac1e520e8b050a8201c275a108304f281e44036a14a3047384a5c198e084b00b28191c027600d9872b820fa004300070aeb803641452070b00e58001c0ab200d9028d80d340b4e15090a59828a4004202650aeb8526c108207af03ad81f340eb21489082f8212c201e148b070b8329c1276067301db80a6c079a022d0003803640b4e0a2901a68575c20be09fd0010809940ab2051b0a848526c108214b304258522c0eb6075903d785224201e0ca701db810040126093b014d8385c054a07cd04038243401e209530051802ac01ae110f0066820f407af0683077840ede1276075903ad81ebc2912100f070b81f34088a0447005382084100e008300d9824340d0600a307788061407230f9d041e40a6e0eb2075b03d785224201e0e1704fe809940d56034d01d8810040d06037700498201c121a00f100b3c3dd41b2500d98003800840e220265035581564069a15d70a4d80a6c089a0a2501e583cf4210203b103418036410c207e103bb840ec114207790818822ec201e020706b78267c1c2e0ca7040c80b7c062e093b032c80c8403660e2b045e8118c105d00d9800380d34053603cb02ac81aac089a03b1034184204144a00210388809940e0e15d70a4d824f401b2097f01958059c1ade099f01b880d3c102614af00788364c05be028d05f940d3e0656093d000380d340796055903558113407620683084081c4404ca15d7010380c5c1c3e02df00da8418c220a13e501a4c20141b2e081480b3c0084293615d7000380d340d560707038880a6c089a0a2501e58156407620683006c80cac127a108107848099420aa020701968391c212612f308318059c036a01a7094e83402065b1203018bc243401e2136c806cc24f40796055901d8842041e7a026504528442420ba07e904348081c1ade099f0874820742b26090d007880b7c036a1235032c80c941c560b6b0461811a408c600cd07af8200423560833006c800641ba102df877784c6205370007001081c4404ca06ab02ac80d342bae149b042081ebc0eb607590a448417c108e02070807824f41c2e0ca7016f80c5c053603b1050f8289c0d06037703f981e44100e007f0486803c401460f0b00558212c1da201b6818bc575c0eb2075b03d785224201e0e17049e8526c10820207000381c4404ca070702ac81114088e00a704108201c0106090d01568028c02d602dd016781c5406560325042582134036e0f5f008e8069c107e02f5809e8059205bf15d703ac81d6c0f5e148908078385c108e093d0a4d82104040e083903e68001c0e22026501a680f340792079100da80b7c109613eb09ef8556c100e0ea7041e40b7e2bae084701e481e44036a03cd03ac81d6c0f5e148908078385c127a149b04208081c04ca00070383806dc0e02011d04c08443c207a0e9900b480c940ade01650426804f42246083e80dbc20e40f9a075b03d7806dc1079029b8aeb81d6c0eb207af0a448403c194e0847049e8417c13fa00210a4d82104040e00070388809940d56055901a680ec40d060377040382434055a00f107858212c0536064b091a8059c036a01a7094e81e42053715d7000380d340ab206ab01d881a0c04ca08470403803c429360841010381c44121a0f0b042580ab40eb2075b03d785224201e0e17049e820e40f9a070705dd820f4023a098100d3830a4064a084d07af820fc027a137700b28564402d604c700e9c52dc0145002180038575c00420a2903858071c0397044d01e581954278e048080e3c001c0ab205a701a68146c2a120a290aeb81f341092045103268071c28c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ab022680ec40d060021078480e24282e125504cd826541332099707808575c144a0f3d04c58526c03020a3f05b983a2c17fe0659026381dec11460f17045f820c4115a08b90807825fc230a093d00e58542c17e501cb86d281e920303000701a6805940796055903558113407620683001083c24134a038904cd826541332099707808575c144a) (ReplayFast.packedGroup 1 0x3030a25022680d342bae01810130802a4117212ab020040606000e034d00b280f2c0ab2))))
def a5 : List (Nat × Nat) := [(16,0x1c20a904c8218092029), (108,0x10007083701b00c0050018009c040), (178,0x1c20c00548264092029), (179,0x5a01f40f206801c00d40600290130090028008), (192,0x3c01c20c906082a414c0a004c81e0092029), (219,0x7e83841920c00548214098040), (227,0x7883841800a904c81e00e0029), (229,0x1f00d806803081700b0051028013209204501e0030010), (233,0x12807403081700b0054829014409904902280d003801800a4048008), (278,0x3e01800b404201d80d005802a81100800380120050010005), (333,0x1b00d006103001700b005102801320920450100030010), (343,0xff07b03841920c004c821c0ac040), (367,0x2bf03841920c10490230110010), (378,0x14803401600a004f0248110010007), (395,0x1f00b404001f40f206802c00d4052014), (406,0x3e016808604202000fa0790340160052014), (420,0x1920b4054828013208802b00d8068018), (423,0xf007083041680a904c82300fa0790388154092029), (456,0xa6033018007d02a8124080011), (491,0x3341920c2054828812408a0428124052015), (504,0x6002d010807d03c81540880400148030010005), (506,0xb803c00fa07103701a00a0030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef3041e823a41302083703e584c7418ee0c7b064e8324c17e208c5064281d642912100f06fc824ec01ca043d005180f7404a6025705018327c194200b5026582c74134603b502a48502a016b06470403803540f5e1489080781d6c0eb20ca701e481e44077e03cd03e5820dc0ab2050b02c5820fc0c42001b0497828f4019a00d106718421c008a003f00628031c11fa03b506788329420161431087e802d41912024181208336a08cb15d701e481e441276000701a68417c0eb2075b03d785224201e0df901e6821240b560559009283bcc107a01ad0a9d8329c08a20839023283db410960fd309a08133c0996083f00a3829dc0b1e001b02598183c28de046d82f68208208cb15d701e481e441276000701a681d640eb607af0a448403c1bf203cd0424816ac0ab201250779820f4035a153b00c180354078603bf0228820e40f9a149b04208201c121a003d0077833d41096064703068183c0d7a05db053a803341a1e092f073a815bc0b16043b88458132a009700070aeb821240b560451009281564069a004b028d8071c0c9a06bb0725855c2009700070aeb821240b56045103d785224201e075903ad8526c1082012502ac80d34108e093d00258234413160ed506fb820fc121e04090473837e40346042f0031827ec23a60e8b075483324282e07f3033384f0200c715d7000381564024a149b0420821240b56042f03ac81d6c0f5e1489080780d3408120df90468837dc11ce090f04c58201c0082006304258254c198a129706da8208401de0e208217c1d640eb607af0a448403c11a20df70098804b418020511041e4018e131600070aeb821240b560451041c804940ab2034d0a4d8191c0c1a060f003180ecc1356110308954018e0bb606470aeb81d640eb607af0a448403c11a20df70a4d82104100e0041000380d340ab2012502d5810241bf208e7048783b54107e098b0228820e40f9a06b703628199c0d7e0f05041e844ac025a04ad0255812a4247a0ccb0ab98210c00ba00630872821320813079101fbc14741a6d004b8aeb8211c127a00070424816ac08a207af0a448403c1072075903e681d6c29360841009281564069a105f04fe83bcc0802083d00498260402ca154106fc806b411d2004b0425808a4076e034f01bb81a84077615ad01fb820841ee611530a12824bc142e0dc5075080c2c1ec103f78aeb8417c109208470003816ac0ab2012501a683bcc107a016500d6823a4127a004b0228827f4080200930aa081d640eb607af0a448403c1bf203b701a780ddc077615ad002d81adc293608410425808a413020ca7021d80fdc0c1e065103208213408120f79041f8006c04da040b854e800ca08130841041e8212c045208e903d785224201e075b03ac8329c1086039d04eb8272c13d6057502ca8142c107e03fb800d855bc006503f782288001c069a05ab0aeb8417c13fa0401021d8175c00b60559009283bcc107a08e903ac81d6c0f5e14890807837e42a8200930653820e40f9a149b0420829d40d7e0aff01ee81a7407ee0f7902a4820fc15be001b058540fde14060a75021d81ebc10860e6f02fb83d2407db05b9020540ede0ab2105f0779820f411d207af0a448403c0eb60759065380ecc1c960de902858133c107e0147053b835ec0036039b076940d3e2bae084b04038254c29360841015b8001c069a05590424811442426090d02d5804941de6083d0114826040d6e00ef067a836c4030e06510a1182b7c0c1e0b5707af8179c1af5004b8aeb8001c109205ab02ac80494069a105f0779820f402ca08e903ac81d6c0f5e14890807837e42a82045104fe8100401260ca7041c81f340c8e0f6d03068183c0bbe05db02ea829d41d1a0a65013280d3c104203d502f6810e40fe6084301dd80064009609a3001984d040713156f041f40d3e2bae000701a68049408a205ab082f809940d7e06b704fe8100414ea080702ac83bcc107a0165047481d640eb607af0a448403c1bf2154100498329c0f9a149b0420810f407ba0a03013b8006c107e050b068683d7c0bed02778077824340b56045101a6800cc28de00d50354854bc099e092f0683409960ab203b30725837a40a1601f386d38133a034f090d04748575c108e01ad03ac81d6c0f5e14890807837e41302093d0003815640d6e00ef0ae18028c051200ab013f800cc04ee001b00c0c4474109901658a2681e42024b000702ac80d342bae149b0355800841332099704ca8262c1336016502268289407960f3d078080ec424aa14170341807cc030202650388843bc034e0777081d82284117608ab04178403c054a02c900758385c195202d30487804942a260cc1047680b7a034f149b000381aac02ca03cb01a680084089a125502ac8505c03e60181087781c4404ca0f0904d28266c132a099904cb83c042bae0a25079e824f4069e0a3f08c78069c114a0829044e825fc01d602c90729806d42386079c80d3c001c02ca0a2501a681aac0ab2002101e58505c069e0e8b02638113403e60181051f8463c07620373049e8526c24aa10ef0388809940d06099b04ca82664132e0f010aeb83cf4131603b704bf8069c036a0bf308828542c232d01a78003815640d56002104cc8265c132a098b04cd80594089a0a2501e58575c1e7a0f0101a684954076206830a0b807cc0302071101a7828fc231e0e8b026380edc098605a101b98389c1c8e0b73049e8526c21de02650784826ac07120da503c781e7c254607a9098c84414237e137908e08069c1dda05630ac140ede106600eb0a8a836940f4d034f8a4d8001c0d56016501e580d340042044d092a81564282e01f300c0843bc0e22026501d881a0c1e1203890aeb828941e7a098b04cc84d741482118f01a782294062e0c2081a7c001c069a002100b2811340d560f0904d280f2c0ab203b101c48526c1332098b09ae8278c210615d70512829041f46141700f9806040e220f3d01a78441c103a08c30af681e9a03e7070b032a851e2030300070355815640042016501e58505c0301) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd50055823a4130200930228820e40f9a07cb041b8526c1082064703068183c057a05db02ea829d414ca096700638208407ba00e5005a81b2c140600a304a98094c04ae00d10a938338a018f0a75021c817b4076a09a30062c4d041af604ce805ac29d40f9a083905328259c1d1a07af03ad80f0c077e0d0f040382434015603c903c88156420be) (ReplayFast.packedGroup 1 0x16b105f03ac81d6c0f5e14890807837e4079a084902d581564024a0ef3041e806b42a76))))
def a6 : List (Nat × Nat) := [(37,0x7083001600a905002640f0029), (49,0x3841800b4054828013208703c0140060029), (90,0x7e83841920c005a02a414e0a104c822010c078038810006a0300148090030011), (98,0x3a01cc0d806b03241880c00440214090040), (99,0x3e41ee0e806c03241800b805b829c1320880428120080018), (146,0xe10548264092029), (178,0xe106483001600a00440214080010), (192,0x2000e106c03241800a003f018009c040), (211,0x8003c01c20c00548280132090034013406a0290130064022007), (249,0x7b83a01b00ce06483101800970440214090040), (288,0x11104f01fc09e03e010007c02c00e), (306,0xf707403841920c005c02801320880428120080018), (315,0x3e41d80d806482d01600aa054828013209004302140e8055028012006e03501800a40320110070030010007), (423,0x1f80e106002d01520a004c82140f007102800a403200c), (452,0x44419c0c0043015c08002600b0044010007), (475,0x3a01c20c906002e014e0a004c824011008602801200800300130060022008), (502,0x7f83ac17c0b005782a811c02e), (507,0x1d00e106c0324140091044021c090010), (509,0x4802180ae05002780c004c0160088030010007), (516,0x3a01c20d806483001400880438120080010), (517,0x78024010007103701b00a00300088038018008), (535,0x1d00e106c032418008702a812008a040), (541,0x14c07403601a00c904402140e205c02a8134090011), (562,0x3841800a9053828413208603c01c4052019), (566,0x1f20f706b8300080036)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x701a68156420be004b01bb80ec4041600f7035b816840b3605a702d5803040eb6083903e681ebc1d4e083d0474826042a1e102103ac85224201e0df9065380974127a0339019580c941096084d0ad98291c1ebe0d390826820fc00360033014280b6c04fe02d3035c809cc0d7e0f7103f94012e2bae075903ad81ebc2912100f082f803041bf209fd0653800f404ba093d00928001c0ab2034d04038243401e2004b0779820f4035a08e9005a84314015600a300d3c024c00fe0e8303f9402d62bae105f000381564024a034d002583bcc107a00c100d6800f4100e00f1048681d640eb607af0a448403c1bf209fd065380974127a02650189810041d060a2903f9802d42b86007f00d380eca062715d7082f8030400960265000381564024a034d0779820f4035a080703ac81d6c0f5e14890807837e4194e003d012e824f429360841004980edc0d7606c1095a8069e067201a68132c0494000e055901a6854fa0183000701a68575c0f220a2700224012e007a15d70403803c4121a105f012e820e40f9a075b03d78526c10820125000380d3407de03f902d58169c0b3605a100228012c079a03c901df80f0c0182051f00d1806b4107e083d00db83bc4090e084b01bd839941e16025780fa8210a0183003d0aeb8201c01e2149b042080ab4121a025d049e8018c109613eb04a984f7c299614d48031c575c0eb2075b03d785224201e0df9001e803c4121a0ca7082f80974127a083903e68001c069a01b70687826042b86153b019280a140156084d013f8028c11ae0083003f820840fe6047902e182bac179203608025c575c000e034d082f80fe4008a05ab001e8201c01e2149b042080ab4121a012502ac8484c009603b306f48018c0a3e01a300d6806ec09a2083f041e806dc2562084b0117825fc27d60f8a8031c575c000e034d082f80fe4008a05a702d580fbc007a080700788243404ba093d0a4d8210400c600b500db8212c27d600a0805ac1d640eb607af0a448403c1bf200f104868329c04ba093d02ac8260411d215c3019c80c94066a084d07af820fc003600330142802ac04fe00a3013a809cc010607f30410811e40716036105754018e2bae000701a680fe4008a059b02d3800f4100e00f1048680974127a149b0420804940ab20677028e8423c09a2006305c981644109603330050c254c29a90063827f815141af5004b8aeb81d640eb607af0a448403c000e034d082f80fe4008a0df902d08166c0b4e05ab001e8201c01e2090d065380974127a083903e68526c1082020b033383c2c109601b704c0806b411d215c3019c80c94034e084d046b8020c00fe0d390019820840fe60285005580b6c08f2027f0aef81ae40c69004583c880f2402c9003d8aeb81ebc2912100f041c81d640f9a075b0a4d82104024a000702ac80d341092045102d5802d400960a1f051381fcc0f220df9001e8234413160ed50217837dc107e090f04738068c04ae13c0801ec018c079a15d7005a8012c144e0791050f81fcc127a00070424816ac08a207af0a448403c0eb2075b0a4d82104024a055901a68417c194e0ef3000c820f4205e01ad04748060c069e00b50aeb8012c144e07910003821240b560559009280d3420be0ef3041e806b4127a006301e68287c0fe607af0a448403c0eb60759065380064205e007f06fc828a408a2003d0050820fc008a06510853402860f5e1489080781d6c0eb20ca7082f815640a16134106868133413460843025380ed400ae0cd48022c575c100e149b042082124000e05ab02ac811440c1a02bd0307800f4016a004b01f48287c0fe607af0a448403c0eb607590653801fc069a0a2703c8800641bf20a0f003180efc20ea0125082f83bcc107a08e906588282c121a0cb5065c831ac127a03cd081780354018201ad04c0828a4141a0a11041f809cc1dba10a707a9802f4014209190066832ec008a0c6d01da831bc1b4e1431063881334109a0d0306398161406260cb3065b400f62bae08070486802d400960a2703c8824f400c603cd0003821240b560559009280d3420be0ef3041e8287c0fe607af0a448403c0eb60759065380064205e0183006a8030400fe03c301df8283414220451041c81f342936084101d7800f401de0e0b067a8422c1096056f0323853a40c4206bd055c80334109a091900e3c09bc017900638aeb81d640eb607af0a448403c016a004b051381e441bf20a1f03f9824f4000e084902d58114429360841009281564069a01c704688262c1daa042f06fb820fc121e08e700d184f0400c611d306644071e2bae075903ad81ebc2912100f005a8012c144e079106fc8287c0fe60a29049e8001c109205ab02288526c1082012502ac80d3420be0ca7077980064107a01ad0474800cc0306026500e380d3e06ee0f6d070583d841095026583c8815641de6083d0474806b4130208490725809940a16060f041f8194422fd01c78aeb8201c121a00b500258289c0f2200070424816ac0ab2012501a68417c1de6083d00d681d640eb607af0a448403c1bf2093d050f81fcc194e00190474800cc01aa00c1003f8114429360841035b80d3c01de0647030681af42a5e0919005e809bc04e60180805ac575c038e08468025c575c0eb2075b03d785224201e004b01e481e441bf2093b0003821240b560451041c81f3429360841009281564069a00b504688262c1daa042f06fb820fc121e08e700d18431404af01830664801041d0a080707e7857a2016b15d703ac81d6c0f5e148908078012c0792079106fc824ec079a00070424816ac08a2012502ac80d3420be09fd077981004107a01ad0232802d41eda10b1042583f4c268204cf02658369c0b1e060e805ac575c07920791049d8001c069a105f03ac81d6c0f5e14890807837e4079a084902d581564024a0ef3041e806b42a76030304c081144293608410403802d4109602b704a983f4c045202fb09a08133c0ca21423053b8094e15de0d7a805ac575c100e090d023280f240f22093b000380d340169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb501e680efc078610c5091b80a140672032b0192809fc1096084d05238018c1a1e0b1f0216845440bb2058305538404c146205bb0318402d6000e05a702d58575c20be075b041c81f340f5e004b0753820f4130200c101a68408406ee003d012e824f42936084102ac80ec401ee020b005a83e1c1852031388468212a016b149b0aeb82104007a) (ReplayFast.packedGroup 0 0xc70ca7001e80974127a03ef02d38166c0b42))))
def a7 : List (Nat × Nat) := [(30,0x1c20c005482640f0029), (34,0xe106483001600990440214080010), (37,0xe106002e01680a904c82180e2029), (49,0x2aa03a41c20c906103001700b5054829014409904a024812008a04302140e206c02801340800290088030014008), (80,0xf005a02000fa07103401540a003801a80c0048014), (96,0x3841800a904c8214052010), (211,0x1d00c005c02a414808802000a404e007), (227,0x12e05701fc0e203001780a804c00e), (297,0x10007f83e41d00e606c033818e0c005c02140f0040), (299,0x1ac0c003c81640aa040), (306,0x1d00e105c02a41400990488214052011), (393,0x1800b805a826410a07c03c81d40aa040)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59b02d080ebc0346083f01f780d340ab2093d03ac85224201e08d106fb8243c079a0df900d6820f4024a0ee902528262c0912156901da839f4104200eb05ae8210c0376051f047380f0c077e09fb05238343c0ad61561087582134064a0e77016e8330401460041003e810b4085207f305438404c0b7a104281dac239c1316104504d283b9c076903af83ac81d6c0f5e14890807823441bee03c903c88239c1bf203c301df80f34127a083903e684314050a141904258343c075e064b031e8161c207e0de50a02821340fe602710136820fc07b304a5098440ebe10960a4703c8820e40f9a0ba708a8820f40ade033984c0804b41e7102d3805a827ec2bae075903ad81ebc2912100f0025823441bee090f04c5800f404ba093d0a4d82104024a000702ac80d3423a6033906fc8239c07b202d3076a810bc1d52083f065f833240fe601a3005184f0401260333851383a2a05a715d7000380d3429360841001e8012c075e055901ec81d640eb607af0a448403c11a20df7005a80ce411ce0df908e98243c1316025d041c81f34024a03ef02d58166c0b4202d300d1806b4107e083d025283ba42242110b01998212c065602a5016740cce0ab2034f0ab080b3a05a7000702d3816ac2bae034d0a4d82104007a004b01d78156407b2025d049e80ccc05a503e9819583e1a075f01f5010580eba07b300f70075830b4104103338aeb8001c0ab2149b0420800f4127a025d00258262c0eb2075b03d785224201e08d106fb8243c016a034d08e980ce41bf205a101ec80ccc107a056b01a7814440b4e05ab01f780fc40d6e03e9021cc2fbc109903f1800381564007a034f0288816840b3605ab0aeb81d640eb607af0a448403c009608d106fb802d4067208e706fc8526c1082034d08e98243c1316025d041c81f34024a03b308938495413561561042182e4422160d8a81f4c575c0eb2075b03d785224201e004b0468837dc11ce0df904878262c007a025d049e8526c10820125000381564069a06b7010582e4c0d6a03e9014280b6c1dce0de501688134404da02c30a0140fa60416075903ad81ebc2912100f0468837dc11ce0df904c5800c42826005d05ae8210c058602d101758557c03d604ad026840f6606720125000381564069a15d70a4d8199c2aca051d01d98446c1e85033984c580494000e055901a68575c29360791006ac453c2b3100b58aeb81d640eb607af0a448403c009608d106fb8243c1316093d0a4d82104024a000702ac80d34100e0041005a83b54085e083f006a80f340792079106fc8239c03460cc906ff403562bae004b000380d340ab20125005a83b54107e149b0420810bc0eb2075b03d785224201e08d106fb8201c0082003d007880ab4121e098b012e824f40812159b06fc8239c250e01a301f8833141096152f0494809ec069e083d09fc8289c030500b58aeb81d640eb607af0a448403c009608d106fb8526c108208070020800f401e202ad04878262c04ba093d041c81f34024a000702ac80d3407de05ab02d38166c0b4200b501e680f24077e03c303c8837e411ce00d5028f8068c035a01bb041f820f41dd20489088580fc4198a0cc904258396c006a056b0687824bc213e10eb05d382084109a064b0547403560f2208e7040380104107207cd03ad81ebc00620285006a8332428320e5b00968212c125e0929041e8343c174e064b013d402d6000e05ab0aeb81d640eb607af0a448403c009608d106fb8526c108208070020800f401e202ad04878262c04ba012502ac80d34016a0df9047380ce40a3e01a300d6806ec107e083d077481224221603f1042580d3c17260d8b01dbc15ec1085033980258575c0eb2075b03d785224201e08d106fb8526c10820807002080fe4016a018306fc8001c0b4e05ab001e803c4121e098b012e824f40ab2034d01db80ce406560335042582eec0666083c81dbc1d640eb607af0a448403c11a20df7040380104055a1235095a807d4075f1255042140d3e0672033505dd40cce0b4e1545009680ce4064a033505dd8213427f2111c80c1c262c000e055901a68526c0cce150f01d984eb4134a09e306fe402d6131601250003815642bae149b0acb81e420097003d012e824f42bae07af0a448403c0eb2075b0a4d82104024a000702ac80d3420be0ca70060837e40096044502238029c08a203fd04108201c1de60083048680ab4107a00a300d6823a4051200ab00c280b74218a00b5028d8511c211614970ac8402d6127a05590779820f411d201ad03ac81d6c0f5e14890807837e4218a0981012e83d041ec603390192821341ebe083f000d800cc0a3a0e190031c56442115004b8aeb81d640eb607af0a448403c20be00c106fc800f404ba093d041c81f34024a000702ac80d34009603770753840842a1e083d0474802d4079a10c501428018c1096032b07e98511c287d006380318012c2bae105f04fe800f4107207cd00928001c0ab2034d0a4d8291c03060a2909e58511c0e8606db0200829dc1342048d0aaa4060e2bae105f0060824f40eb6083903e68001c0f5e004b0753820f411d2034d081081d642912100f06fc802d4218a0183014280f0c077e03cd0031826040ab203770a87827f4007a025d0a4d82104024a155b07a0809fc0672032b0192821342af60ab9041f83d4c2266027503f98287c1d060e7901ec84552016b15d7082f80304000e034d00258408406ee003d012e824f42936084102ac80ec40d7606c1007b8082c016a02d3842584fac1f0d00b580258001c069a05590aeb8417c06ee03b103508526c1082003d0105803dc0d8206b7035d8018c0182075b041c81f340f5e0ea7041e823a41302150f081081d642912100f06fc827f4194e025d049e856cc148e108d058f830a40bc603390192821341ebe083f000d800cc050a02db013f80b4c0d720273035f81fcc1d060f7101ec8424200c715d7082f803040eb6083903e68001c0f5e004b0753820f411d2098101a68156406ee150f081081d642912100f06fc827f400c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b0468837dc121e098b001e80974127a083903e68526c10820125000381564069a03ef01fc816ac0b4e059b02d080ebc034601ad041f820f4094a0ee90244855a4076a0b5d073e8210c104201f501f88212c065611bf089481fcc0b8a0c310a4940fc6007a15d7002581d6c107207cd03d780b4c0792079100038526c1082025d005a816ac0b4e) (ReplayFast.packedGroup 1 0x870cc9001d8010c1b020821007585072075f15d703ac81d6c0f5e1489080780b4c0792079106fc80f34016a))))
def a8 : List (Nat × Nat) := [(33,0x8883601800b504c824011008704201e40d0055028013c08804001800bc0520240088030010005), (37,0x3841800a904c82180e2029), (49,0x14c08003841b00d00648314140085038815409a011), (90,0x7083001700b405482640e2029), (106,0x3841b00d406482d41520a004c82441100870420120052010), (193,0x7082e01680b0054828013209104380a4028011), (361,0x7083001700a905002640e2029), (409,0x3a016a0a90530264122088), (412,0x6602400e205c02a814009a0300100044010005), (423,0xfd070836019a0c905002040f2071), (471,0x7483841800b805482640e2029), (474,0x6c033c18a0b804c825011e08804381540600240100044010005), (475,0x1c20df06783000ac040), (492,0x77037819e0cd06482bc10e04e), (500,0x3e01e007d03c81c40d005802a8140070030), (540,0xe106e03601a00c005001f80c0040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30d870f800d40f1901bf8ac9806fa04b300a70aeb800bc07960a25022683cf42b2601d704c9826341322093d00038169c0b5600a901a68156421020125088482074121a00f109098077c000201e5012c8222c0a220ef10243826fc06e204d101818230c061601a300dd822641cca12b104578158c03ea0e77068980bb4125e092907b48120c1afa08008185c20742b26034d095a848d403ea08af06cb820cc060b02c509a540c0e0c8a0fa3071582864258a0d7e812cc44240002081d0078824342b26093d02d3816ac0152034d04c0806b41df60c29095a80a242b8d01e581e583cf4103a00f104868564c127a06590192838ac16d608c30231854bc286e0f7480efc264c132210e9001a81e9a03af00a7049e8001c0b4205a702d5802a407e6034d001780f2c0ab2044d08408575c144a0f3d00928526c2582105d01528075c03860a3f07238424c03be109700f2803dc01d600f1082d8573c266610ad07c18430a03cb0007001781134079600a7051284b042bae0f3d082e8075c069a05590054816ac0b4e01c307238424c03be107b028880494212e0b73051f80a9412fe093d02d080fcc2102149b00ec8068c0376109d00f28573c136209b5083384cfc04b204ed02c0834241fa210c30138807d41c050259884e841ec0a22109302ac83174151a10c3025f8406404ab0271028140796005e0a2501e58575c1c8e10930713828fc089a0f3d082e825fc2582093d00038169c0b5600a901a681564210206a101d981a2413d212f3016a80bb406220f690712842ec0db20e45062e80e7203bf02a5049e8169c0b5600a901a6806b41df602ed073b8430c03b200f700758365c20b501d98152825fc1f0e0b770979846920387105d0152825fc127a120300e18243401e20953010e808bc2a5e02e1096684cd4212501d780538575c005e03cb0512811341e7a105d0152825fc2582000702d0816ac015203f301a681564210201250a4d848441a02114f028e841ec1a160d71011483e8c212601c30ae781a8401e2154d01d980c4425e602d480e1c4174054a120300dfc243401e2019b84a98484c1b6100a78003816840b5603f301a6800bc079605590226842042bae0a25079e8526c206e08bf0053828fc06ee0d6f035082cec1b7d00a78003816ac0ef6077d01a6800bc0796055902268420410ca07e5078b8403c206e004106fc8329c2bae0a25079e822fc12fe093d02d3802a407de0125040d8243412a61213015b806cc10620f67046080c8c00860889028883bc4090e037102688029c094204a704568030420e20db1017d806ec012e00ef018784ac40766028102b18015c0716026f04f0833640ffe001d06f1405f605f6030d0ac38051e038601d88060c0874045e12b08053c16ac10360953048682194127a059b02d3802a4069a089700a38068c096614d500778365a008701ad0ac04010610ca07e5078b81e94006b09b9016f400be024a000702ac80d342bae149b042081ebc0eb607590a448403c007a00430423851fc145205a7042580a94006a044502238029c08a2082104038254c005e08d10a2e810bc1bee084300208396c03ea02e100f28368403ae065701148520a005f15d7001a8111c100e045100538010c108e00070a3f8212c069a012502ac8511c0a3605a7001e81ebc2912100f03ac81d6c29360841082f8329c01820ef30247824ec1bf2083d01148260c005e00b5041f8367c1a1a084d042180c8420460f80805ac23a40036019b058583612005f15d700218211c000e147f04258169c0ab2012501a68417c1de6083d04c18526c108202290060823a40eb2075b03d785224201e0df9001a8111410420ca700418511c091e09a309e58423c0ce2155100178279c0cca0cd701ce8361422310035800381564069a01250aeb8010c108e13cb02d381ebc2912100f03ac81d6c29360841005a80f3407920791049d837e4006a08d104c583b54085e09ab06fb820fc1d0a090f0473833241d9900358aeb81d640eb607af0a448403c016a03c903c8837e4127603cd001e8526c1082004304238001c28fe084b015280d34024a05590a238146c0b4e0a29082f827f41de6048f024683f4c0802083d0049808a41306019b041f8367c1a1a084d042180c84006a017d00df80c44014b0f810052839da037f0e2506e0405f6293615d7001e8010c108e00070a3f802d4079a03c902d381564024a034d082f83bcc288e048f0514827f408020093028d81e440eb2075b03d785224201e0df90425824ec1fa6083d00cd820fc1a1a084306cf821340642003509e5829dc194e03c301df820e40f9a06c1036e81934176213c702d9839cc233900d1816c80b740622003f857e8028a006b084100fa8212c107a0983011481e4411d2075903ad81ebc2912100f06fc824ec054a07cb041b8201c121a00f104a9838941b620305018380c340606030b0672800fc014600d100ef800d402fa0977012a80964128a01bf00e0851da016b15d700218211c000e147f042581564069a012509e58169c1452003d03d785224201e075903ad8526c108200b5082f832a4085e09ab04d681024121e0e8b06fc8239c291a0806805ac00f4293615d704208010c108e00070a3f8212c054a034d009281564288e051b02d3803041de60e4b024781234107a06c1007b8082c11d2022904c1802d40d420dbf050c824bc278e145f032b8213405f60311018583e041b0a02d3888c8210a016b084104038243424260b71067a4010e007a149b0aeb82104024a000702ac80d340096004302228111c014e03eb022880ff410420ed50217820fc016a079101e481022016b075903ad81ebc2912100f0468837dc100e004101568243c1316025d049e837e411ce01a30664832fc198a00a3055d801f401be07f3011684ff403ea0b5d04214010e2bae075903ad81ebc2912100f0025823441bee090f04c5800f404ba093d0a4d82104024a000702ac80d34016a09fb016980f340792079106fc8239c075e0ed5021783aa4107e07f300d18010c1bfd) (ReplayFast.packedGroup 2 0x22f800380d34005e044d05128575c07960f3d0054816ac0b4e03210195825fc2b26093d009281564121a00f104a98484c26da01bf002184b642a5e14d500fa808040416022f01468147c03460de9095b851120643032b04bf8564c1326098d04c8824f407960559084080c34121a00f104a98484c26da01bf0a97853540402022f028f82fbc27cd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x34881d7c0cac2b26093d02d3816ac01520a25022680d341df60043014480bb4125e092107d18120c103e0e77040a80ebc01ee00eb06cb82012075f00a30a4c801fc1875) (ReplayFast.packedGroup 0 0x1a4c082c058a))))
def a9 : List (Nat × Nat) := [(23,0xe106002a4132029), (26,0x57e0708324182092048822010a010), (31,0x2f812807e02000fa07403601a00b803801800a404c008), (32,0xf8070832418209204402140f0010), (33,0x7e03c010007d03a01c40d005502680f0060011), (82,0x2f00f804001fc0fa07903a015c0aa029), (83,0xe907082a413208603c01c40aa029), (90,0x33012006c02e013c09a0440180044010007), (96,0x7083601a00cf066831c1880a003e81740aa04c), (104,0x3f010007d03c81d80e806c03401700b003801800a404c008), (163,0x15406a01d00b805902b8154088014), (190,0x7e035010007d03a01b00b805702a8110078014), (205,0x7e03601700b4050026411008003e81d00d805c02a80e006a024), (223,0x3f01b00b805a028013208804001f40f206c02e015406a029), (225,0x1f80f807803601820b805a0280132088043021010007903881a00aa029), (235,0xe907082a413208604201c40aa029), (236,0x1f00f005c0280132088043021010007f03e81e40e206802a8140070030), (239,0xfc070832418209204402140f8010), (242,0x1c20d806082e01680b004c822010c08103e01e40e206802a8100052008), (279,0x7483841680a904c82140fa079038815406a029), (298,0xd0067832818c08e03f81c40de04e), (300,0x1d20e105a02a413208603e01c40aa029), (361,0x1d00e1064830013208802b0138090040), (385,0x3fc1c20d006683101820b805802801380920460228098040), (386,0x1f00f005a02000fe07903a01c40d005001b80d4060014), (389,0x3f01f00f006482d01520a004c82000fe07c03c81c40d005502800e0060014), (390,0xe106483041680920440214068010), (400,0x3f01f00f007083241820b805a02c013208804281f40f20710340154052010), (420,0xc905a02a414009904401fc0f207702c81580aa034), (471,0x3f01d20c906082d01520a004c81f40f207102a81340800340148044010007)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50473803c424261545044581444032608c301858068c11320ee908858362c1582125504574064e07960f3d0ac9819141f460b6b050c829041a2602010ae9403a600c20031049e8029c132a00a9000380d34005e03cb02ac81134210215d7051283cf40cb2032b08c780c94066a0e2b08838207414760a4104618118c08d2000500788484c17720f5f04198200403060b45044c854e4283900618018824f4014e000702d3816ac0152034d001780f2c0ab2044d08408575c144a0f3d0030803a41c8e0e27006a81e9c0f52097f01528078c21a212d700c9803dc01d6114c80c9c30a41c0601930137809c40f36078b025280d541dda022f82bc837b203c7000702ac800bc0796034d02268029c131600d50aca8474c121e099b02d08169c0b5600a900928526c0f32012d047582ad42b3e159d004f832f201ab098b001780f2c024a000702ac80d34293600d48074c029c000e05ab00548575c005e03cb0512811341e7a055901a684f2400ce078d03d3803c412a6121309b684b6403ea0d5c8033c262c005e03cb00928001c0ab2149b0acb401861336099901958463c21d20a17016f400c6127a00a704cd8262c132a099900038169c0b5600a901a6800bc079605590226842042bae0a25079e804940ef60f17045f8403c12fe0ca90487808bc147e0e4707138474c188e08c1012c837e42a8a08890288843442aca0067078481adc0062009700748018410620eff067e8116c255e119e8018c00bc089a000701a681564024a00a902d58169c014e093d0aeb80f2c144a0f3d045f81dec1316099508408266c13320f170807832a4121e022f07138474c147e0c4707238230404b20df90aa28222421a200670784855940b4201e301598253412aa0031098d4019e0a2208e704bf8262c135609a505c881224197a0bf501408068c04de0271018181ffa006308e7063483b04119208bf04bf81f8c10c6099b04c582664006201a3044b812941dd20489077383334197a0c49014083bdc04de0271003381ffc208a0303822e843fa00630bf5014280c3c00620c49003383bda056708e70487822fc12fe077b03f18218c127a098b01598068c112e0ee9024483334197a0ceb065f8339c0606030081cbc252405de0cf08159c25fc127a0bf50ae280c3c1edd01e3800381564024a002f022680f2c2bae0a25079e802a40b5605a702d08029c045e08bf051f8311c1c8e08c103bd82654069a108104cd826641e2e100f012c837e413160ca904738243c23a61545044481444072e156508688389c12fe093d01f980fbc0572042b0214828c4075e01e301d9826ac134a0b910244832f417ea028100d1809c421fd01e384188218c13360c69076082324118e0c83064083254117e099901d68078c129a0955064d84c6c18fa0c79015981f8c127a0bf5014280a24006200a30033801f4195e046703ff40ebe2bae002f051280f2c1c4e0a310003816ac111210d1028881dec014e098b04ca80d340ab2044d08408266c13320f170807832a404b208e706fc8391c11820f3d045f828fc188e090f04bf824f40b4e00a9077f833f4082e09e103ff8404c0ac6026f053f8135c050204f70244832f203c708c1045f81dec0fc6086304188078c056701a3044b812941f7e1121092c4078e056601e304bf824f417ea0285014480c3c263e0031005182d2c00ce145481cbc1dec1316099501a68420413360999078b8403c195211d30487822fc12fe07e30431824f40d420953015b80ecc185a09ab041882e4401ca06d706668339c197a0ceb065f82d2c060709170140854ac0146097504a480bbc01620cf0812cc029c1316000702d5800bc0796012502ac80d34293600d503d2408be000e05ab03bd8029c1316099501a6800bc0796055902268420413360999078b8403c1952090f0aeb828941e7a08bf049e8169c015201250a4d8206c12a61213015b808bc03060df9012c8010c111203030072803bc2a85030383bd8262c132a108104cd826641e2e100f06548239c103602b709098254c2a5e14d506628068c02620ee9044b409660ef6099501e5815642102099b04cc83c5c201e0df904c58561419520f3d045f824f40cb20c47019180cbc1c560a3b05208230408c6046905dc84d741ebe083103ff82d14076208970a9c803a42839022f80538262c000e05ab001780f2c024a05590a4d8565c0f4900a78003816840b3605a702d5802a4069a002f01e581564089a10810aeb828941e7a149b0053821840fc20777081d822840ef208b908188403c194e0035049d837e4045e0a3f0753835bc237611b88117c22e407960f3d045d80a940ab208190486803c412a612130a9780b840366082f07b3822f425920e77074b84b62006b086103f0840ec006a07a28053c001c0b4205ab0aeb800bc07960a25022683cf40ab2034d0a4d8029c0ede08a3082a80964147e022f08d9409662936000701a6800bc144a03cb0068811340b5608a309598575c1e7a08a5042b81f640ede093d02d3802a407e60559084084d84102600f104a98075c1102051107788121c137e03710a5880c0c259a08a680ebc24f4035a13d509ef80dec274d00d18a2681e72014f000702d0816ac2bae002f01e582894089a0f3d02ac80d34293600a700eb80344147e0d6f0117c1a8420dd00d180eb8264c131a09910053824f4000e059b02d3816ac0152034d001780f2c0ab2044d08408575c144a0f3d00928564c04b2097f019580c84045e0e1f03a885004201e0ca701d78203c0a220ef10243826fc09a2037101818207c01a200f7007580ecc100a0397040a854f403ea13e507c1803041c3603bf03f840346014e01d7012c808bc2bae002f0226828940796000701a6815642102098d079e802a40b5605a70190850040ea20e1f08078329c075e080f02888121c137e099104c983bc406e20303040f8049409a2032b04bf8564c127a034900d1820441cca00c1040a807d427ca0f8300688386c0fe213ff01dfc24bc1c8903498195825fc069a0f8705bb807d40691) (ReplayFast.packedGroup 2 0x81f04468254c242601ad0a6a4078e07960f3d0ac98262c1ece0fa3049782904008612a70407820941106121309674060e13160999001780f2c144a044d000381564069a149b033384eac0305019380748029c2792149b000380d34005e044d04c5815640796158500188575c144a0f3d0ac980184127a099502d3816ac0152108100928441c103a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf3d00f180a0404b1030384c582664242613ab002f8501a05031593049e8169c0b5600a901408203c05670953096684fb20503093d02d3816ac015201ad09ea80d2204b3) (ReplayFast.packedGroup 0 0x3c7093d02d58575c144a))))
def a10 : List (Nat × Nat) := [(24,0x74838415209903c01c40aa029), (26,0xf0070832418209204402140e0010), (48,0x7483841520990388154052010), (51,0x7082d0152099048821c052010), (83,0x1d20e1054826410c029), (104,0xe106a03241600a004402140a8010), (106,0x7082d4152099048821c052010), (116,0xe907082d015209904081c40aa029), (193,0x7082d0152099048821c052011), (201,0xe907082d015209903e01c40aa029), (235,0x1f00f006c02e01680a004c822010a08003e81e40e206802680d4052011), (241,0x1e00e907083601a80cc06483041700b4054828013208804382000fa07903881a00aa0380148090028011), (279,0x7703841b60cf066831811c04e), (345,0x7e03e01e00b404001fc0fa07903a01c40d003801a80c0052014), (385,0x1e00d806a03301700b4050026412008804382000e206802a80a402a011), (420,0x1f00f006482d01520a004c81fc0fa07903a01c40d005502800e0068030), (459,0x5501fc0fa07b03501980c804201700ac04400a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71583e4842f20e2707e1081d40f4607a20e3a8131c098c1cf505a582d283aaa079f03cf070641c460b520e348386c1bf41bed070b83af836a20e130cf306db41c1e13ee0dce8163c0b1c1b990705879183532089f03d1071c4112e08960d44812fc097c1cc503cd822780f320e07078507f941bfe106e0cf682f0c213c192d03bf84d9851b2057305e1015c40136009a03be80f1c271c03c5047182db82b520327047100c941bf6131a113e82dbc16dc2395005983c284c6200ab09e704d28013e073a005908da82df413260f5b04e2801540ee20ca7080784bfc13a60859064883204192a09d1002781f6c18ea0caf063c831f4193608f5097e4184e14e603e781f180f9c13ea0d8708b881fba0aaf0a370a36408460422020502ab8157c10e102f181788184c191906dd80d082d3a0db708e107f441b6612660bd0836bc2f34166d06cb847083f920d6b051d054841abe149a0b068224c112415ed069d868282bb2033f019f060841a56127e0b668347c068c162d068d84e182b6a0d13050d060441a1e0a1a0c0681a1c0d0c18090261813082eda0d0b093305ce41a0e12660b7e8340c24cc17490677849b82d920ce3093d0595419ae03420b3c8331c25041651063f831f83e5201cf00e705594197616d60c4c82a5c152c1789065b803d82e3a0caf0bcd05ac4194603420b3e8326c0cbc1699064b87e882d4a0c8f09f3058c41916203e0ad68320c372415a5063d84f982eba0c570acb05d04188e1a920b0e8310c1a041621060f849a82c520bef063d05a0417d615020b2e82f6c0c9c163505eb84e682b820bc701b505814176e13760c5482ecc2f8c10bd05d784a7830ba0bab09c105ed4174e11c20fea82b5c15ac171505d180d882d0a0b9f0add042441716126a0c5a82dec238418a103c581e28314a0b730a0f0620416d6127e0c18819dc0cec1795000d800682e0a0333019905cb416ce123e0b9e82d8c0664170d025b812d82e620b5f093f05ca4164601ee0b6282c7c2a1415e501a580d282c320b1b01a5057a4162e03560ae482b4c15a418b103c781e38312a0b130a4b060b4161e137e0c0282a7c153c17bd05858525830520b070a4d061340d16068a0c2c82c0c0f2c17cd03c381e1830ca0af70a2305eb415e614520bb482bac28bc1759056f851782eca0abb097b05c44156e138a0b6882a6c28b41701054984d882dea0a8f09c30563414d613920b5e8299c26fc16610531851082cca0a5f0a4b055a414b612760ae88014c23840051002784708009a005b08e100164149e14560abe800ac371c0029001386e38004a011f0909004740226121200888046c24240119002b8470800aa02e708e500b94052612b2014880a5c25640295014f84ac8053a029b095900a6404d612ae0134809cc255c0271013384ab804ca026f0957009b4009611c200248045c242401150091848480242002f0dc7000b405e611ca017880bbc239402ed01758472805d20a4b064f05554148e12720a96828bc291418bd05158522830fa078303c1060f413fe13e60c0c81b3c0d9c181504f984b282f6209ef08f705ee413b6148e0bce8271c28b4175504e1852382f1a09bf0a4d05d14137613920b3881a3c0d1c16b904db85908214209ab09b5026d4134e136a04e08265c26d409b904bd84da8137a097709b5027140ef611ee03bc822cc24bc08b103e584fa80f9207c309f501f040f7613ea03dc81f1c27d407c504b984ad83f8a096f090b07f0412d61392052e8259c27240a5904b184e4814ca095b09c90298412ae149a04b28253c2934097504a18526812e2093f0a4d025b41276149a04b481efc27d407bd03e784fa80f9a09330a4b024c4126e1496049e8249c292c0939048f85258126a091b095b07ef4119612b60fdc8231c256c1fb5045b848583f6208af090b07eb4115612160fd481e9c27cc07a5035b84d880d6a06c709b101b140d7e1362035e81aec26c406b904538526812f2073f09c501cf40e76138a039c81d0c2714074103a384e280e8a074f09c501d3411461392053481c0c270c0701038584e180e12070709c301c140e96138a03a481bfc270c06fd038784e180e1a088f093102d7411161b720452821ec36ec08a9042784fc8109a084b09f902124108e13f2042281b0c26c406c1041f84fc8107a084309f902104105e1b760456820ac35440cb903f186a88196a07d7092d020a40f3619e60c4481e4c306c10ad034b81a582efa057302b905d440efe072a0b5a81d7c2be40f5901e384fc82cd2032701010567403a6005e0031022680f2c144a003b051f8463c00c200a704c5826541332000702d08169c0b5600a901f980d340ab210810aeb83cf42936019301528078c064a00e9004f803dc01d603b1061680dcc104a154508cb40c96147e044d090980df42ba901e3849e82484121e00430aa9403a60062000702ac800bc089a03cb0aeb828941e7a00a70030800ec147e118f00c980a9412fe0e47049e8262c0b4e05ab005480d3401d201e30aa9806b41f0e0b7700fa8082c058a0c2d0181c4954105501e380188001c0ab2002f022680f2c2bae0a25079e8029c00c2003b051f8463c032602a504bf824f4131605a702d5802a4024a034d00028551403c601f5010584954110501e38a068262c059e0c2901768442c2a7204a50a22403a629c600e904464064e1316034d08838222c121e11d30074c00142a89003b80538262c1332002f01e581134000e055901a68526c01d2121309d5800ec28ad00e98aeb8001c0ab2002f0226828940796034d08408029c132a0031012c8078c0a22028100c9825fc01d213c9079e8564c00c2093d04c58169c0b5600a9009280734056614570a0080d2411ce01a3040883ba422160d8b016a833ec1aea08148159c24f4056501cd840f8538c26da13ed00df8001411ce01cd066240a060c8a0fa30715828ec14820d7f05dc846da04b300f70075803c4185a080480f1c526c000e034d02ac800bc089a03cb00548169c014e006100748060c0606019309e48078c0061) (ReplayFast.packedGroup 5 0x119705c8807d4220a11bf00d1809c427de0501028183b1409ca04e708ee40706014e098b0017828942bae03cb001d8391c026214e30018802ec054a097f0226828fc231e000700748144421a20e270030824f4133608d104ca826640b4200a902d58169c07de034d02ac8420429360125035b8082c059e0f87070180ba4034601e1025283ba42242048908b0833a403b6056d02ca831741d8a1459022e8070404f31199097c4078626ca046709ac404c6006200bb0152800bc07960a250226800ec147e118f0003803a40a2215d7072380184014e099b04c582654133200a902d580d340ab20125047380014026203b303208346c13560b910aaf8362c2ab202d48098c00bc0796003105128113400760a3f08c78029c131600070030800142a8a08e7005d80a9412fe00e90288843442bae0e470713824f4132a00a902d58169c07de034d02ac84204024a020b016783e1c1c0602ed08858068c0d72144507748269c113613590a0f809bc1afa0bfd050484b120177002f01e5800c4144a044d001d828fc231e000700748144400c20559005380d342aca15d70723824f41336098b04ca82664015205ab02d3842041e7a012504338230c208e071d047380014121e100f005d804c40766064104d5822bc2b920b908098c239c13160995010580b3c22160ee9044c8068c0f0900bb8030800bc089a03cb05128575c1e7a0867000380d340ab210810053826641316099b04ca8411c000a0031001d828fc231e00e90054816ac024a00bb01d9819042ace08ae805dc00c403c2002f001d828fc2182044d01e5828942bae0f3d04338001c069a055908408029c1332098b04cd82654208e090f00308001411ce0e270074824f407de012501d681a8c0ee2091d03c4809e403460899025283ba41f7e0b790098820040cbe0cc3005d41e26005e044d01e58001c069a055908408029c13360a250aeb83cf40e3a100f0433826641316099508238243c00c200050473800ec1c8e08c30018828fc231e00e90ab2824f4015205ab02d380fbc024a0785044c812941dd20b7907738197c0065078589aa842641001077180178113407960a250aeb83cf410ce000701a681564210200a704cc8262c1336099508238243c00c20005001d8391c118600e90018802a40b4e03ef009281dc403460899077483efc026208010943848020ee3002f022680f2c144a15d7079e8219c000e034d02ac84204014e099904c58266c132a1047048780184000a08e7001d8391c11860031051f8463c01d20511049e802a40b5605a70092809ec1ca60cbd016181a9c0ecf0d4b0457412ee149e04ba825ac2944096904b38528812ca09630a510258412b614a204ac81e9c244c07a504518528811420d4306a108fb41d86135e0b608213c271c084d042584e381092084709c702114107e138e041e8210c271c0841055784d98155a0ebf07ab0ac541cfe131a1386839cc4e4c2125073784d9847b20e4f07e5078b416a60b5211f8838ec1fa421d1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ab02d380d340ab21081079e81adc041602cf07c38380c062201a3018080bec03c202ef02b6816541d8a045d013c404c60176002f01e5800c4144a044d001d828fc231e000700748144421a215d707238389c00c2093d00538266c1316099504cc802a40b5605a701f980d340ab210810092804c429c601c101d9819041a36112704d2826ac28b2) (ReplayFast.packedGroup 1 0x1c1801d8391c29c600310152825fc089a0a3f08c78001c01d2051108688389c00c2093d0468826540152))))
def a11 : List (Nat × Nat) := [(6,0x8c02600c204901c006402c011), (9,0x42009002800c0040012004), (10,0x42009002800c0040012006), (11,0x420090018008002400c004), (18,0x43811c04e017007801e006), (19,0x43811c04e017007802000f), (20,0x43811c04e00f004001e006), (21,0x43811c02e00f004001e006), (22,0x43809c02e00f004001e006), (29,0x7483841680a904c81c40aa029), (38,0x4b821c06e017), (39,0x1ac0b604f025c10c037), (42,0xd605b025c11e037), (44,0x15f8120010), (68,0x49814c06601b00b804e006), (69,0x49814c06601b00a004e006), (70,0x49814c06601700a004e006), (71,0x49814c06601b00b8050027), (72,0x4980cc03601700a004e006), (93,0x1d20e105482640f807102a80e0052014), (115,0x8882d013007401b80d404e0240100064028008), (116,0x7483841980a904c81c40aa029), (152,0x1d20e105482640e205501c00a4048014), (153,0x51018806402a013008a004), (154,0x51018806402a012008a004), (155,0x510188064026012008a004), (156,0x51018806402a0130090045), (164,0x51818c06602b013808e006), (165,0x51818c06602b012008e006), (166,0x51818c066027012008e006), (167,0x51818c06602b0138090047), (185,0x52819406a02d0138096042), (186,0x52819406a02d0130096042), (187,0x52819405a0270130096042), (188,0x5280d405a0270130096042), (201,0x7f82fc07e037), (204,0xa603300d806102d813c09a00c), (207,0x1480880320120068027812c0920440180044018008), (210,0xb0038010006102a8134092020), (224,0x3a41c20c105802a414009904382100fa071032015408003c01c00a4032004), (230,0x1fc0fc07c03601700b4050026411008404001f80fa07903601a00aa0380148090028011), (241,0x7d82d8166032), (264,0x6c82640c2059), (300,0x1b00b4054828013208804381e4072029), (301,0x7802d416009904401e40d2049), (303,0x7803a40f2069), (304,0x78030012008003881240820380148080022008), (305,0x7803a40d2029), (320,0x7f83841b00d006683041700b00500248114040), (345,0x3f01f00f005a02000fe07d03c81d00e206801c00d4052014), (348,0x7c83d40fa075), (355,0x7f03dc0f2077), (376,0x6db07e83ec0fe07b), (385,0x1920b805b0280132088043815806c018), (402,0x3f01f00e406c03501820b5054829014009904401d00aa015), (413,0xa003000f206102080f8060019), (417,0x74037019a0c906202a412208c0438130090028), (418,0x36016e0a9050026410e018), (419,0x1ae0c9053026411c087), (421,0xd506482ac132085), (429,0x19c0ae04f023c10c00e), (430,0x19c0ae04f024011e00e), (431,0x19c0ae048023c10c00e), (432,0x19c09e048023c10c00e), (433,0x15c09e048023c10c00e), (435,0x19c09d047822409e011), (447,0x1a80b404c0254108014), (448,0x1a80b404e026012a014), (449,0x1a809c04c0254108014), (450,0x16809c04c0254108014), (451,0x1a80b404e026012a084), (462,0x1ac0b604f025c10c016), (463,0x1ac0b604c025c10c016), (464,0x1ac0b604f026012e016), (465,0x1ac09e04c025c10c016), (466,0x16c09e04c025c10c016), (467,0x1ac0b604f026012e086), (471,0xbc05c0290126034), (478,0x1b80bc050027412808c), (479,0x7502e815c0ab), (480,0x1a00a904e8264122010), (481,0x3841aa0b804e8264110018), (482,0x6e03401840c10510274122010), (483,0x3fc1c20d706a830413a060), (484,0xdc06c030c128054), (486,0x6082e4072035), (487,0x508244082021), (488,0x5082440c2021), (489,0xe405a02a014a084), (494,0x1cc0b6057029c10c026), (495,0x1cc0b6054029c10c026), (496,0x1cc0ae054029c10c026), (497,0x1cc0b605702a014e026), (498,0x16c0ae054029c10c026), (499,0xe605b02b81500a7), (501,0x1e00c005882b8150090), (504,0x2020fe07c03c01c00c0), (522,0x2020fe07e03e01c00c0), (523,0x1f00c005c82d81680a8), (527,0xf205d02d8166032), (528,0xf205d02d0166032), (529,0xf205b02d0166032), (530,0xba05b02d0166032), (531,0xf205d02d81680b3), (542,0x1f00c005c82d8150098), (546,0x1f00c005c82d0150098), (547,0x1f80f007683a81c80cc), (548,0x1f20f1070830817c0b50578288132092048822805c018), (549,0x7c82e4082039), (551,0x508244042018), (552,0xf206d03581a80d3), (553,0x1cc0d6067032018e086), (554,0x2640b203900e8068033), (555,0x2640b203900d8068033), (556,0x1f80c005e82e816809c), (557,0x2640b203900e806c033), (561,0x2a40d203901680ac053), (562,0x2a40d203901580a8053), (568,0x7782b80de04f), (582,0x2a40d203901680a8053), (583,0x1c80cc0640314108044), (585,0x1a80cc0640314108044), (588,0x1c80d40660314108044), (589,0x1c80d4066032018a044), (590,0x1cc0d6064031c10c046), (591,0x1cc0ce064031c10c046), (592,0x1ac0ce064031c10c046), (595,0x1cc0d6067032018e046), (597,0x1cc0d6067031c10c046), (598,0xf206b03501a6052), (600,0xda06b03501a6052), (601,0xf206d03581a6052), (602,0xf206d03501a6052), (603,0x26407201d00d8068033), (604,0x2a407202d01580a8053), (605,0xea06d03381980cb), (606,0x1d40ce066032c18404a), (613,0x1d40da066032c18404a), (617,0x1b40ce066032c18404a), (618,0x1d40da067032c18404a), (621,0x1d00d8067830c098048), (622,0x1a60c705b027812e016), (623,0x1ac0ce064031c112046), (624,0x1fa0f305b82d4152034), (625,0x1fa0f10740340182070), (630,0x1fa0f905c02d4146094), (635,0x1fa0e1050027412808c), (636,0x1f20f107283541880a4), (639,0x1c80b40540294112024), (650,0x1c20d505a828013a08c), (651,0x1f20b505482740ea015), (657,0x50018004101f00d4052020), (658,0x3e41c20dc0680304132060), (659,0x38419e0c10488238118010), (662,0x4a01500680148098022005), (663,0x3901a80cc06282100aa04d), (664,0x2f815e0aa04b824410e02e), (665,0x3b019e0cd065032410a04c), (666,0x3c81ac0d406983080ae055), (675,0x35013809804a82100aa019), (676,0x33815c097047821809e02f), (677,0x35c1aa0c205c02881400990490228110018), (678,0x3c41c20c105f02f01700a0), (679,0x4001f20e706b8324170078), (683,0x7502cc15c0ab), (685,0x3fc1f20f704f025c10c016), (686,0x5f01f808003e81ac0b803b), (692,0x3841ae0d50678334140060), (693,0x14c07e83841ba0c3036014009200c), (695,0x3c41c20a00488238118088), (698,0x3c41d80e806782bc122070), (700,0x4001e20ee07603841920a9), (701,0x3fc1e20ec074038415e070), (704,0x3e41c20c104c825010e018), (705,0x3381900c7053821809e049), (706,0x3901980c8062821009a049), (707,0x35419a0a904a022010a004), (708,0x3a41980c8062821009a049), (709,0xb003800fa071030817809a020), (710,0xb0038010006102f015409a049), (711,0x8003f41ee0f305c02d40f8034), (712,0xbc03e010007903a0124052019), (722,0x7c83a40e0069), (724,0x7482a40f2069), (727,0xb803c00f20710360140092041), (728,0xb0038010006102d816009e04d), (729,0x8802400d20500148094040011), (730,0xb803c00fa0790388140092041), (731,0x3c41de06f), (732,0x7403081700a9051027411a028), (734,0x87033c15e06f027007801e006), (738,0x9702b80dc04101780a803e011), (743,0xf805f02e0132078030010006802e), (744,0xf007001f40e206102a8124052020), (745,0x5a02100e805e02200e004401e004), (746,0xec075037019a0c4061027409804a), (747,0xc004c02000aa04902080d4032011), (748,0xf006402000d806802c0140086030), (749,0xdc06803341400950488214098010), (752,0x3308320184048), (753,0x1e009004001c40d8049014808002200c), (757,0x1b00d605c02d816a0a004e8264030016), (758,0x1e00e003f81c40d806102e013c060020), (762,0x2000ff078836c19e0cd05f02300fc04c), (763,0x1fe0fd07c838419a0b504f027012408a), (775,0x2e20ae04801b80a002f013008002200e), (777,0xef05b02b81500a7), (784,0x1e209103881700b004d0248110052011), (785,0x1a00cf06102c01440a00490244110010), (789,0x1d00c205c02dc1600a90490228110028), (798,0x1840af05482941400990490244114010), (799,0x7f83e41e20e806c03081700b505802880f0070), (800,0x3601ae0c205c02d41440a004c8228110018), (802,0x3601ae0c205c02d41440a004c8244114018), (803,0x3b819e0c205f02d41600af052824811402e), (805,0x3b81bc0d0067832815c09e048013805e011), (806,0x3c01c007d03881b80c205e02c01540a0030), (808,0x3c01c008003f81c40d806102c013c060020), (811,0x3e41780ba05c02d816a0a404a0248068032), (813,0x3801a20c004001840b805802080f0070011), (814,0x5002000c105e02e01600a004000d4032011), (817,0x7802b812008003881b00a004f0178098040011), (821,0x78038010007103601840b805802b813c06002f), (824,0x7802a012008003881b00a00490148098040011), (827,0x78038010007f03881b00c205c02c015c0a002f), (832,0x7802a0120071034013c07002f0148080022008), (833,0x7802a00e206c034014009e03801b80bc052008), (834,0x7802a010007f03881b00d003801b80bc052024), (835,0x74037019e0cd064831012208c0440130090010), (836,0x6e036019e0cd064831012208c0440130090010), (838,0xf606f03601ae0cf06102d41440a104c8254114056), (839,0xf005702a0120071034013c05e0290130080022008), (842,0xe0066030010007103081700b004d0220104070020), (846,0x1dc0d806102f81700b50578288140099045022005c018), (848,0xb5054826406a019), (855,0x1b00cf064831c1700b605a828813c0990490228030016), (858,0x3f01d40e407083441920bc05802a814809c04502100d800c), (869,0x52019008e03401600a004e026812408402e011007801e008), (875,0x3d01aa0c205f02f01700b505802bc12e094049022806802e), (876,0x4d41e00a804802000e206c02800e005e0290120080022008), (877,0x16007002000fe07d030814009e04201d008804001e00e004401e004), (878,0x7f03f41e80f0070033417809e04e024811407f03e01d80e2068030816009e030), (894,0x22c00c004), (895,0x2d3830013a040), (897,0x2c01554120010), (898,0x5f82ec08203f), (899,0x7782fc15608a), (900,0x5c82a00f2039), (901,0x610218108043), (902,0x2aa002800c004), (904,0x7883a40d2028), (905,0x2bf83c0184070), (906,0x2bf82d8138036), (910,0x2bf83f018407c), (915,0x2bf83e0184078), (923,0x7502fc1560a7), (924,0x7f02180fc006), (927,0x458124022009), (943,0x450218108023), (944,0xcc04e024011a084), (947,0x1f80d8068032418808804381f00ac048)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90d0807848341052046b06538514401ca0ee100538038c00730049098b400c6000a002f022680f2c000e034d02ac84204144a15d70092800c4212a09fd020080274103600390072803bc10620d1f0725837a407b608ad02858133c112e00bb80a2812aa013b000701a680014005e044d0512827f4080203cb02ac842042bae0a3f01bb8389c1ade06a1058f80186085a069f05438466a00731095002083bcc111201ad0474828941e7a08bf011481dec0efa103503938403c194e09fd0200825fc1aae081b04a980adc121a00cd0aa38061c0cb20c47019182b7c1c560a410460829dc257500318002800bc089a03cb000380d340ab2108105128575c1e7a012505ff8193c1432092f05098285c147e0a3b05208183417820e2b0200810d4150a0a75004980f7408d604030202811a4080e108302bc851440bde0f79001c830f41a02139d0072800c200730005000380d34024a002f0226828942bae03cb05ff8284c08020a7505428193c1c560435004980f7408d2145107bc82864080a0579050b8100c21060a41051d828fc125e093d02ac842041e7a0039005d826341de600a70815854e40d7a06b700308164c12fe06b3083880bec013a030f0183809f42a66026d0a9a402ee127a1203082e8416c2126109d048684a5c12fe026d0033c068c1e39003980028001c069a0125001781134144a15d701e582ffc14260401053a82a140c9e0e2b021a8024c07ba04690a2883de4142e04030841828fc127a0f3d02ac8526c00720ef30a9c8029c0d7a000b00338179400c2009d053680c8c2a6a04cf039c820d4113606a9000d8012419a100a781d9837a41a490067800380d340ab200050092800bc07960a250226800e41de615390aeb82ffc142604010049828fc127a06bd0005801840646081f005f820d200c3000b000380d340ab20005009283bcc005e15d701e582ffc147e0a07050c81134144a0f3d0445820cc2212081d044c823a400360276801cc4c5421250031849e81e9c24220d0109ce81ea40f36032304bf80ae42056090d06d8839440071000580178113407960a250aeb83cf4000e034d02ac8526c07e605a702d58029c0b4200050450822e4117602a5002f800c424260325040c4017e01d600f7068d820ba0063000702d58169c000a08b9001782894089a03cb02cd8575c2936034d00548029c0eee055908408266c0e26100f04ca800c41bf2098b06548239c00be11bb04cc8049400c206410ab6822aa00c30031000381564014e002f01e580d342bae149b0512811340b4e05ab0054800140eee108104cd81c4c201e099506fc8262c195208e7002f826641e7a08bb0487822e40b3611bb00308221c2aca0e47045e824ec114202a500928082c059e02db01758557c2ad60ee90354812a4112a08ab011f83b340586005d802e807aa00c30777084081c4c201e0ca90450822e4054a022900968330422c20d8b0105819041155005f83bb82654131603cb02ac84204133607130807832a4121e0e5f046483cf4117608b90450820642b0a12db04a98523c090212dd00968286414760a4109a9838140a2215d28018c0014014e000702d3800ec0f450005800381684014e05ab01f9800bc089a03cb05128575c1e7a034d02ac8526c006208a504518019c000a005f051f80df407620c3703508070200bf002f0a4d8001c0ab2034d01e58029c006205ab04518019c000a0061051281134256615d7079e822941316099900548169c2792081300c184eac293e000b09658017c14820be5081e8220200cf00eb007b8346c105100058053800c400c2002f05128526c089a000702d58228c079612b3049e8266c1316099504cc802a40b4e03f301f78575c1e7a034d02ac8049400ce0a3f07238229c025e00bb0440843440a221511047380014121e010901d9819041356089d05c884b441b1501098452816840b5605a701a681a84021201c182168365417c100bb80978526c0062002f05128575c0796000702ac811341e7a05a702d5802a4014e08a309598018400ce0e4704538229412fe093d04c580d34035a00bb05bb85444058a037307c4820a2025f149b0018800bc144a15d701e58001c0ab2044d079e8169c0b5600a900538228c2566006100338391c114e0e27051f82294127a098b04ca80fcc07de034d084080494054e0c37015480dcc08561511051880014121e00bb044081444021203b30893826ac13c20b9102b181224250e114905fa8165403460ec504474042612fe08a301d6804bc09a201090254804c603fa089c8097c25fc13160489025f84a1c16f20bf507b48068c0ff6035504474042611460ee902688223c095201a3044e803a605860e52805dc243c014e003100308001411ce149b0017828942bae03cb000381564089a0f3d02d3816ac015208a309598019c1c8e08a70713824f41336098b04ca82664069a012507b180c7c197a012f005d80ecc0c820d1b04d58227410520b9100848142c111e026d006ac08fc26ad00bb80038169c014e00310030802a4005e0a250a4d811340b5608a301e584acc127a0f630142806b4000a08e70aeb83cf4114a097f01f78199c1f1a003307298197c0586009581a38227200cf08a504bf8228c2792081309b080c5c12a613d506d880acc048e088102b68572a00c3149b03ce800ee01aa00668018c001c0b4205ab01f9800bc089a03cb05128575c1e7a034d02ac8526c0062003b051f8018406fa10c1019240186005e03cb001882894089a003b051f8463c000e00e90288843442bae0e4700308029c1336098b04ca82664015205ab01a68156421020f3d009280254013e00eb007b80ecc0c820d1b04d5820ac10661197041a82e44058601f501528239c2abe02d6804ac00bc0796003105128113400760a3f08c7803a421a215d707238389c014e099b04c5826541332000702d580d340ab21081005d80a940262092104888243c012a14e300e080ecc0c820d1b089380e5428b211970985807d4236101c180538262c005e0a250aeb80f2c0381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1095004e8206a025b044d01e5828941e7a034d02ac82ffc0c9e0a17051f818341782081d090180ae4150a037b0084c34640bc90031800380d34005e0a250226800141aae03cb02ac842042bae0f3d0a4d80494006208a503b68228c20aa076f05ff8193c13fa009d0497828ec1482060d05e0838ac0802081309cd80ae4150a0a75021a8024c241e) (ReplayFast.packedGroup 1 0x18c575c1e7a000701a6815642936003100968484c114a08a3082a82ffc0c9e009d01bd8285c0c1a0bc1068c804be057212728096c0014293615d700178001c025a))))
def a12 : List (Nat × Nat) := [(2,0xe907082a4132029), (24,0x7403841820b805802a414009904301e00e2029), (28,0x9b03f81f20f707302d807c03801b8098032007), (29,0x384152099048821c052010), (46,0x2ac0d604c81d80bc05802b8118042019), (47,0x3c01b00c1050026411008703c81c0072029), (48,0x1ea0bf05e02e016a0a9053829013209404900d0052019), (51,0x13507802000e206e036013c060011), (74,0x6a032414c099047021c0ac054), (78,0x1c20b5054826410a029), (83,0x7b83a01b00d706482e01400990440214090018), (93,0x3981ac0ce06382180ae04f), (106,0x5f81fc0d605b02000fe079037015c09e03e), (116,0xf807802000fe07903881b00d005802b8140070030), (132,0x1f80f50790350168094046022010a074), (151,0x7e03e41ee0f5072035016807d), (152,0x1ac0d403c81640a8019), (224,0x7e03e01c80d405e02e016a0a905202500e8034)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x145054181c6c20ce018306808061e001e0185803d8098203070a8304dd82af425e2099c80a2c4164067a01ff0971841ec130213d7008e8086c052a017b04768038a009300a9090182434000e1059019e824f401da03ff01fc84b8c129e14d5082e807fc07fa108100248273c028a03b104f18038c04360cff093082a0c157a137d04ce40516000e1059019e80ffc015203f90a0d801e41a02125d08b980f0406ca109c8090c480c121a1059019e824f401da12e304a78535420ba01ff0840818ec02420079003d80ecc07620d0100a2801241d4a05dd07de814e40bce0e29002a8416a028b0d01090184b8c29aa105d04e7830e413ca12e5055e82a0c133a0d17092880af417d613d68090c4164067a120304a78535420ba0f4b07da8046c227a0117815e80332012700a9090182434000e1059019e824f401da03ff01fc84b8c129e14d5082e807fc07fa1081050c8281c142e0a49051e801240d6203b301d8814e40a760093031d8424c01c601d509be84dfc043600cd04da833fc051a099d0592839740fa900938348841740bba0007082c80cf407fe03fd005480fe4127a0ea5039582e6c0e5e0a8900498424c01c6137f052d803f614fa06168071c4164067a114505c68427400f60d01097384b9201270fbd03148189c0bce105b002a8477c00fa006788ad8019601fa0d288024c03b4275a128101d88016c0022007900328045c1ce10007800380494005e15d702ac80d3407960a25022684204000a103506ab800041e7e077900238027400c2099c8023c00bc089a03cb000380d340ab21081000080494000a10350aeb828941e7e0713080783cf41176149b045081ddc103202b709098011c11a20ed5001881c34112a048107d182ffc0cb208bd045c8017c27da02e106b6822ac09520393075a83b8c23a211a5028f8090c110d0047800380d340002149b00178575c07960a250226800141e7e08a102ac8206424260f3d045d8254c056e077906ab84204024a103104fe83bcc08020887060e808a4008e13ed00df80c1c0cb20f59096480bf41c560a3b0520822f41afe12c705dc818541d1d0047800380d340002149b00178575c07960a250226800141e7e08a102ac82064242608b900008001c069a002f051281134000a0d5702ac80494206a03cb08408575c1e7a0bff03278284c1482060d05e084f1c1c5604010542829d4086a12c703bb81de411760713040c840c40126145101ee820bc201e090d0053817bc08d600e5094b8329c01c6003b8024803820003000701a6800bc144a044d00028355c079605590a4d804940002098b0030800ec2756004701dd826a413560401026783b8c13fe06a7024c400ee005e03cb05128575c089a149b000381564069a000500008018400620481032a8196417fe0fa3079e800ec114a081304538228c054e00f1012e80aca00c3098b04ca80014005e044d051280f2c000e034d02ac8526c2bae012504fd828fc1d1609ad0a0b84dbc099e04cd077181a9c0a3a049903b08297414d61276801dc001c069a055900928001400020ed504c582654127a002f0512811341aae103501e58575c1e7a149b09e4800c409020fa305ff819640caa0061012e8564c04b200670090820441c3e081f01a48068c007600588090c25fc2b26025d049e8420412a60d93015985354039a13e68033c0004000e0559001780f2c069a0a2502268575c1e7a0125000283b542936003107d182ffc09020659032a8018404b2025d049e822641186030b00d1800ec0f4d006189e482304112e081b01368018401ca00ef068d820c200c3081b045f8254c12fe093d0aa3836d400ce125e8018c1134144a0a13052084a0c080100018002800bc089a03cb05128575c1e7a000701a681564293601250018809740002006109098229420aa12b3006883bcc013a037b00c182204024201d68030c0004000a002f022680f2c000e034d02ac84204144a15d700a2827ec147e0e8b071380df40852006101d84051600020031012e80014005e044d01e58001c069a05590840828942bae0f3d009281d4c103a0751070f8480c0656100f077980dec2b4a01830186837e4101e150f081e400060062000500178113407960a250aeb83cf4000e034d02ac8526c024a0001045284154256600d1077980274030608810096c4f5410250001801880974127a000701a6800bc144a044d00028355c0ab20125081a80f2c210215d7079e804b4000209fb051f83a2c1c4e0e4705b98027401261093032a8267420ba1067099f8051401d600f7097681d5a028b03cb0908828fc231e055900ec806b40346051f03b481dac099a0a7f06868128c218611c507c08117c05c6105b08da83adc1e1100018096800c404ba093d000380d34005e0a250226800141aae05590092840d4079610810aeb83cf4028a098d04fe83bcc080201830000803c401d600f709f182074101e0805072580994065601ad07b180f540a1602850a9b4060e000a002f022680f2c000e034d02ac804940a3606bb0725400060062012500178001c0ab2034d051281134079615d7079e804b4028a00010195800141de6098d0ac980974127a108101908099403060751070f8203c27e6100f00218329c124215c280c1c0cac04ba093d02ac824341e1609530a6a8082c0a3e0e4a8000c001c069a0005001781134144a09fd02008024c0ab201250779800c404ba093d01e5842042bae0f3d044584424103a01df04c0823a4035a000104868099403ca00a30ae1806140a3606550a2385644160901458ac98097407961203082e84b04121a00f10785825fc12a601c30100819542a49012d801880974127a000701a6800bc144a044d00028355c0ab20125081a80f2c210215d7079e8526c0e760bff00908193c0d82074304978284c147e0a4109d6838ac07660e4b06f4810042b26098d077981b940d2e043304f48147c099e009301ce829dc0a8a0f3b095e8164c08d2143f039980a3c20e208c304198207401ca0aa08018c0014005e044d01e5828940061) (ReplayFast.packedGroup 2 0x11b00d1c045c17350093831d8253c01da090d04c681dcc1e2a009280a2c253c01da090d04c6824f4067a0331086e80d040ee60f15045a8024e201e0e17065385374019a05df03088179c0bd208a904168050429ce150c8024c001c07fe03f909718167c07fa1081005480fcc127a1059090180cf4121a00ed04a78535420ba009300908424c0092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x98d00e180af4019a028d079284e14039b00030a6e4070e0c76061105cd8179c0bd2022102bb82e3413ae007b0970834aa037f094f007682434000e007905c6839c40d66) (ReplayFast.packedGroup 0 0x38700ed00a285354119e))))
def a13 : List (Nat × Nat) := [(0,0xe105482640e2029), (3,0x7082a4132029), (24,0x3a01b00d406082f41680a90500264110087), (29,0x13605b01d807c03801b8098032007), (35,0xe105a02a4132029), (36,0x3e41e00e906c03201800b4054828013208604201e00e20550248104052014), (48,0x1c20b5054826410e029), (50,0x14105b01d808203801b80bc04c016), (51,0x30016c08003b010407803801b80bc04c016), (73,0x1fe0fd07c83801b00c805c02d012408604281e00d006002a814009204101a80c0052014), (113,0x7803801900c0058028011808804302100fe07103401700b005002080f0070030), (126,0x3f81f60f206d032c17407a), (139,0x13407a82d00aa03c01c00d4048014), (144,0x7f83e41e00e006c03201800bc05c02d01600a004c822010c08403c01c40d00550248104052014), (150,0x78035016808003e81e40e205402680a4028011), (162,0xf907803801b00c805c02d012408604282040f007103401540a004902080d4052014), (193,0x3f41aa0cd05e02c0124091045021810804c), (194,0x780300120080038818409204101c00a4022008), (195,0x3c018009004001c40c204902080e0052011), (209,0x13408003f41f40dc05a01f00aa03c01c00d4048014), (223,0x4001fa0fa06002d015209904001f00c205802a814008203501800a4032014), (225,0x7f83f41f40f907803801b00d406603201800b805a02c014009c04b824811008604281e00e206803081600aa050024810407803501800a4048014), (230,0x4d419006802a814009203801800a4048007)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d000384b8c0092098d007d8205c0ea20e1f019e8403c1c2e025d0407803cc103a05d106f5801ec0526078d09738568a01e7093d00548001c102e033d04c681d4407fa03ff08408387c201e0e17012e8203c137e0ca700ff80fe425c60a8300798207c03b208110132801ec219214f3028481fc41be610888132c4b9c1ad100f3849e802a4000e0817019e826340ea203fd01ff842041c3e100f070b80974101e0a8304df8264c1322059f02cc80fcc07f2063b007980ecc07620de901b88070c147a0a1d0502834bc04870b0103084070e0b32059f04c9826441a72063b049e802a4000e0817019e826340ea20e1f08078385c04ba080f0541826fc194e01ff01ff80fe425c601c3003d843240cca010f004b84fd42202038b082582042021f080f0541826fc102e033d00ff81d44127a0fb5012480884164a010e80e1c18ec101e0a8304df8387c201e075104c98263413220d6901b684b9c13ce081104f08390c22ea01d9027880d6c14aa04d70697834d201e7059902cf8264c13220d39031d82a0c000e0817019e807fc0ea203ff01fc84b8c0152093d0a0d803cc00f20d6907da8092425ce06b30087c568c1d120bf8807dc01241326098d000380ffc07f212e301fe84204015203ef049e8243401da094f00a28535401f6071d045a81dfc2212100f01238000c29ba03b301d880974019a00d304cf80dc4111602bb0151807ac0f4e010f01b684b9c13be09d5044c845d403b2035b0461811d4038501eb80ff8253c01da02428087c264c0e3a100f03f381dfc10ce094f007682634127a07a701b684b9c13ce089904f08568411fa029300b783794021e01df87878075604d602670039801b4038b094308054070e1326071d080781dfc131a07a701b684b9c113211750ad080d6c05260de502e1809cc152500fb805482434129e093d00768001c07fe03f9097180ff42102004900a2853541326099102cf8166407e601c500e18075403fe01eb012382a0c137e0e3d01d9837a4143a122700ef803ec04ca0a390502828041602061f011084514171a007b015384b9c0f16010381378040a054f07f909ac8040e0206027d86f2809de05220f0e8132c26fc1506094f007682634127a01e501c68279c04ca007b05c683ed4049611730110808e4164a08908132c2a0c06da027680f2c2a0c1326098d04c88343c1c860e7503008187a03bf09bf0541807fc121a094f049e803b425c614d504c982644202a073901328000c14720a0505008097416020803030f801fc044200a305c680a2400f60de509868016203ab094f00768001c07fe03f9097180ff4210200a901f9824f40ee60f15045b8403c03b2089300ed8077c150609bf050e80794140207fd01378040c285901c380e2802a4121a094f049e803b4000e03ff01fc84b8c07fa108100248051429aa099304c6826440b3e059901f9818ec1a72009307518091c076603b10a138267c06e201c3054181894143a05f90580829ec140a0e4304f5827a40c7101c58003802a407fa03ff084080fe425c6004900a28253c01da059f02cc80fcc07de093d050c8281c142e0a49051e8075403ca01ff00f5838f4048e03b306f48099401f601c50007801ec171a0e710708808841af20291059280da4287901c58003802a407fe03f9097180fcc142e0e3d007d80ff4127a024706f480ecc03fe0a3d05248281c1432094f00768264c131a099102cc8420404ee036d00e28279c0c360b01013cc3b6c13c10277876b808841c86038b01c681e3c0f3e00ff011c834541e1d01c5805482434127a14d504c9826341322059f02cc80ffc07fa03ef01fc80db425ce09e704f08343c1c8614e90278817ec09ae0a570532845b4038a04250069810c4051a0de5055684d12038b041b006481c540eaa082708078076201f701ff04a7803b4121a093d09eb804740436028d014880a4c0532029d00ee8058c049a00cd006983c3c0e32095d04c2807a40da200ff007d8118c038a045a8132c07fc121a094f049e803b425c614d5039c8000c29ba00cd00698177c04ba0243000184054201e078304c982634132207a901b684b9c13ce089b04f08343c1c8615a105cd813c402d605fb026b8295c2a1a0a65041a8106c22d9025d89eb80a4c1e65024780ff8253c01da090d0008801e4171a0e71008d805bc228200cc80f5c07fc129e00ed04868264c119e098d04c88001c07fe03f9097180ff4210200a9049e807ac284e01fd011484e14000614dd0066808fc0487007b05c6839c403a2016f07a8408fe25c207988114c07fc129e00ed046784b8c127a09810a6184f5c023a15af010d8176425c20291014980a540532029d00ee83f0c1f8a006d03c383c3c1d76058d04ae8082e01f6100880fec4b8c0e72088d00018415c25c207a880f5c07fc000e03ff01fc84b8c0152093d0a0d801e425c20f4d03cc40796129e00ed046782634000e03ff01fc84b8c07fa10810054824f40ee60f15045b8403c194e01d904498076c283603b306f48077c29ae0b25072180e2c071a038f0416822a403c300830a294077e2986088480edc1e8425ce12e080ecc09b421ae15a080eac29240152090d04a7824f401da000701ff80fe425c603fd084080124028a14d504c9826341322059f02cc818ec1a72009300ff806fc07660de900ea8509c038501d580ff828f414920a17050c802a4121a094f049e803b407fe03f90971853540b3e059901fe807540e4a01d9030d82c0409e20ed7026b819fc13c209e708d1407660d36059902cf834e40c760a07050c80ff4015203ef01fc824f40c220b9b03178179c0bd20d2f03168156c0e6a10a504f384514082608270448852040ff101d5869c818ec147a0a49050b82864129e12e30a6a807540c3605f9015e82c04019a028d07928379409e205bb026b8075e228e09e080eac07fc0c760a3d050b8281c1432061105cd8179c1a5e0221072184294171a09eb04f48279c00f6063101b681e7c14f2052903cd8475409e901c3849e84b8c012601ff04868253c0385) (ReplayFast.packedGroup 3 0x1a384f480aca020b10cd000380fe4015203ff040680aa4137e0875019e80ff407de079701b684b9c10de01a3043e8438c1cba0079003980a44053a03b301d883c3c13ce0371007f8041426360dad0693821cc042a0b2c80d1c0fe407fe0007005482034219a02a903cb84b9c137e036d071982a0c121a0875019e824f401da094f0a6a81d9410a207d102cf8166407fa108101f9818ec1a7201a300df80ecc07620de904f380dc41a8202b3016ac28f4207102b38541827841c8604f105cd8080e09ae0b0080dfc080c037d01a38792813ac051a01a28154c21d4067a093d043683c9405220e71007dc01ec01e712e103cb4012607fa03ff0840802a407f2))
def a14 : List (Nat × Nat) := [(36,0x1f20f007483601900c005a02a414009904301e00e20550248104052014), (121,0x3c01c00cc06402c01400880428140090010), (125,0xf007003301900b0050022010a0610280120082021), (129,0x78030010007f03881a00c205002080d405e029), (130,0x7e83e41e00e906c03201800b4054828013208603881540a004802080a4028010), (135,0x10007e83e81e00e006403101800b404281c40d0055028013009204101c00d0052020), (209,0x2000fd07d03e41cc0cd062030817e0ba051027012e09204602280f804c), (223,0x2000fd07d03001680a904c82000f806102a814008203501800a4032014), (225,0x7f83f41f20f007483201880c005d02d01520a004e026412e09204302140e20550248104068029), (226,0x3901a80cc06402d010807e033011007803800a), (234,0xe407103781900c205a027810808203f019808804200a), (235,0x4001fe0fa07b03b81b40ba04e024811407e), (236,0xaa80f0064021410007f03881a00aa050027812405200a), (237,0x3c01c00cf06402c014008804281800a0010), (239,0x14006001c80e206f03201840b404f021010406a033014808804200a), (240,0xc005b02000fe05702080f007003701800a402c007), (242,0xfd07c83a41cc0e406682f017409e04e024810a07c), (245,0x3801900c004001d40d006102a814009204101a80c0052011), (254,0x1fc0f007003301900b0050022010c08504001f80e206802c0154092029), (257,0xfd07c83d41cc0db066832c1840a2), (261,0x1fc0b404202080fc04401e00e002800c004), (276,0x1e00e006a03301900c0058028011008504001fc0e2068030815409a04902080d4052014), (287,0x3c01c00cc06402c01400880428140098010), (289,0x4001fa0f907b03a81cc0d806102e0144078), (291,0x7003201800b404001a00c2055028012408203501800a4032014), (302,0x3c019008003881a00c20550268124060008), (306,0x3f41f20cf06682c01400990440214068010), (315,0x5c418006102080f806a029), (316,0x7603ac1b80cd06202e813c09c049023011404c), (318,0x78030010007103701a00c205002080f806a029), (339,0x1e00ce06002b810007f03881a00c2050027010406a029), (340,0x7803801980c806002c014008804281c40d0050024010406a029), (345,0x10007e83e81f20e606683101840ba051027813809204602280f804c), (362,0x3f41d80bb05802bc14808c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x113b049e8494c1f0e080d090181d441c3e0753040e8403c1c2e025d0407826fc150602d9040f807641022030b003d8506c21920fb50124837a40a120d78816cc02a405b205ad0537829c40402093d0003844ec01ea0f87040e820340ea6075101fe80ffc21020e1f08078385c04ba080f05418480c05c2007b086483ed4049210610557819fc03a2106b07a8837c40cda11388170c24f40152080d0003844ec0ea6075101fe80ffc21020e1f08078385c04ba080f0100803d41f0e081d090180fbc07f2030b0ad180b9c059e0f57017080ecc07620371018340b6601520201049e8001c227600f507c382074101a075303a880ff407fe1081070f8403c1c2e025d040782a0c240609bf01fc829a405b2081f00ec82044164a02210185801ec1f6a02488185c4b9c0f1902d981ff80fcc24060a6909568299c01520201049e8001c227600f507c382074101a075303a880ff421020e1f08078385c04ba080f054180fbc07f202e101d980c1c00f60fb501248418403a2107d016c83d42060f081d05418480c137e0e1f080781d4c0ea2080d007a824f40f1a036d09738279c2b4608110149844e422ea0de501ad809d404e6047d05498103c0ace02e385038345a05c30a8303a88203407fe00a901fc824f4000e141b003c81e341f6a02490973841f42b4602d9849782fe2020b001f01fe80ffc210200a901fc824f4000e059902cf818140c1206c101d980ec4020a084503e6820e4100e0759041d8417c2912075b048680ab401e212e301b88403c1c2e0ca700d185774039a02fd0425803341a1e0a8306aa40416003e03fd01ff84204015203f9000380b5c020a01c380d880682020b000701fc802a407fe03fd08408007c05ae093d00e182034020a02658936821ea0387000701fc802a407fe03fd08408007c05ae0337036080ec40766060902ff818140b3e0599049e80b6424060de901b88070c103a159304a8841ca0387093d005480cdc0ea60751070f8403c1c2e025d04078480c04020609030280ffc07f2000703a282a0c0386081f00ec8204404ca067d08644070e240607c704058167c0b320d3906b08070a05b30201007a80cdc0e5a093d048680ab4129e154b0a6a80a3405c2011b07a38379405b20f0f049881cf40dca031b00e6844240e72149d031a8264413260d38816bc03d4127a07df03b981f7410b60775042e8205c191e126b043a824342a960e9d08078385c29ba0ca6800fc0ff407fe1081005480fe4127a0007000f8168c0d7605cd043c81df4103608b3042481f9410ca01cb09718243401da094f019e8075600f601eb06fa839c2003f03fd01ff84204015203f9049e8001c003e087903be842540ef607e304318206c11660849097183c64121a00ed04a7807fc067a004988078385c194e14dd012e8033401a60889015d80a8c03d607a509738225c2b4202930128805bc1bca116f0787807541ce1001f8054824f4000e004904228201c107601b1000f802ae24da084a800fc417c000e03f9005480ffc0eb6083b03ac80ff42102148908078385c034609bf065382434108a01b102cf8166407e6093d054180b8c04ba02d700558213403b2083f000f80c1c076603b106f480dc41dae0567018e80c2c13c1031d849e828f4143a0917050081fcc04de0019003f80c461bca00bd8145802f2060f093d041d8001c108a025d00ff806c400ee10cb08c581acc2bc1001f8541826fc0eb603fd01ff84204015203f301fc824f40cce14f30284837a40fe6036f0277809bc003e007f01a9837941c86028b051e80b6e2a9e00bc8055c0fe4015203fd01ff816640b3e083b0003821140362105f03ad81d642102148908078385c034602e3016b824f404ba0ca70486820e40f9a03f3069c80b6c015606c703a380ecc07620de901b880c1c0617038b0aec80bf2060f063b05418417c137e075b041c81f34286202b30308828f41f3e0b00817ec20ec0716038d04108210c05df00830a5c8388a0157063b05418417c137e075903ad842042912100f0653820ec1c2e090d0422806c4127a01bf00558028c01ca00ef041080ecc1bd2039902f480e2c1dae110101778390a05b7059902cf820e40f9a0d39031d82a0c0eb2075b01fe80ffc2102148908078329c0cfe01bf016d40b5e0eb2075b084085224201e0ca7082f820ec107207cd049e81e4405ae12e7041f80764109a063b069c806fa05c7000701fc802a407fe105f03ad820ec0eb203fd084085224201e0e1700d182a0c137e0ca704868211403fe01b1041c81f340b3e059901f7824f4065e0327019f821341a7201bf016b80b6c05c600ab00518039401de082101d980ec41bd2039902f480e2c06e21101015980bbe107e02eb823982bea0157084d03ad820ec0eb20e1700d8824f4051200ab00b5856841d2a0e23041f823641086003302f3824ac05d31219013f40b8e121a083b0af1823a41f3600e50a55800641042083f073f81fca05b7084d082f826fc0eb2075b01fe80ffc2102148908078329c10760e17005480fe40cea066701d9837a40cca1101041f8142406de04f501a9813ec09fa1431031b40b5e20be09bf03ac81d6c2102148908078329c10760e17048681e4406da12e7041f8568422ea013d00b58028c19a600e5007782084073203b280dfc2134107207cd0041801fc104207f302f4811e40c220d3d031a4068e1076084500d8820f404360f3300c48435425c207908024c0ff407fe1081005480fe4127a000700248203410ea090d00768253c067a01a10a6a8041410f501a1842881f44037601a100de81e5c0c46086e8082c4334119e0007043a80cf4101a094f007682434109e07cf03b180ffc015203f9049e8535405520105086d839c41f6a0291008a8046c155e0f2506f2809ec019a092b04bc825f40bbe02a300d1821f421c610170134821bc0fea10050a79841fa03470a8304df8001c10ea033d03b282144101a07d102cf8166407fa03ff0840824f40c760d39083580c74186a062500df818c414920a3d01d9837a40345) (ReplayFast.packedGroup 2 0xe1f03a9837a4133e100f070b8329c05b2067b003d841a4101e04ef039884b8c219502d983a981f1c10160da503c64070e121a12d48082c007c07fe00a901fc824f4000e010500e182114100e083b010080cd4055a00f10971848d20387001f01fe80ffc210200a901fc8001c05ae01c3000f8001c07f200a901ff80ff4210202d70100803d4020a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x335048680ab401e212e308078003c0cf60d13065380c1e124e11f48170c0ffc07fa06bb01d8817340b9207430840802a407f20007089d80b5c040201c304068480c0ea2) (ReplayFast.packedGroup 0 0xa6e0f9a0839040381d641076148903ad80a6c0402))))
def a15 : List (Nat × Nat) := [(15,0x1d20d806403001680a9050026410c0780388154052014), (36,0xafc0f807803801900c005a02c0140092045022010c08504001e00e206803081600aa050024810808203c01c00d4060029012008802800a), (85,0x3f01e00c003881a00c2055028010006a030), (94,0xb882b80dc03001780a804c00e), (130,0x1e00e906c03201800b405482801320860388154052014), (208,0xc8058028012408803881840a2048), (209,0x1e00e006603201800b0050022010a0710340154080008), (223,0x2000fd07d03e41cc0d806002e00fc07802000a404e007), (225,0x3e01b00b805a028013208804001e40d005802a810406a029), (234,0x3801900c005a02000d006102a814009204101e00e006a0300148090028011), (306,0x3f01e00c803881a00c2055028012006a030), (333,0x1f00f107003601a00c806002e01680b0054828013209204402180f207103401840aa04001800a4030014), (363,0x7003201680b0050024811008603c81c40d006002a8104052014), (364,0x3601a00b805a02c014009904900d0030010), (365,0x9703b01780b0057029011806e01800bc04c00e), (368,0x3c41d20d806402d01520a004c82180f207102a8104052014), (369,0x3fc1fa0f4076037015607c), (372,0x2e010007f83e81ec0f006b833c0fc07103601a00a0030), (373,0x8003fc1f40f606782ec16e07e), (375,0xc803401840ae05002480e006e0300148090010007), (382,0x32018009f04c825c0d006102801000700300148090010007), (387,0x7c032012008003c81d00d0058028012407a0380180044010007), (389,0x6783341680b00500220068010), (392,0x7802b810007103701a00a003001780a804c00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94f0379803b429aa09930345816640dee03ff01fe80fcc07f2036d09738279c245e071d03bf844241132100f00e680764019a08c3037a8190c0ab6061081a9c253c01da090d00ff80cf40de6093d0007819bc00f60fb108328092423160fa1006640d3603fe03b101b88264c131a099100b183724127a01dd0970808fc178615f9012e40d2607f203ff00b180cf40dda06f30054824f4219a120309d68243401da094f04e78290413c609e50a6a84174066e06eb05418498424a20abd04ce40cde219a01ff00b1824f403b6107b00078415a04e303fd01ff8006c0d4a0dc90376802a407e603f9049e8001c0fbe077303ee8216c0eea085d040b8323c20b2126b043a80b5c121a00ed04a783a741166100f02cf8385c194e15dd00e6822d4019a0a43075f81bd4244e001f02a8822a402820e9500b585434014602058416801fc0093045f03fe4007e07f203fd075f819241486059901ff81a941b9203b30308827a40d16043707d983c7c0739001b81ff802a407f2093d00038007c00920845040381d64107607af082f852240eb6020500b182434201e0e1706538006c0b460849019a80ab401e202cf016e80b9c29b5001b83ad820ec0eb207af0a448403c1c2e000701fc80ffc108a016301028201c0152093d00d1826fc00360849019a80886055a01958078848d20037075b041d81d640f5e148908078385c000e03f901ff8211402c60205041c81f34015203ef049e817f40c0e05510301816640b3e0843071180a4c04a2016900ca837ac1096032905418006c064e0239072e83794049a083f0137809c4044207f3030e80d5c04ff0a0702064006e127a00a906f58212c0282083903e680ffc07f2084d069c8451c021a02a3019b8006c0b7e05c103f98413c04fd001b841f8006c046e018d813a80632066f03f901ff80a8c06de06790284820fc0657001b059340a8e06da07908086c27b413de06328024c007c07fe03fd00548001c021a0205019e801240b4606bb0394837241bba02a30192c203410f202bb848684b4a054705cd02e48168c07f203ff00b180cf40152093d01518480c0ea20e1f03a98267c1346100f070b8329c249a067b003d841a426f60249040780a9e0e6204ee8151c243403aa12d3094f842520093000701fc80ffc021a0163019e8007c040a03fd005480fbc127a00490305803d41f0e1253040e820340f5a120303a88387c0ea6100f070b8097428ea080f02b0826fc150603a900d080c2c00f6141b086483ed404920ddd028480884134604ee80d0c1d440ea607ad070f8403c194e080d070b8480c01ea033d049e8568c1022029300b580b9c1cba0f4706f280b44103e09250139817c40146150d03f884ffc08f2043e80b1c06c4237a01a08024c0434067a001f010280ffc015203f9049e8001c009207d1040681ec4219a085103b2821e40552090d00768253c0bfa060702a88180c0b32059f0a6a821cc10f6032900b18436c1f6a0b8d01258088404720b9b069c821f202c7085103e881e5c2346035104f6827bc0fea010306cd821f20093010d019e8007c040a03ff005480fe4127a000700b181ef40efa109503bd81f8c10c6081b043281c9c121a00ed04a78012204fb007300f4c01b420150163808680cf4003e020501ff80ff4015203ef01fc824f4000e05fd0303815440aaa060302cc8167c02c6080b03d681f1c0ea20e1f03a982054201e0e170653809741c46080f0149805ac17ea0de5013d82074124a03290a86820140716043f023b811ec03bf07f100e8c09bc103d0163819e824f4121a00ed04a78091c29aa01d501908077402c6086703bf81f9c221208af03d38000c039a12e707118033401a6089901498094402de02bb015184d9c1bca116f00ef4058e132608cf04c8824f4067a01d509088091c1b92094f00768243429aa0329047c807a400b2078703a481e4c0f3e0e9d04648058c0f36027d011c80c940206078b01ab80a9c051a0291014e8033401a60f0f07388093403a209430039808541d7610088153c379404f60ab1013484d3412fa0a0306514040e067a0102813ec0cf4202a0d39057d8451c08fe05c1013e4058e067a093d04a7803b4121a14d500b1840541a720b9b08a38088404ea116280f4c0cf4127a094f00768243429aa024706e4807542422099104c980ca4119e12e708d180d4403d20299814c8058c054d03298541851ac0ae60e43068783582064b094f007682434067a093d01498094402de016d06f2809ec1562024b012683c3c019a00d30134825f400e6006d010a8250c043f02a308054058e129e00ed048680cf4228a0e5d08718087c042a028d014880a4c00da00cd006983c3c03a20943075d8058c027612fa814cc253c01da090d019e824f4202a07390aba81e0c0fd6086b04588226c201e000300e68388c22ea023709b38033401a6025100b780654031a0073003680aec0546116f0787809ac04ce01c480f4c2a0c1b92033d069c82e6c0c4a0221051e8390c1f72035108a280a9a03bb023f097084f5c023a021b03cf80a4c0532029d00ee82b8c03d2058c8190c0c74218501d584a7803b4121a01d4818ec41741b92121106808076c150609bb09738468c293a109d01dc84f4c23aa013b04f380b84244a10928170c26ec20ba02e104ce82af414920a3d055c8390c173502e1882e82a0c24a2125702b980a6e147a0d6280edc340420f612e504c084f5c023a021b047683c82021b001f01ff802a407f2093d000381f7c0ee607dd042d81dd40f72085d040b8323c20b2126b043a80b5c121a00ed04a783a741166100f02fe8181c0aa2060302cc8167c0b460e170653822a42bba01cd00a0822d4019a00d3074a80aec0546029300b5805bc0146150d0043801fc105a07fd0082809ec1ce201110788824ac12f2090104a18536415a2010d00ed807641125010581fe80fbc065210dd069c811e41d0e0b9b021f82bec088609eb052981b4c0afd001f81ff80ff4015203f9049e8001c2102001f008281d0c0d7605cd017080a6c1089) (ReplayFast.packedGroup 3 0x3f0163019e80ff40d4a0dc90379802a407e6093d01d980ec40692099104c68264c06e2035504068243401da094f0a6a821ec1d7e001f04f481bd4245e152f0796821b206ab03ff01fe8006c0d4a03b100038372404e2059f01a480dc4133e098d01d98166407f20163019e81bcc015203f3049e807fc06aa0751070f8403c1c2e025d040780d940cde007b0864846541506081c81b2c1d44127a078d018580db42b4609e70149837ac245e081c81aac0ffc07fa001b035280ec4000e0dc901388167c0692037104cf80ecc0b3203f900b180cf40dda06f3005480fcc127a090d00768253c29aa035301a680d540f4e0ebf01abc27a4245d0355805482434127a))
def a16 : List (Nat × Nat) := [(13,0x7483201800b405482801320860388154052014), (15,0x1f20e907303901c00d806403041680b0054828013208804301e00e206102a8104052014), (36,0x1c00c105f82dc0c002e), (129,0x3c018007f03881a00c205002080d405e029), (130,0x2000fd07b03d01e00e907303901c00d606102dc15e0a905102040f807102080d8066029), (134,0x4001fe0fa07b027c11e07e), (177,0x7003201600a004401c40c2051), (198,0x14e07783380e205e028013c08c00e), (202,0x1f00f005a02000f207403881a00b005001a80c0052014), (208,0x7c03c01ae0ce06402e01680a604b02180f207103401840b00550280104068029), (232,0x1fc0b403881bc06802f), (234,0x7003201800b404001a00c2055028012408203501800a4028011), (237,0x1e00e006603201600a0044021810808003881a00c20550280124060010), (238,0xf007003581a80cc06402c014008804282000e206803081600aa05002480c0028010), (239,0x1fc0b405701c40de034), (244,0x7203501980c806102d010808203a011008403800a), (258,0x70030417e06001b00a404e007), (271,0x7503501980c805a02a8108074035011007803800a), (272,0x1f00f005a02000f207103401600aa05001a80c0052014), (312,0xe906402d01520a004c82180e206002a8104052014), (318,0x3901a80cc064030816808404101d008804200a), (319,0x3b817a0b0057829811c02e), (332,0x7f03c01c00d606703201800b4057024812208f045021810a08003881a00c205802a814009204101a80a4028004), (333,0x3fc1fa0f907a03b017609e04e024811407c), (337,0x6002c014008e0460220080010), (339,0x3c41d80d0066831015208c0388174098029), (349,0x3e016808003c81a00b005502080d4052014), (368,0x2000ff07c83d019a0b004f024812208a04302100f804c), (398,0x8003e41e80f007003501900b805a02c0140099044021810808003e01c40d006102b81540a00490180060028010), (400,0x8003e41e80f007003581a80c805c02d01600a004c822010c08404001f00e206803081540a00490180060028010), (402,0x3e01900b404001a00b00550240104052014), (404,0x8003f41e80e607203341840a204f024811407c), (405,0x29c0ce03701840ae0500278118022007), (411,0x3c01c00cc06402c0140088043021010007103401840aa029), (422,0x3c01c00d806a03301900c105c02c0140099044021410007103401840aa0490148060028010), (425,0x7003201820b405481c40d006102a814009204101a80a4028011), (427,0x7e83e41cc0cd06082fc1600a404e025c10a07c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a900b584362003303ff01fe802a407f20007000d8007c040e0163000c8491401d6080d043c80cd402860317008ec351c10f500eb810380064248a001f000d80ffc07fa00a901fc8001c023a07ad040d8480c0ea20e1f03a98403c1c2e00eb035d817240b9a072906a383774249a081d04cf80dc4134613b5085b808741b9500eb83a881d4c0f5a0e1f08078329c1c2e081b019a8480c000e03f901ff8058c07fa00a901f9824f41886025d0a3a803ac024f11fd040e8564c125e10728075c24f41036033503a981d440f5a0e1f08078385c04ba080f04df81f1c248a0163052182a0c09060fa3050e8207c235a0a0100ec8391408ce0e43040882014164a03230a7980b1401d609a3009380b4420da1394808ec081c00321245000f8006c07fe03fd005480fe4000e01ff035d817340b96072906a38377409020b6b052084eb41346022104bf80874065e02b7018b8561c023a1243044440886121a124b045f80ab401e20d1280ffc081c00321245000380fe407fe0163000f8006c07fa00a901f9824f41886101b080e80884065e126d036284f7c1b92077d084a81dec0e4e100f00ff8329a0443124500b18492c028607bd03be842540ef6072708078329c117e01ff849e81df40ef607bd08078385c04ba088904df838f4121a124500b18290c09060fa3046080764112e0a83019182874235a0a0107228119c29e60e43041882c9401ca09a3083680c920287093d011040066000e03f901ff8081c02c6001f000d80ff40152093d02d182db400320123813282032003303f9005480ff40036001f01038001c07fe0163013882db40b4603f3049e807fc0032080b03d681f1c2406080903a881f141c3e0753040e8403c12fe05d1010e837ac1c2e0ca7014980a74061e025d09908568c1c460e9505a48203c092a0123019182054028609030956801dc00e20551098d82f0c195e0c79064c831fc192a0c8106418231c1192024f0497825341f460d9d08f38207a049f081d017d82d2c054a02b907ae808562442081e800cc0fe4015203fd000d8007c040e000701ff8058c04e20b6d02d1824f4121a126d08848000c0032060702a8822bc1c46029300b583794003a00a30072820cc1c0e0e4100f8c2004012f026f04614007622121437003f8381c1001001981fc80ffc127a05a30103802a4000e016301fe8007c00360b6d0936821a40e3a027108848000c04ba088b082e80af40646147d01f780a2c00ae00970072803bc106603b3091f80074003208010722807be08be0ef8802bc24f424da1109000184174121a01ff0a6e80c9400d60077003880ecc07620371098d80dcc118601ef07dd822bc00ae01410a97824a41ea901ef864383b041192086903f38219c0fd2090d0a1b820cc01461347012783bdc0393021508f24015e03fe08af07118050400ae02390128807c403de01c9012640dce10ce0869064383b04119208c7064183204192a078103f381fa40f7e06430720838ac10660d7f01b4c4d1c1d6103258001824f423160e9508d0823741c1d028b81fc80ffc10d2071d044580c8c137e03fd0054824f4000e06670a798142407620de90400837cc06e2007f09208490c1262048307d1809ec0cda08c30145844b2064712e7002c40af60f7e0869038e8403c0efe08990ad080764052608c306f283ebc2355027185b6824f4066a0653092780cbc064e092f040e821ec221208c304868000c1c82143704198039429ba00a30066805ac057a0e230457808de0aa212208103c007c003603ff01fe802a407f2093d000381f7c0ee607dd042d81dd40f72085d040b8323c24d60875048683a74201e0e170653808dc116602ad00788081c2bba14dd045a803341a8e0a4304948463c18510237800381dd410ea077303dc8216c0fba085d03ef8323c1d3a100f070b80ffc07f2126b040b80ff40152093d02d182db4116a15db00d9820b41f7608a900a083a5405260bf500d0c194c06460e41045b4007e01520271019e8007c248a032501ff8006c0dda001f000381a9407fa02710922837740152033d007d80dc4131a03f900b1837240de603ef049e808dc0ac203ab01b48206c0ea20e1f007a80684201e0f87070b8207404ba080f054180dbc06150369805480cf4248a00fb04c681bcc203a03f901ff8058c07fa093d0486803b4129e12d301a9853540ef6072703d2822fc201e12e109738385c194e0a83044b8537403b200cd046081bd4248d023781ff8006c0dda001f000381a9407fa02710922837740152033d007d8267c131a03f900b1837240de6093d01d9808dc10360751070f803d4201e0f87070b8207404ba080f054180da406df066f086440da60ea206f301ff80ff4015203f903c680c2c06da081103308279c03b2031d895f80d6a046f001b035280ff407fe03b303768007c000e02710922837740152033d007d8267c131a06f3080e8406c07f2016306e4824f4121a00ed04a784b4c06a614d503bd81c9c039607a501a6822fc201e050901b68225c0cc209e700ec80d6c245a08c0807dc480c05761094800fc001c07f203ff01388058c067a03fd000d81a941b9206f3005480fcc127a059902cf8007c0dde060702a88180c063a099104c68264c046e080d0486803b4129e14d5043d803ec137e0354807dc058c067a086d007d83d32046f099304c6826440b3e059901fc80ffc02c6033d037980ff4015203f3049e808dc0ea20e1f040a8403c1c2e0ca7012e8388c101e029304df837ac06aa081c811bc264c131a099102cf8166407f203ff00b180cf40dda06f301fe802a407e6093d0486803b4129e03530a6a80774137e0355088481e9c115e000300e6805041c4612e700668094402d601f1044c8028c165a0237046d80d96039201ee81aac290c1d7e032905418119c06930a1d08f781892063b001f0301815440c0e000701fc80ffc04e20163019e8006c0dda06f3035280ff40152093d08668480c2186090d00768253c06a614d5018e4007e0b3e0599000d81bdc000e03f901ff8007c04e1) (ReplayFast.packedGroup 2 0x3ff01bc8161c110a090d01fc849ac07fa00a9049e8168c0aaa03b100778007c11d2066700758570c0d4a0b6d045a848740ffa007f00ffc383c1c5900eb83608168c000e087501fe802a4108a141b000dc0cc4003608b4800fc4b840f41001b83ba821d40ee607b9042d81f7410ba07df064783a74201e0e17086e80d041f7a0ea504168179c2a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x77303dc8216c0fba085d03ef8323c1d3a100f070b8221424d6093d000f856341cda15c28075c001c0eea087503b981ee410b607dd042e81f7c191e0e9d08078385c119e) (ReplayFast.packedGroup 0 0x1118141837bc0222031b03a081b8c1f4e08b68103c1dd410ea))))
def a17 : List (Nat × Nat) := [(12,0x3a41900b405482801320860388154052014), (13,0x1f20f007003541900b804c82040f007103401800a00410148090032007), (14,0x4001f80f906082c014008603e0100052027), (15,0x3c01c00cc06402c014008804281800a0010), (43,0x3f01f20f007003601900c105c02d0140099048022010c08003881a00c2055028012408003801a80a4028011), (75,0x1fc0fc03e01c40de02f), (117,0xf907483541900a9050026410a07103000d4052007), (125,0x3e016808604202000d005802a8104052014), (136,0x1780b805002000fd07c03c41dc0e607203801840c0054828810007903881b00d006002c014008203c01c00d4060029), (142,0xf106403041700b005001f0090040), (145,0x3f01e00c805a01c40d006102a8140090030), (147,0x3f01f00f007003041700b4058028010007903881a00c20550280100068030), (161,0xf807802d010007903881a00b005502800d4052014), (208,0x3e41c00c105b828013208103e81c40c0040), (228,0x16007002000fe06102d81600aa050), (247,0x6082f416e0b0057829811c02e), (248,0x1fc0fc05701f00e206f), (255,0x120068028012407003001780a404c0240088030010007), (259,0x1e00e006a83301900b0052028013208804282000f207103401800b004101c00a4048007), (266,0x1f20f406c035c1820b805a01f80f0034), (272,0x1f80f807003041700b405802800f807103401840b005501e00d4052014), (283,0x7f83e41e80d706082e0132078), (312,0x1f20c806082e01680b0050026410c08103881a00c20550280100052014), (350,0x1f80f907803381900c105c028010a08003e01c40d00550280124080029), (398,0xfd06703041700b4058028013c08f04301f806800e), (401,0x15f819e0cd0580280110010), (420,0x4001fa0f407602f01600ae052023011407c), (426,0x2000fd07c83d01cc0e406683081820b805802901440a0049023011407c), (434,0x2ac0d603a81780ba05802b815408c016), (436,0x6602d384d01b60b405100e006e035012008803c014), (439,0x55407803b01c00cd064030415208504001c40d006102c01540920410148044014008), (441,0xb4e13407f83f01f20c105c02d014009c04c81f008003801a809003c014)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163045280de428fa05870122856ba046b00ed048680cf402c6093d082a8417422ce055504bf80a2405220293084083b0c00f202350192c000c2a1a0e230974408d620ba00ed08b380a441d86007b090880d041a020073003c82434129e028d006983c3c12860901048580c3c053a029708988035c137612e7084e84f4c064a0009080480864046a0331017f805540323096300c840d060e9a075d04ce40cc604320b848192c0a4c129e090d09f88416c1f7602f985788430a0583013b00ae4035e1a02030f014a841742262107b0972823b419ba0e6b04718047c1f99008584a7803b4121a05a302cf8001c07f203ff00758058c003203fd005480fcc07de093d0042837ac0d8a0289014680a4405260dc900668034c1e1e0ec3017c80b04054206e7003d8484401ae024504df838f40eda02fb0a578403c1c2e0ca70a8680c6e1c4602e18414805fe1b56089c806bc03b4127a000701fc80ffc02c600a902d1837ac05220ec3003d83c3c0dce06d5014980a2412fe090d019e80ff407de017f006b8000c2a1a0e2308678416a02ff06c501ff80ff420aa0eaf034c815541a0203f90908837240e8a05a30391815c42346018309fb8279c0c32099d07528156c285500d7807680a441d86007b0680844c41e1e0943048580a54129e090d083d84b9411da0a09066e839ac02fe08e304bb8047c1ff60ff50a7d8116a010b094f00768243401d6033d02cf81664003203ff01fe802a4010a099104c782634132602e101078084403ee03b101d98509c113a037103b681f5c10aa0c8b07dd80e34295e0c8104148343c201e0c95070b8329c2a1a1503006b8046400e600d3078784c6c22ba0dfb0500855e205c3008504c982634131e099104a7803b4121a00eb019e8168c0b3e0599000380fe407fe0163000c802a407e6093d0170826fc1c7a076d017d852bc201e0e1706538050404f6092b018d801ec22860e70818dc37940f3a032308d18223c027a0e5d013980574114e07fb00b6818ec06a200cd02ef80ca205f7099305248489a05c308cf04c68263c129e00ed019e8168c000e03f901ff8058c07fa00a9049e809141ce215af014884e14047e02bf813d824ac2285024584c98263413220079003d84b840f3a00ad82aa8509a010b05a3000380fe407fe00eb00b18006407fa00a901f7841540aaa05dd0840802b4000602b70107807dc041a0eaf086183eec071a105b0122802140ae213f6815bc000c1196105502ee803b4121a033d00b1824f402820de5013d83c941262155302b884fdc02b61211068080adc133a11a3097380d44213a027303e14050600060289014985382015b03fd01ff8006420aa055508408177401d6033d02d1802a407f20007005681b040c12020d01d883abc06ea017b02b881c8402820fc109fb8003c147a12110680838a4133a12e704f3842741a7e02b703f6850a4063e12f3072a405ee2262094f007682434067a0163049e841ec13020f250ad780a34052a029d003d8034c1a02090b09728286c142e08ed08bb8337402fe024d00bd8238c0517095f008f80a2a015b03fd01ff8006420aa0555084081774226200eb019e8168c000e03f900b1802a407de00ad0107807dc07620eaf086180dd41f76038d082d809140ae213f700428003c00121211068081d7c133a12e703a682af4147a09e1047e80a2c056e026b0148850a41e1d0085882a817742262094f007682434067a093d0a0a84fc404f60f250495825e412fa02b7003d83c341ce21125008c83a6c2452151900518261c010a0ece815bc48441a02099d0973809ac213a0e5d03f640916129e00ed048680cf402c6093d083d826041e4a15af014a84fc400f6024500ac8340402f60231847684b92015b03fd01ff8006420aa05550840817742262094f0076803ac067a05a3000380fe402c600a901f7824f4015a05710a1a84fdc028200110007800241d5e1211068081d7c133a0abd08d184b9c1376074d051e8279c213a0fff04f0823f40516026b03f68038c22e608ff0118409ae0c7602e08133c0a4c02da0de5013d8033401a6026b0133825f4054b0987080240a2e129e00ed048680cf4127a0f250ad780a340522007300368034c1e1e025184a18402202830019082a815c427ee0a8301fe80ffc2102000701fc803ac02c600a900ad848440282074d04ce4056e129e00ed019e824f400f60e710ad780984042e016f04dd842741d8e0f5080a0c0ff407fe1081000c841540ae213f704ce81d7c1506143508988001c07f200eb00b1802a41a020abd08d184b9c13760a3d084e80504042e00790039801b41d5e09e704f0823f4049e015b024884c02049f094f007682434067a093d0149805ac02de016d06f2809ec01460f0f00668034c12da026704be80876130e01c4810bc03b4067a093d073883ed40496029100b784dcc1bc9014181fc80ffc1a0212e708d181d7c0032105508988253c01da090d007580cf4000e016301fe802a407de093d035683c9426e20eaf014480a4c27e20ff906c48028c02ba06c904b780222015b113104a7803b4121a033d00b1824f420f609810792856bc051a0291014a801ec00e6006d00668034c1e1e0d0104858261c128612e504768337411c600ad000484004201202bf010b8044612d6017a8056c238c121a00ed04a780a3401a6090b014980a2427c213f10051805741ff2096f00568022201d7001901ff80ff4015203f9049e8001c0fbe077303ee8216c0eea07b9042e8227c102e0c8f082c849ac10ea0379048683a74119e05870807822141c2e0ca70075822cc01e213970785822d402220a4308c7805041a8e001f0ae184624040f049707094050607fe000701fe821d4272e08cf01bc8161c015203f301fc81bcc040d011181ff8001c07fa08750075822cc272e00f1046780de40b0e088504c081dd40ee607b9042d81f7410ba07df064783a74201e0e17048680fe424d600a901f9824f4108a094f089d8081c0b3a059702e381aec0b960d2d04548050402ba02930173805bc0221) (ReplayFast.packedGroup 2 0xe93015440216129e00ed0486803ac067a05a3000380fe407fe0163000c80ff4015203f301f7824f4010a023501bb837ac051a0291014980a7401a60f0f07618242c12020943003c801ec00e6024504df838f40f3a12e7044780dec000601410711808442b4d037b842a81db4119e098d04c784024194e03310807808442b7614ae81bbc233c067a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7ad03e38480c0ea20e1f03a980de428ea0555080783a4407760f250a138385c048a005b01438083c1e89008582d18001c07f203ff00758058c003200a90042821c4219a) (ReplayFast.packedGroup 0 0x2dc058c003203fd0054824f4067a008504068204c1016))))
def a18 : List (Nat × Nat) := [(45,0x1f20f007483801900c005a02c01520a004c822010c0710308104052014), (86,0x3e41aa0c205c02a41440a004c822810c018), (107,0x2e20fc07803801980c80580280124088043021010006c030814009203c01d00c004802200f0070020006), (117,0x3a41900b405482801320860388180052014), (136,0x14c06601d40d806502e014009a00c), (160,0x5c419006802c014009203801800a4048007), (173,0xf007603801b80d5066832018008604201c40d006102c014009204101a80a4022008), (189,0x8003f41e80f007003301900c005a02c014008804302100e2068030816009204101a80a4028006), (191,0x1f20d405f02e016e0a604c81580a8036), (200,0x14e06701ec0bc05b028013c08c00e), (259,0x354152099048822010a045), (267,0x7803801900c003881a00c2058028013c09204101a80a4040008), (270,0x3a81a80cc06402d010807e033011007803800a), (280,0x3c01c00cc06402c0140091044014002000d), (282,0x3f01f20f007003201800b805a02c0140099044021810807103401840a804902080d4052014), (295,0xa483c01800b403881a00c205a028013c08404101a80a404401e00e0050014008), (296,0xb404201f80cc04401e00e002800c004), (307,0x5241e00b404001c40d0050027810807803801a80c004802200a002800c004), (309,0x1fe0fd07c83d019a0b004f024812208a04302100f804c), (325,0x3c01800b403881a00c205f026812c092045021010406a0290110050014006), (338,0xea06a0330190084033011002800c004), (347,0x7e83e41e00e006c03201800b0050024811008604201f00e206803081600a804902080d4052007), (351,0x2e0141078032010007103401600a00490180080022007), (352,0x14806401a00b0057028013c092008), (368,0xf906a02f81700a604c81580a8036), (380,0x5201ac0c804302100d0061028013c092008), (381,0x3f41c80d4064029014009d04c822010a049), (397,0xa403e41a80c805f02e014c09903401840a805002480d8010007), (402,0x5202500f906402e0140099044021810806803081400920410148090030007), (408,0x16007002000fa06102d81600a004f), (416,0x92045021810800b), (445,0x16007003501700a004c822010c08504001f40c2054028013c07402200f0070030006)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90d01fe802a4114a1109005b8083c01de01408001c001c07f203ff00b180ff4015203f3092780cbc142e08a5088483634016e0003076f40076121a03fd01fc82db40b46000701ff8058c015203f3049e837ac287e08a508848194c249e00b7000180074142e020f00778028c1b1a0ac8803ec0ff407f2005b000482db40b460599000380ffc01d60163000c802a407de093d0898841542406105d02aa8243412fe0deb01978254c2102028d014980a74010e13070057801f4013e00e500778416c1f7610c300fb8388c16aa015d009d804fc213a00df008f800dc019e02a1015a804a4043201610119c1d3c0ebd0161882a81244061e105d04a9844c402c20ff10802840240446055c80b0c037c050a113107248239c122e016109a180896122a100a810cc01c4044a12f680b0c037c217613310a7982c22025302190065c08cc0499003786f580c3c12a6032f04bf8242c01961071070080c040446022504c48251c006e012908044047e0476006b06ea400de050a132507248239c12ea100b0a3b801ac006d00df89738340200fb03fd01ff8006420aa05550840802bc000e03f90054803ac0b3205a3002d80024010e120305b68417402c6093d06f580a3427da031f014980a24050a0953019782434226200cd006980ae4054202b504858047c001e00a300aa80b2c00fa0e23004184ba200fb03fd01fc82db420ba09530197824f4015205a306f5825fc121a11310070801f2015f09b701a0401f6213a000f0485824f4015205a301fe80fe416da105d06f580a4c20aa1131003e83ff4264a0b5500b08430c12de008182578052200fb109d00078242c127a00a902d180ff407f20b6d082e837ac063e028504a980cbc12fe03ff01f78392411ce091704a2801f41c2a00330035802bc21760faf01ac8424c26620411001284d3420b6046b06778037c1545007d84a28242c226206690a79842ec122a0081003e805661532045a8070c003c1216030f0111823a427c202ff066e8251c12ea00e080aac003c041e06ad003b8199c20820153870a84c9a023f03fd01fc82db420ba02b9000380ffc02c6093d00548168c1bd6031f014b80a4c0512105502aa84204065e097f090883404068211a30973826ec213a13d3008f83abc059609e701ad83ebc2126023d01368488c02aa013b06328430c05ee0fbb09ad4047e121602b9049e802a40b460deb018f80a740526032f04bf841540aaa113101fe8001c041e0011035681a7c0282132100ae80cc409220ff1009d8234c21860cdd09108251421260c650328808f404da0225017b801a4189e00ad88068116a010f0163049e82db420ba0deb018780a74240609530197825fc20f60223083880bfc054202b500568021c01ca105b07dd8430c03ee024d011c84822010f107b00b1824f41bd6028d01448480c12a6097f0486844c401a6090b04a38021c001e08e909f08028c19ba09170471825d400fe00e184718245c200a008107fa4021e20f6022300b1824f41bd60295014480cbc12fe1131090883404068212e5050b823b414120fa3066e839ac21260975008f8035c000600a3003fc021c00fe0cf0806bc25d4053a0289049e840141fea026900408028c02b20153012680c5419d900ad882e80c3c24060953083d8088c05fe029d014680a24121a020f0008803bc028202490a8c8034c00ee006f00348251c01ad0009802d8006407fa06a5000481f4410e2085103b2802b2001300eb019e8016c0d4a05a302cf81664000e03f901ff8058c003203fd005480fcc127a0009005b80384064a097f06f58204c0522028d014480a1407f203f301fe80ffc0b32059f0352802dc064a085503eb81db4119e00a90486803b4129e00cd006980a840d9a02f30007819bc00f600a306eb8044c11ae00db84a18036c290d02f38486803b4129e028d006980a4c07f203f301fe80ffc0b32059f0352802dc064a06eb04df821540eda08cf037b8168c0152000703ce8468c25ce088f019381bbc028202f28193c1db4131a0dc901d880ecc06e209e70a578403c1c2e0ca70711813641f76089c8192c26fc1326098d04c883724114a0649075f80bec245e035504f480bf60c0603b28070c264c067a000701fc80ffc02c600a901f9824f4222e0881095683c94295e0285013d84b8400b100b784c982634132200ac8004c016c0d4a05a3000380fe407fe00eb00b18006407fa00a9049e84154240605550486803b4129e00e10122837ac0512028d01498033401a606f501928242c000e03f901ff8058c127a00a902d1837ac063e0293014880a24050a1131019e81bdc0d4a03fd00048003c0cde007b005180b2c20820e1506eb8044c016e0ff703308241400490009800380fe407fe0163049e802a40b460deb018f80a5c0526028904bf81bac226203fd035283724067a06f7090883404068211a30973826ec0cc2109d01658002405e601f700aa8430c24461221084940bce1216029d014880cc405e60073003683fbc201202f984a28337205e7090b0089837540492090704a1847220597093d005180be41f761221082d8424c01b600df072a409162646105c8070c006420aa03ff01fe8016c0d4a055501d880dd41d5e068b09018253c01da090d06e4803ac067a05a3000380fe402c600a9049e841ec13020f25014280a24051a029101498033401a606f504c380914056a027b01928038204f7066f0083c23a41e5d00e1837d80c3c20f60223017f8251c0df206cd048580a54051e113101ff80fe424220d0101a084b9411da0a0907e4833741cd60975008f840141fea0ffb08018020408b602f3036f8041c059600e08122c155420ba0a43032483afc25de09e90908834041aca0085850d84b9200b705a3000380fe407fe00eb00b18006407fa00a9049e8016c0f9a0839040381d641076084103d78417c2912075b048680de40aaa100f074880eec284e0e170653820f40d82020f007782604028202fd06f5809ec10960327019f8213428620ea4802dc168c000e03f901ff8016c01d5) (ReplayFast.packedGroup 3 0xe127a001d01498033c0006097f0034403360b4603ff01fe80fe4000e00110007802dc00ff12e103ce401a60526099304c68263c0b3e03ff01fe802a407e600690072803bc016e076d088b820a4255a0fbb0a5782274201e006f87118329a00d300a902d18033c17ee0953014680a24050e090d02cf80ffc07fa03f300668034c01461519015080ad400d2006f01bc81554016e03bb0107801dc24f9006f81878264c131a098f03b68445c1102135f0956823a405fe14af066e8251c201e091704ba801fc194d006980548168c17ee030f014e8233c07fe03fd01fc8001c25c2023f03ce81d24044600b7017f8083c25be094700a08093400de006904b084022019f))
def a19 : List (Nat × Nat) := [(1,0x1f80f907483301900c105a02a414009904302140e206102a014009204001a80a4028008), (4,0x7c83a41900b405482801320860388104052014), (27,0x3f01e00d506681f40e206803301840a8050024811408403901a80cc06001e0088028010006), (45,0x7c83a41900c005a02a414009904301c4052014), (55,0x2aa052019008a04301a00c20570280124014008), (62,0xf907483201680a9050026410c0840388124052014), (63,0x7803801a80cc06402c014008804281500a0010), (64,0xa3035c19e06602b013808e006), (66,0x3c01da0e006603201600a004882200a0010), (67,0x3e41e00e607003301900c105c02d01600a004c824811008604201c40d00610248100052014), (86,0xb20390168074036019807803800a), (87,0x49021810800b), (91,0xf906a82e01520a004c821810a018), (101,0x16007002000c205c02d81600ae050), (102,0x1f20e906603201520a004c821810a0540280124052009), (107,0x2e20e607002a810007f03d81c80e206803201840b8050024811408403a01c00ac052024011002800c004), (109,0x16407202100fc066027011002800c004), (111,0x6783341600a00440218108010), (112,0x17107e021010007d03901b00c8061026812408403c01980c00520270120050022006), (131,0x8802400c204d0248104052011), (143,0x16007001f40c205802b814003e011), (148,0x16007002000fa06102d81600ae050), (169,0xa404401aa0cd06402400d006402c01500a004c02481080600220100044014008), (170,0x5202200d5066832015209903401900c205402801240840300148088032011), (172,0x16407203501980c804201d00d8066022), (268,0xb882700fa06101e0074028011), (274,0x3901980c805a02100e805e02b011007803800a), (281,0x218108023), (290,0x3e41aa0cd060821810807c), (317,0x11006082a40c204d0248104052011), (357,0xbf05202500f907a03601900c105c0280132088043021010007803881a00c205002781240700330148090030008), (380,0xb881b007803b01980c004800c), (382,0xf907a83a41700a004c8258110018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fd014182644131e098d04c980ffc27220163005480fcc127a0f25047480a14052602ed00a083d44092e0d8d09568384c142e103d00198120c1f460077047081ce41d5e054b0653827a4201e0f19068884bfa050f090d014182644131e098d04c984e4402c6093d0970808fc0f4a005903c381d240f260981079284f7c0e3a0e5300a08290c27020ca7024183e8c0e06101508d380b1408c207148141c0cbc2495026d84868264c131a098f049e81db4110208a304c080cd401e213df07a08229402820a4306538403c295e12ad05348489a047b090d04c88263c131a099301fe80ffc272208cf000380fe402c600a90352844ec01da023d07578152c049a000f0337801ec207a118b09c2809a61c4608828126c264c127a12e1011f81e9400b2079f04c084f7c0e3a0e5309c0851c405921015092481c52047b098d04c7824f40eda08810451837741d92037100a08089e295e102c803fc00241326098d04c782644000e03f901ff803ac02c6001901fe802a4127a007f035d81734044e081303a88387c100e080f09268152c201e000f033d82054194e107707834089e00fe05cb035d8165c0b3a000904c88263c131a099301fe8000c01d603ff09c88001c07f20163000c802a4044e07590420852241092142702a58403c066a00f1018b8210c1c2e0ca704258388c05ce02cf068880ac40472084c8113c01fc0d76000904c88263c131a099301fe8000c01d603ff09c88233c000e03f900b1800640152093d089d803b4129e02270a138152c0476000f033d801ec28ce0e7109c28220c02df016f0711408ee131e06bb04c98263407fa099101ff8152c01da0007089d824340b9605cd02e48171c0b2e059d005480fe4127a0e3303d2801640f0e079303cc81e7c062e1239038e83a74130202b10464808e4202a0d1107c880bb41c61023981bc8264c131a098f04c88452c1a720a1705cd814dc1d41022782e6816741326098d04c780ffc07e603f9049e81db4110211170956852bc201e0e170107819ec28cd020f871981e7200ff000904c88263c131a099301fe8000c01d603ff09c88001c07f20163000c802a4127a007f04098206c0ea20e1f04038203c01ea100f07648385c194e02850149856340282015d024b8248c11b20e13078681e3200ff000904c88263c131a099301fe8000c01d603ff09c88001c07f201630054824f4121a007f03ac852241092083d080780cd401e20f2500fbc0504194d007f8486800241322098f04c68264c07fa0003007580ffc2722000701fc8058c003200a901f9824f4227600ed04a7801f403ee12e1003f81e9426da07a680fbc253c01da08cf04c68263c127a000f003d809841ce215af04dc805bc22b21384803fc001c127a03f9005480ffc003200eb00048000c227600ed04a7801f4121a099104c782634132603fd09c88233c02c613810970808fc0f4a005903c381d240f2614430764856ac00f20141038a83abc194e038b08d381c0a00fb01630440856bc00f6007e8004c000c01d603fd005480fe4219a1203084a8243401e2020d07858417400fa000900b0c1bcc1a8d000981fc8000c240600eb086684254041a00a90486803c41e16105d000482a0c07e6007d05218419c0032105502b880cd4000e03ff00b180ff4127a0c43080d84074246a099d07ab8276c13b209c304e4837241d5a0d17029f81b0c0c2e0a69009fc298c0b59007d80018480c01d610cd084a808340152090d007883c2c20ba0019082a800240ae20a83019a80ffc07fa03f9049e8001c20be123907ab801f40d7605cd02e581c7c1b920c57083c83b6428b613d1050b813bc09e60491038b8296c09aa00df003d83d440277016f0738401f6219a109501068406c203a007d00088003c1b9200e589088267200fb105f08668058c02b6121106808037c133a109d04e18271422d202168004c000c240600eb086684254041a00a90486803c41e16105d019a8006420aa000701fc80ffc02c603fd01f7824f420f6098100048290c00fa0d4707d1840741e4a0e53084980b1c028212f3016283abc20b60011022084dc40dfa0d82803ec4254219a03ff01fe802a407f2093d035281bcc1b92101b080e83b24133a0285013d848420013107b00018480c01d610cd084a808340152090d007883c2c20ba0335000c84154000e03f901ff8058c07fa093d082f8253c24720f57015580a7c00fa0ec90ac48002200fb105f04a7841ec1302105d084a8083401e20335048680ffc07fa00a901fc824f40d7605c902e68172c1b920eaf0034848441a02138106b882b9c0c4a09e7055c8424c265202ed002d80a0a00d3105f019a819ec00f61468802dc3724015e0eaf04c084174212a020d019a844c424220d0109c081d7c1ae2036b05738376c0c4a08ed05048279c157209e10849823ec26520f7d0134809bc19e20cde8004c417c219a1095010680cd4127a101b080e83b242b5e0141003c81bf421450003800380fe407fe00eb00b18006407fa00a9049e8168c00b6000905b68000c10e210cd043d80de4016e0deb074880a1410da00f3003b8199c1e61000380048016c0b4600eb000c80ffc07fa00a901f980fe4000e007d04c782634000609bf071e81db41026006900078385c0f3a100f071980074295d006980b1824f416da09bf071e822941bd6029d014980cbc121a076d04c68263c019e013b0a578403c194e0e2300668227401ca00ef0034404ee14820371095680ef40902119301138181c0492020f06f44033e127a0b6d04df838f4114a0deb014b81db4131a098f03ce80db41c6612e7044780074295e100f0653845d4027a15fd09118190c114d00cd81498388c113a02890051805040106020f0034c3eec1051001d84df8290406e212ad027480ef20007007d04c68263c07fa03f9002d8002416da05a3000380ffc01d60163000c802a407e600cd00018204c0ea20e1f040e8203c016e100f01978088c194e12f509754000e0032000701fc80ffc01d60163003e8033407fa005b000482db40005) (ReplayFast.packedGroup 2 0x23d004f803c401de077b0393822240a96100f0792822b421520ca6811ec002407e600a901ff8006401d6000701fc8058c0006099104c782634132603fd09c8801fc04da0379011e82434050608cf049e80a1c052e088909c2848d4299a0141014f8290c1bca048307d1822341c9e026f046481fdc08ce045d0702826f41845029780078001c07f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x285014983aec02ba049706c6823641c2608ed001981e32013f000701fc80ff401d60003003f80a0c0012099104c782634132603ff09c88058c003200a901f9824f404da) (ReplayFast.packedGroup 0 0x67))))
def a20 : List (Nat × Nat) := [(1,0x3e41d20c805a02a414009904301c4052014), (4,0x3a41900b4054828013208604201c4052014), (14,0xd106683041480a004e8264110085), (25,0x17106a83201680a9052026411008503401600a004901a00c0010007), (45,0x2e010007c03d01d80d506802e01600a004c822010c08403e01c80e206f03401900c204d02480f00700350180090030010), (52,0x1e20d5066030015209904302100f20710308124052011), (62,0x7803801a80cc06403001600a0044021410007103401840a804902080f0070030), (63,0xe906603201800b405482801320860388124052014), (79,0x1e00e906603201680a9050026410c07102480d4052014), (102,0x5c41f20d406402e014009904401a00c205402801240700300148090010007), (103,0x3e41e00cd06082e01600a4050026411008604281c40d006102a014009204001a80a4020008), (114,0xc205802881400920440218108010), (157,0xa4830010004101a80c0052020), (159,0x3e01e60f00748390190068), (176,0xfd07883041700b005482800e2029), (183,0x14106401a00c20570280124010007), (251,0xaa8171064022810c06802c014009203801800a404800a), (263,0x6a03401600a004402140a8010), (275,0xd404e02481140860428150014006), (284,0x10007f83f41e80f107303901b20d5054826410a07c), (285,0x7c03c41d20d906a83301680a9050026410a07103081600a004101a80a4028010), (294,0xf807803801ac0d506603201820b80580280132097044021810a08003881a00b005001c00d4052010), (308,0x5201ac0cc06401a00c20500260124010007), (321,0xf807003041700b005002040e2061), (323,0x3e01e00e006a83301900c105c02c0140099044021810a071034018409204001c00d4052010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b1002c82214001615c28041c001c07f203fd00018169c0b5608b30019806240ee6077503dc8216c10ba0c8f03ee81f7c1d3a100f06538205c01e2090d082c8002407fe00a901f9824f4055a01b106fc806b4110a048709568070c242e08a900fa8362c24720d13016e824bc014604830041808120093004904164070e000e0817045980ab4031200f103dc81dd4127a1235095a8157c03ea08a906cb82f0c105a030500d9822dc116a123b090d406b6000e077303dc8216c10ba0c8f03ee81f7c1d3a100f03ba837e4102e05ab045980ab401e2090d02d380ffc0152093d00d683bec246a12b50144807d4014608a900418365c105901b180038205c000605ab045980ab407f203fd02d3800cc031200f1082c821740f72077503ef80ffc0152093d03d0826e41e360e3301b68350c110a052104c0848d4256a0b77077a807d4234a028d04548279c2a9613ed06cb8356c116a082d06cc80b14116d018988fd801d6261e118e8019c001c10b6085d064781f740fbe0e9d082c81ee40eea000302d58169c07fe03fd0422844ec0066089f01bc8122c0aa60e13077880ec400b200750997400ce0b5600070422844ec0f72085b042e8323c0fba07df074e8403c102e08b30078824340eea077301ff802a407f2093d01568552c25a614490146807d411520d970416851841bf207a1078d838cc110a05210007c26041de900098001816ac0b4e03ff01fe802a407e603f9049e8001c098604c7026481aac210203b301d8800cc03620009014181ba4001e037901ba8480c212a00f1010680cb4281e1235052180ac409060fa3084984bcc05a20e530176824c413020de50833841ec04de05710756842ec23e60a8c8007c000c001206e9000380fe407fa003302d580a0c036203ff026481aac076203b308408131c098605a7005480fcc127a015d04c882634132612ad04cf84e440396000f0409849340386080f04c0842841df5000f84c681ba4036204c702d58169c07fe03fd005480fcc07f2093d0486803c41e1600eb045281db4041e14af0007819cc201e0ca70ae180624110101cb837481aac07fa03ff026480ecc210204c70261816ac0b4e00a901f980fe4000e08a300e5805a40387070100c4806d6248611fc80c4c290c15060483050e83bac13d211d680c2c46542302016d845f805ae15060d7880b4c222411d2116480aec4154240612150075842520013003301ff80ff4000604c9035580ec4210205ab02d3802a407de03f9000480de406ea1203084a8417c066a00f100ae8480c20be094f084a8083401e203350486802bc0362093d09088340423220f1b0807841ec13020f250ad78394c051a02910039801b40e1e00d30787832ac0d9e06e1006e8110c1f8d000980198000c099204c702d58169c07fe03fd005480fe4000e000900b48206c100e124d019a803d402b9016984c8842041326098d09c8806c402d203350078803ac041e015d0420405a61326098d04c881aac000e084900e5844ec01da015d8007819cc030900eb819a8050a00131055090184854212a0009082f400ce000606ab02648131c0b5605a701ff80ff4015203f9000381f7c0eea085d040b84164116614270486803c4272e0f0b044f822d40012084505218463c0286001980da838cc0f410009889d8070a000703ff01fe802a407f20007000c803ac02c60003000482644131e098d04c9800cc101a0871043c8243406f20335007884e3c062e0e91043d821b4027a059d02cb81aec0b9613830a138152c1076023b0439848e400f602b106a9808e410f9013d8436826041326098f04c88263410f2138f007880cd406f20163049e803cc1e4a0e530148801fc266e087d016180b1410e60fab0411401fe0552083a8019c00241326098d04c7826440006000701fc80ffc01d60163000c80ff4015203f309c8800cc137e0e3d03b68204c11460335004f82a0c00fe059d035d817340e3e02fb06ee8083c295e09a3033d8403c09de0ca703988476400f60e4d0420401fe000e03fd01ff800640006000904c88263c131a0993007584e4407e6003304df838f4002200a904098228c066a009f0541803c4121a03f900b1824f41886007f0521828740162013d024183e8c146611ad04538117c08ce08290721843cc058a088f01688394c29e602e704c083b5c092a0f50809ec0fcc07fe09bf071e8001c07f2016301fe802a40d4a06eb0337801ec1bba118104d181bc41dad00b184df838f40eda098d04c7824f40f3a020f097380074111e14af08078329c02820de5072e809cc114e122d03fd401fe000e03fd01ff800640006000904c88263c131a0993007584e4407e6003304df838f4002200a904098228c066a009f0541803c407f2016301f7824f41082094f003f801ec283615af05c68085c1bba0f4f04478268c1649007f84c88263c131a099309c8800440f3a11a30973801fc111d001183b682634131e0011070b856a41bb9007f84208204c114600f1019a8243410aa07d703b682644131e098d04c984e4402c6093d010b801e400e6006d06ee80dc4295e100f065380504027a0de5072e8057404e602750453844e4049e07fb023e823f400d703510549400ce0012099104c782634132603fd0001803ac07fe1391000c802a407e603f90003801fc0506003302e681bcc0b960d47071581204125e0a07050b828ec1482006b04098203c249a081d06c6826041ea202230717401ae0b9a06bb04c88263c131a099301fe80ffc2722000701fc8058c015203f3004f83abc0a960d8d04f48278411fa023d0007819ec1ea201890035803c4111208bf04c0801c604460bbc8035c05b405ce016b0486824f42a3200a30069801ac204a08888035c062402d2029304c0823a41efe0e9f07e28338400d6007104a2825cc01621006811ec38cc0f4e031703d24027e114603170452400ce000e03f901fe803ac0006007f0141800241322098f04c68264c07fe139100b180064015203f3049e8027c10260751070f8203c201e0f25070b800cc194d) (ReplayFast.packedGroup 2 0xe3306a180a3405220295014e81314098208970a978034c1e1e0e7109568250c12020073098d83bdc02e3116f00b88028e039e0bd28041c0cf4066a08488019c000c0b5605a701ff80ff4015203f9049e8001c0fbe077303ee8216c0eea07b9042e8205c191e1059045983a74121a00f108078329c0066018900418227c06f2048b02a98384c1de2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x18900dd801ec1bf20e71008c852fc2a910189863483b041192081b04248253c01da090d043281c9c0fca086303f181df40f7a0083049e8497c00b2021b00d583c941e36) (ReplayFast.packedGroup 0 0xed843281c9c1092090d0807803b4194e))))
def a21 : List (Nat × Nat) := [(1,0x1d20c805a02a414009904301c4052014), (4,0x1d20b405482801320860388124052014), (7,0x1700748324152080038814009a030), (8,0x1f00e006a03201700a004c822010a05802a0124052009), (12,0x1c00d0058028011008503881800a2049), (25,0x1d20b405482801320860388180052014), (36,0x1c00c105f818006c02e), (53,0x3b81b40be05802bc14c09c049024411e02e), (56,0x14c06601f40d80610268124088011), (58,0x1c00c105c02c014008103e01e40e2060), (63,0x3c01c00cc06403001600a004402140e2068028012006a029), (65,0xf806002040e2061), (79,0x3f01f00d405a02000d005802a00d4052014), (81,0x14c06601d40b805902a814009a04a), (88,0xfd07803341900c105c02c01480a004c822010c08504001c40d006102c01500a004901c00a4048010), (117,0xf807802d00f207103401840b005502800d4052014), (118,0xf807803a41c00c906002e01680b00548290140099049022811008604282000f007103401840aa03501800a402800a), (158,0x3f41f00f007003541980c805c02c014009904402140e2068030812006a029), (174,0xf807803801a80b404302100e20680308140052014), (180,0x7c03c01a80cc04001e00d00610280124060011), (181,0x7e834019a0c404601840ba055), (182,0x1f00d0066831011807c03c01840ba055), (184,0x1600a6038019808003a81840b805b02a814009e04d), (194,0x7c03c01c00d0066831012008c04001e00e206803081600aa0500180080022008), (218,0x1f80f807803801a80d006683101820b805802801380800308154098040), (286,0x3f01f00d005a02c014008804282000d005801a80a4028010)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x66f003d8253c07f203ff0005816ac212a00f104868001c07fa028302d3824f413020efb047484ce42a521085066e82b14022600b3085d401b6000e00a900018169c0b56003301fc80ffc0016015d01fe8154c001206a501d880dd41d5e068b09018253c0506109509f484174210200f104868166c127a1211068083c6c20f60981079280a34051e029d01768496c0dea134f084983444267610c304ce8365c158a105b0ae684432001701bb00d5834041e36107a8004c00cc000605ab02d380ffc07fa00a9049e8020c00da05530840800241322098d04c980de409160e130a1383bc4265a000b003c81e44107a0077803b854b200f30213007b81ac40106093d0003801e41f6a1061012481af40d66053c8005c206c109207a50444803bc129e000b0a334002607fa03ff0001801b40aa6108102d5800cc0106000902d3802a407de03f9049e8001c24061095082f8243401e2094f0039803240376007b09fd839c41f6a105d014880b9402360f4107928379424b60931083d84cf40562048502b884f440a8213f704ce827dc01a6021300fc83abc2186038d02a183af41bbe14088069c41ec20ba109506f78092c06321093068b8285c164a0b23084e8295c031604d48064c02a4000605ab00198020c20be007309018253c212a00f1048680ff407fe006d02a9842040b4e03ef01fc824f424220d0109e883c6c20f6098100d583c9427b2028d014880bb420ba125b006983c3c1ce213810158801e41d5e00dd00fc8430c1b2e038d082d803fc1f5a00c900808424c21760ab9063184274299209e102b2814ac0afa13f706ac836f201bb1095072984ca401ba1093082d817cc1e46038b02218360c08320ac309fb401ce212a0201007d401b6000605ab00198020c0b42059b02d380ffc07fa00a901f980fe4127a000700768046400da08130420803c400e601bb003d839c40522011507a083c941256088104df8121c255a157709328384200e7085504c98322c19020c95040982104129e00f1048681f5c0eda098d04c782644127a079d0107826e41e36036d06a18131409820881044784ab41e4a14af014680a44201e13ed006983c3c1ce2117504528240412860079003980ecc263609e707588343c06b609e1051e828040e0a0ab7050e810741d19006d84c68263c0b56008302d3802a4127a00070100801b403760143040384fcc01ea007b09fd83ed41c220f4d040e80924137201b18407806b6090e01898289805aa00db020104c9826440b56008302d380ffc07fa00a901f980fe4127a00070075820240f8a0807092681e3401ea01bd0262814340982051304dc80db4102212ad04078086c1e4a0f4d014880a7400f200730036845bc165a03b3098d8205413ce0d9706578201418f20c9906ce803e6129600f90699403ae040200830486803ac25a601bd071981e4202331055090a803ec20bd00ed8001816ac0066008302d380ffc07fa00a901f980fe4127a0007045181ef40efa109503bd803b41035) (ReplayFast.packedGroup 3 0x9f90562834442176007b0861402ce20ba0a4302a9842040016109500788001c0506093d0908834041e36107b04c083c94051e029d017683444267610c306c182674158a10bb003dc347400f6021307578365c25e6039b054f8416a00f710950078824f426520e53087881afc25e60441082d401e6040201428036c000c0b56120301fe8001c07f20033000480a0c0b4e109501ff8002c0152015d02a984fa420ba006d003c841ec1506133d0001816ac240603fd000380fe40066000901418169c212a03ff0005802a402ba055309f48417400da0079083d815c41506007b035280ec406ea094f03768290c210200f1049e8461c2126131109a88430c21760d9705668416c133a0305037a84fda00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xead051a82a2c14b209e1030b827a40d860eae803dc0fe407de00a901fe80ffc0b4e05ab02cd802cc20ba0a4300058425401e200070141824f413020efb099c80a3c05da) (ReplayFast.packedGroup 0 0x326246a03050109807e42ac6105a8054c15c407fa03ff084080ac41aee))))
def a22 : List (Nat × Nat) := [(4,0x1d20c005a02a414009904301c4052014), (5,0xc9058028011008604201c40c2051), (54,0x3a41680a9050026410c0840388104052014), (57,0x3e016808604202000d006102a8104052014), (59,0x1e009004001c40d006102680a4032011), (60,0xf807802d010007903881a00c205502800d4052014), (61,0xe906a83241820a9050026411408604201fc0f8071030813406a029), (84,0x7f03f41d40e906c035419a0c405f82f01520a004e026411407c03c81d406a029), (89,0x3e01e00e606a83241820b805802a414c0a004c822010c08403f81f00e206803080d4052010), (100,0x1f00f006482d01520a004c822010c08404001fc0f207403881a00c205001c00d4060014), (117,0xf807803001680b0050022010a07903881a00c205501a80a4028010), (124,0xa003000c204101d80e006e030), (140,0x3e01c00d406002d010c08404001a0052014), (196,0xfd066832418809104601840ba055), (214,0xfd066832412208c04281840ba055), (216,0x3f41920b4048823010a06102e8154098034)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2818 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2818 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2818 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2818 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2818 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2818 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val) < 2818 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val) < 2818 ∧ newAt (outRef (448+i.val)) = (448+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val) < 2818 ∧ newAt (outRef (512+i.val)) = (512+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 8, outRef (576+i.val) < 2818 ∧ newAt (outRef (576+i.val)) = (576+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 584) : outRef (i) < 2818 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 584 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 584 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 584 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 584 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 584 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 584 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 584 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 584 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 584 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 584 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 584 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 584 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 584 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 584 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 584 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 584 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 584 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 584 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 584 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 584 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 584 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 584 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 584 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 584 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 584 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 584 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 584 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 584 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 584 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 584 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 584 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 584 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 584 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 584 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 584 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 584 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 584 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val) < 584 → wantedMask (newAt (2368+i.val)) = get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val) < 584 → wantedMask (newAt (2432+i.val)) = get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val) < 584 → wantedMask (newAt (2496+i.val)) = get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val) < 584 → wantedMask (newAt (2560+i.val)) = get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val) < 584 → wantedMask (newAt (2624+i.val)) = get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val) < 584 → wantedMask (newAt (2688+i.val)) = get4 s23 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val) < 584 → wantedMask (newAt (2752+i.val)) = get4 s23 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 2, newAt (2816+i.val) < 584 → wantedMask (newAt (2816+i.val)) = get4 s23 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2818) : newAt (i) < 584 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_22 : i < 1408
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
    · by_cases hp11_16 : i < 1024
      · by_cases hp11_13 : i < 832
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases hp13_14 : i < 896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · by_cases hp14_15 : i < 960
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
      · by_cases hp16_19 : i < 1216
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · by_cases hp20_21 : i < 1344
            · have h := newPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := newPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
  · by_cases hp22_33 : i < 2112
    · by_cases hp22_27 : i < 1728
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
      · by_cases hp27_30 : i < 1920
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
    · by_cases hp33_39 : i < 2496
      · by_cases hp33_36 : i < 2304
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
      · by_cases hp39_42 : i < 2688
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8111
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8111 < 584 := by omega
    have rr := routeEq (i-8111) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8111+(i-8111) by omega]
    change Replay.Sat f (wantedMask (i-8111))
    rw [ne]
    exact good _
