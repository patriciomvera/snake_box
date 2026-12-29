import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x13889cc4fc95d4af858c2c41600af85782ba15c4aaa5502ae9533a413a09ce4e639a1ccc9c273639a938af34789124892c4b424f3a21900c7e69934d1a5429614a0a49a44d2014832282241100850d986e037c1d02938dd07ec3f520204c07f83f81f984a8250127 else 0x73838cc2e81730b905c42e016f733dea81760ba05b392416ae3d059b8ec164e3771b5f3af877b4bcfa0b5604838677b3b95a47ec64e1fb8fe0acc3f5b25cfdaac16899e30ec075f3c41d78efc75c3bedf36f666a0be05e707429341d20f10764410204a582f6379b) else (if page < 3 then 0x3d39e8eff668435939fcd60e7abfd5f99c56624312995ccb665a8229799e085c377f1755f5eeed2ef3fe0b7eef62e93ea6ff37f1bf2df1af443d11f20f6c83ce74bf85f92f8b7b6bd08d4c6ce35e7a3bd0de857e3be7df12f6b7a01508a8854a2b1156bc55c7ce72 else 0x57840555baaef80a470a3b51d55053c8d4131d7512bc89442f1d8dd288de3f1c1bfa5f9efa57c8bdd5e9515c8bc45ba2c623100a3fa4344fed0028009fe20120008674001f7c7d784a3ed4faafb37dd3eca1150897d81ebcf3e79e3d69eacf3a7a53cd9e90f5079c)) else (if page < 6 then (if page < 5 then 0x69db4d9a6911a68dc7ae501816c05dffafed7e9bf0df52f957bcbd3c3759c6cd967033719f37ae631c3659550d465d32a596f0d78e25eb57b51bd93e604b0057fdbfadfa2fc17d3be4deeef4d26d5972d05660b3c59aad1e08903e8ec41023a3042901c74e3df1fd else 0xa85d42ab0150da86512e7f74632519324948613306983e9e14f2a77d3ba87b43ca1db835bed263702c655c1119892eb82a33525f932e06f035818c0ae002fd77e2bdf5ea5ab4d586ab354da9ed756b635ca2652066ba44cdaf1819c0be0530117ffbfbdfaaf977a8) else (if page < 7 then 0x6e1385eb3ae1570d5682ce362db31b60eb11631ac1b602cc9585b16360ad0562eb3133a19d4ce9682580ec04d06b305806cc365f63ab1cebeaa8b552aa3152f4fda7d53f2bdd4774cfa6d53409a2521d7a92ed4554b825d28a6973af4d14abd08f6478a3c2a1f56f else 0xb5a413aa4151aa8cdb52de96cfa8fdc0ada2fec7ed3f99fc54ffb63540aa036e9b613dfdf194e7b583d6adc947c771bb25d94ed47673cb9e74f35b57bcde9256c0a473a128bae88a2e5afdd0f45bb5db96dcbee59a07397681b6ae72e5032d576aaac9b701baadc6))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xbb6566632317f8c2460e3035a48d5c6be3655a7ba246b23615a88dad6aaea77438a1d64227d58bb84c502b1b73ab82c50ae9b707b9c443623f124abdc482aed6fb890d5e2e5b6f7ba5dbe6e570df87943da1e36dbb6c5ca6daf6dab9b5b66e4d735b975ca20e76b5 else 0xbc74b9e5bf2ddb3ad9dacf32a2b344a9acd92a3b33ca96cd373cb36dd02ee573e9435cc252972fb99ddaae65731bc5591649b27193bc9ca4eb27393b49e2c7163eb87d8eae1776fb1e5c36efb1cc8f04792c131e18f1d8223cd60fb70d81ac176ddbb1d81ec1b6df) else (if page < 11 then 0xbb9c64a253752ba15cd20f7718b885c02de2ee6732b8c2d39690675b1f6cad625afe232aa9a68fa93934e9db47f9dcda7677969eb50dd6ed3f6a2bae5d7af0d6a0b51dd76ebf787bb04ea67493a29d0ce82d25757b4a4eceeb1698bc24d926c3360baacbf260b780 else 0x658b29994aaf256aa8d1466a32518a8c143ea1c506a8013fa9f54f0a5b12d48e14701ab8d486a230017fcbec5f22f81784bb85d12e59724b905be2db96d8b685a82cd9668aca54e2a6952ca925482a39510a8654229e14eca677989d5de5af2b2e8bc94a36f0b1fc)) else (if page < 14 then (if page < 13 then 0x3385902a214d09984bc25a08e034030402f83ac1ce0dd856c2560bb0317f8bec5f0af45788bb0622ae6d71eb68530a60988290e36c30dd86c325930466e3291937fe3f19f7ef537953ca1e30f17784bbddde0e76729382dc12e0670237cdbdcde66f135ddae0d6a else 0x9ff4fd67dd3ed9f64fa67873d093fc9edf891f08f43d463d4e548e2c6f9e9d0587a6bd30fa6d3d3e93445a20a5152795f168a57a4e494d556c55a55ac7d1a88b4d6a10e0525837b495295c6fca52492a961498a4a497248814669c324440da3e7fa1c20de00d4375) else (if page < 15 then 0xbbfddc6ecb6edba75bb2e416ebb45d5cad0367fb41d45ac93515affd44ac51514a68d3a6d1d4e6af2538abc164aa72d922c494e3b105776c3761ab0cd77280f589a7c53de9e957fa7ad4c695358fac3d5eaae356ea704fda9bb4db9f95162899443a20d0fa869409 else (if page < 16 then 0x695c5f62e6f837c3a26144f482259496e902d211b5afb6b9b39d0e956da956a91257d2b2410b1c6621cf9ab34ae6a348019374c48bf215248aaa11423229f45655b91de36f136ffb7f5e0aecd6fdbbe5deec47622b77ddfabef5fab65d7e6d95770b64d78ed715c6 else 0x75636f62c2db88c7c2fa17899076c12950684f5c1a9e18f0b18092a09304a08398c44b022aa7754db0a8ea4649324a1cdda715c5a0189e5b947934d33b5c9f85af8b352f26949974ca12a290b3596ea4db69347ae418a1e1b73417586929a592dd0155530e20f304))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x261d6fa9414cd583cd026b8ed3993cca5790cc647f23e928c9171a08d141d60e407603a41de0e607283b80440234850030190d0d623b895c490f9c1c60db06782d1144a3c9a2cb01290f0a2d726652cc5bdfbe98404038aa17afad09c2671db5642598bb91dca995 else 0x6500a4222ec84924cf51a67241469c5419ad41e91b2e106acda1a5fd2dd02eb5123620cc71c4c1666d35eba53231e9a1ed11ca9d25a20dec2942153e92cdd40dc44c592768255cb651d7208d648e912d725aaf5e59e8d729322fb69eab39d51b5c45b14d7c7589c0) else (if page < 20 then 0x660c2e535eb0c6e65309b8e93ca1392aea493808df927090cb3d6e593325cd36a2a9505944cc460d78da0ead39999bcd2432cc3112f930035139c266a6c457f17b0c851842189938098b102629483304e7e36e1ed1df31d09d23706e8cb2173b25283b1309d175ce else 0x9b411014deadb9b6071a15eea79673ab659ec7f27500c5f42b14104d2e509517caca3ae25ca27c97187cc92c7551d4baaa8d283f0a70260124a7b1112090e782597eb0abe93e3b9b0b3f5c7c084f69f213ab872c754d3338b6418c4042a710deeba4d688054f9438)) else (if page < 23 then (if page < 22 then 0x95f9ce0ea33849a7cb15610ab39bc33762f25751b646e49e083c59229f856695e558b655b8694d98bbdcac8134d2bca1c563c48c590d2f897eb03a7451d9f0c03c129872c4782d31348bde2cea6674e4fc035422d24b8146596263a304b1849c7401ac80ec038ed6 else 0x2dd81c62540fd071c5d62ecb2d49aa6a1f2129d1c7975d4a8b367f6c4c4e767ff18852ec09011103354846102ff1820039eda34d8b28bb19900a818b1f3e6acdbb1f8b7069ac5bd663d3144374978c720f5f310a52764cc62c71606de2ac8ae6b1912345a6b7029e) else (if page < 24 then 0x52f82a9eccbc2a4aaac0b82044600b67818157c6bdccf08a7352ac94f4e63b37c18081e5858aec5c5d328348ce40b3bf8d55ed3c1be1e0e4c32d069529e4360f7824f92c2b5a4b625a8ecc97b17712bb83190a3356a296e4bc40054a3c62e32056299ed8d6b6ab2c else (if page < 25 then 0xcad1b42d6b93644b045eb6baa6b13a601f106f0ec45e802207a7cb1d8d66f26cb20c7fd82621357aa55e5b13475cca979b24be858da49245b3690ed09043e245411f88e15e218d6b04a4531d20110c3881a4526b03193512107cc3f1312629c4e4027b6517702f5 else 0x9652fd57e8a8f9c3b0129a73cf9e723b945c8de000d32e53f1df949c84899e9981b4a25c02d23eb02d191eea4ca009004eba94d07a03991cc4e634a5b8bc7da68a316d5308a256f58512b140364418c2a82134fb49754ce263332201ad5f808ac322f594e5a48240)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x9a14c605aeb800a12aacc02b6c2bfafe0b1ec0f42e2bf1840c1f6018b55346ab964310ed9920f502b922674e27f75c87e125e74d026a9b9f482510d0862000e01b771519a6682df126d6c2b621754c684e5fb04f80be3de93603170c887e4074a2d7b48ed946d377 else 0x21c2bd81363ee07a11283347394be0619d5cbf33d306512fe85f179308c5922144c18018338bad6e42601b46ab82c4a18087eb755b2866046a8891300b497a80383a954ec0340371400a393a34c84e90fe851a17d6109154f8d513054913892160a1cbaf612fabbf) else (if page < 29 then 0xcc8e62f0f187dc8a61eb221856c3166e33879c4ca1e4fb39f927ca4e4e727f98ac5462bb3699a3c53651f3e58b1c7de2031bb984ce5685309187ccaf207c650801b1311b57e2bbe403d5f56f6d3960aae4578cc1b8c53dec52411f0431459b227c52ed52504d6055 else 0xc9e66270f38b9cac61cb31f992cbbe3e32d7a03d2c63472eb99bc28e82314585bcade14b385990ca2658b2c9a0ecc3611b1eb9fac7a67170d59d2cea637f41b855c2be9333a384ac70e73b3d78c9c656343245a25cf8e8bf40388ccd6651b3998e6c30e81f159988)) else (if page < 32 then (if page < 31 then 0xd9bed9767bb49d52e9875c3a77ddceeff72daffd9f6ab77b3aacdb26e27549b2ad7f6c5b62fb3bd6e6a6b653baad7b6cc3545b68d99ee2b60bab6db66bab4dba5bdb6ec1b7b9a89d5c6f83749ba2dc9e9736c3bd6dc66c2f4e5b88d316f374d7abddc266ab3739e9 else 0xee8752faa7dcaed2f6b3a9bc42e22f147829ce1e717047821c13e4ef1dfa37bffe2d705b905c62e1771639f3ceadfc70af9d9d16e70712fa13c4ee2871aba35c5fe5c703f881cfbe2f71af973c2cd6269c76bbb79d4b6b7b6c1b6add6ecb365db2bdd5ec4b68fb34) else (if page < 33 then 0xfb47c7fe61f13f6ffaf3e1df2ef3b7cb7e01f35f317b4fd8becff68fb3be5ff26f9bfa7fe59ee4f307d5fe21e35ec8f51fa95d83edff85bba7d82e9a7587ac5dd2ec4757fa67e12f14779ba6fdb2ec37637b4fdcfea876c7ad5d6dede74e7ba3ddded2778bbb9daa else (if page < 34 then 0xf497c27c7df11f7d796bd21e5cf3cfac7d4dea1f91fa53dbdea4fb67a8be69ea8f327cafed3ebff6a7cffcbbf1bf48f93bc89f02f4afa7bda1ed9f9b7b4be07f0cf657c5fdedec7f8c7d7be15f33f31f8dbcd3f15f3f7a0bee1efbf737b1be1fe4af7a78efe71e99 else 0x3ee7e47f51fb6be55f31f2bf96feadf19f797ca7e03ecdf71fa97dbbf62f6c7b5fdadee5f8a7b07d85e52f83fd03d71ee0f947aebe11e9af507b73e41e93))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x5e15114506923200c10414a01f0a40050011280420c727f28a0b300704a07610f00601900d30102801c1970e40f006107b0eb06705c02b0d72df24b2e70bb1091580711731520231260f10ee0e62f50c20be10129220f0d90020740ab081024 else 0x8c0631340540481420ad8a407f14d09815006b0db01e0080fa10004106d0791400530c504f02010813a08f08307a1050ba12d08a8a805713f0f710210712f0b10b901708b00404608006e1bc24901406a0730252d80352372da03e03b0df14f) else (if page < 3 then 0xd60560e800308631011a0e207809d2e604b0680321320c901104e0920360ff0340550b41060220a008212502701b15412708414c1e401014105902106628902c10a8a62fe00f01a01213908503009e0ed1fc08706c0890430cc05f00e0b804d else (if page < 4 then 0x9f0d80b60450703130402f60a10a620013b0ea15503a04443907d0da1102e30960c302f15e1721590f905814b0330f606503d0520380930dd0620e70af31214e15b11d09a04c0a207c01807205105a03c00a01308806f12405d0d400000b015 else 0xcd09c1030e301609714330d0390090dc0cf2eb0e51463b50990e90c011e01d26b02e0ca049077)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x8d10dbcca213c622dc8d2b08caa70aca348c7440e34950dc6a34255146890000829930661b9c60a2450a4050ce29c55804b6423d5e9b48a084e3a60b262070168a46a515e01068c2 else 0x3bc69dccf0f984d6b7800ae340324b3426fb63138d8873992878b30ea5dbf1a3f364411a418fd881c8d32d32e32daf9527c34b75991a33ab900d15a0b2027b8d141f8f0428c8daf9) else (if page < 3 then 0x8d026351a0b17ca8818d3f634a817468ab1a6bc68f31a0146a351a8d3da34368d341eea57fa2d6d188d34a12758a3aa351a6dab6351a31c6a347f291750cc7442ed1a9e31290024f else 0x55c6a351a8d1bdc91a2cb82351a8d4681c218d035151a0f3ce10bd6c03218228b2e2351a20c69b50f393b40afe0d2fe34c38d46a351a8746a32848d409611a18c68d11a7482a3507)) else (if page < 6 then (if page < 5 then 0x2d46a351a7a1911d1a8d46a347d8d2c6351a2b468bd1a8d46a34334f83d46c58d46a351a8d419a71a8d2e6351a8d46a351a8d46a34ec1546a351a8d2502a652ba9cc0398b960106e else 0x8d46a351a8d46a351a8d46a351a0939a351a8d46a351a8d46a351a8d46a351a8d46a351a8d39e351a6a469ca148d469e4a08d0447c7420354ec9d710e2351a8d42c7b1a899e9346a) else (if page < 7 then 0x8d46a344d8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a11c6a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a34898d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a349c8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8d46a351a8d46a351a22c6a351a8d0ee351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a0346a351a8d46a351a8d46a351a8d46a34f5 else 0x1846a351a8d46a351a8d46a351a8d46a351a8d46a351a8246a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a0c468991a8d46a351a8d46a351a) else (if page < 11 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d01e351a8d46a351a8d0bd2d1a8d46a351a8d46a351a else 0x8d24a351a8d46a351a8d3e0171a8d46a351a8d46a351a86c6a351a0bad6351a75c6a351a0cc6a351a8d11234478d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a)) else (if page < 14 then (if page < 13 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a7d35a34ba8d46a251a8d46a351a8d46a351a8d4684d1a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a) else (if page < 15 then 0x8d46a351a8d46a351a8d46a151a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else (if page < 16 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d469df1a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a) else (if page < 20 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a)) else (if page < 23 then (if page < 22 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a) else (if page < 24 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else (if page < 25 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a) else (if page < 29 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a)) else (if page < 32 then (if page < 31 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a) else (if page < 33 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else (if page < 34 then 0x8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a else 0x2345c8d24e34788d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a8d46a351a))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4a00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520240045481a4052027a905380a404f4e037013801f380dc04e007a7017809c00f9c05e027003ee02f013801e9c052027003e7014809c00f4e02f014809f380bc052027bc052027003ee02f014809e8408202100cd08084032011c202100c804608084032011c202100e80660808403a0198403a019008e1010807c0330404201f00cc201f00c804632111f205901c80663009801c008003201600a00223009802c00e003201600a00223009802c00e004001900b00223009802c00e004001900a0022c80e4042019b202100c80579010806402b640ae01900bcb815c032017ae03700c805e5c032017003d700c805c00fb806402e007ae01f00c805f700f806402ff00c805c00f2a05500c805654032015002d500c805400bd00c805400b1002800c004001100700300111004800c004001100700300111004801400600110070030011100480140060020008803001122051010804644042011006c8808402200fa2021008803e780bc03e00f9e02f007801e3c09e011007cf017804401f3c03e011007cf008803c00f7804401e007f804401e007,0xdbb0d570cf30c8f0c600c310c020bd40ba50b770b4a0b1b0aed0abe0a900a630a360a0709d809aa097c094e092008f308c50897086a0854082607c2075e06fa06960668063a060d05df05b005820553052504f804ca049d04710442041303e503b9035502f1028d022901fa01cb019c016e0140011200e300b500870059002c0000) else (0x1a40b2049023e4812408e045ce04f023801eb813c08e007c7024811c00f9c092047003d7024811c00f3c092047003d7027812408f4508ae2815408a005ca0550228016a813408a005ca055026811714092045002e28154092045aa0490228017281540920459a049022801728134092045aa04d02481168212fa084a682119a08446800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407803801800830408203f01cc0810407e039bf03f80fc05ffc07e02f00fdf81fc07e037fe03f01b807ff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03bb903c80e4033720390148067c80e4052019b902080e40330407202900cf901c80dc033c80dc0520198203901b80666e12f9b8467b80dc04e0179784a65e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017803ff017809c01ff80bc05602794846652111,0xc310c030bd40ba60b780b490b1b0aed0abf0a910a7b0a4c0a1e09f009c2099309640936090808da08ac087e08680852083c082607c2075e06fa06cb069c066d063f061005e205b405860558052a04fc04ce04a004710442041403e503b70389035c032e0318030202d402be02a8024401e0017c011800b400860059002c00160000)) else (if page < 3 then (0x6102c815c033640ae05500cd5c29b5606b01d80bc05802b814802ddc0be05700bf702f815c08fdc0ae05300bf702b814c08f550a6d542835406a01d00b805802a81480895406a01700b005502901100295406a01d00b00550290110029d40aa04500af502a814c02b740aa05300af883440e2051e20610288047440e2051024f10288124023c40c2051024f10288134023c40c2051026f10288134093c40a204f008f1030814409f4409e049008f1028813c0934409e04d008f1028813c09b4f0a6d3c2934f0a0d3c2534f088d3819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460075f027812c01f7c09e04b023d342934d0a0d342534d08cd342234c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199605b027812f5813c09a04bb604f026812e92141a484be92129a4846692111a401a00b00500248118088008a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008a403200d00580280124088008c90348164093a40b2049022e481a4092047,0xcff0cd10ca30c8d0c290bfb0bcd0b9f0b710b5b0b450ae10a7d0a1909eb09bd098f09600932090308d508a70879084b081d07ef07c1079307650737070906f306dd06c706b1069b063705d3056f0541051304fd04e704d104bb04a5044103dd0379034a031c02ee02d802c202ac02960280021c01b8015400f0008c005d002f0000) else (0x3bc0e206f017f781c40de04fe206f02780bff81c40de02ffe071037813ff81c40de067f107481c40d30207903881a7c81a4092029e903881a4093c40d2049014f481e40e2069f207103480a7c81c40d2049e206903280a7881a40ca049f20710348197881a40ce029e20690338127c81c40d2067b08526c2141b084bec2129b08466c2111b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e104081840bbbe07f02f813ff817c09e01fdf03f817c0affc0be05700fef817c0ae04ffe05f02b813ff81840be01fdf030817c09ffc0c205f027ff030817c0af840be057027ee81f40ba04dfa05d0268077740fa05d02aee81740aa04dba0550268077e81740aa04dfa06102e8137081740aa04ddd02e816c0abf40ba05b02add02d815409bb207902c8067640b204900cf902c8124033b206102c8067c81840b2019c20590248067c81640aa019b20550248067081640aa019f205902b8066c815c092019,0xbda0bab0b7c0b4e0b200af20ac40a950a660a380a0909db09ac097e0950092208f408c60898086a083c0826081007fa07e407ce07b8075406f0068c062805f905ca059c056d053f051004e204b404850457042903fb03cc039e036f0340031202e402b602880259022b01fd01ce019f01710142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x17c07e02000fa07a03a01b00797c07e02000fa07a03601700797c07e02000fa0740360170079f40f607502eff03e81ec077fc0fa07b035ff03e81ec0e7790b8de42af790a6de4293790a0de426f79097de42537908cde42237807c02000f207603a01a00b17807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071e40ee07501cddc22b7607b01f80ee072033015806dee07f03b815ff81dc0ae037fe077033815fdc0f207701bf903b815c06ffc0f207701bff03c81dc0affc0f2077033dd422b7407a01f00ea0720320150069f40f2075032fd03c81d40e7710b0dc429f710a6dc4293710a0dc426f71097dc42537108cdc42230107882040e37004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206c0340140061e207102880c7c4102071028f881c40d2051f104081c40d3e20710368147c40e206d034f881c40de051f104081c40dfe207103781a7c40e206f036c081fc0e206f,0xca90c450be10b7d0b4f0b210af30ac50aaf0a990a830a6d0a570a410a2b0a1509ff09e90985092108bd085907f507c707b1074d071e06f006c2069306650637060905db05c505610533050504ef04d904c304ad04970481046b0455043f042903f90395033102cd0269020501d601a701780149011a00eb00bc008d005e002f0000) else (0x70828413a091c10508274123c20c1050827f8414209f048e0828413e091d705b825c10faa09d04a8217401600a00488238118088d0058024411c08c0440043401600a00488238118010d0058028012208c0440042c4142091008d0824411a011a1048823c023620a1048823f3c15e091047e7827c12208faf04f824411f9e091047821ebc12208f043cf824411e0878082040e20418103881840830104081e40e3020790388106040f2071030c081f40e20418103e81c40c30207d03c81c6040fe071020c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe14dbf8506fe137bf8466fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03eff03f81bc07ffc0ee05f01fff03b81bc07ffc0ee06f02fff81fc0f606ffe07b03780fff81ec0de05ffe07b03b80fefa179be85c6fa161be8556fa14dbe8526fa141be84a6fa111,0xb9f0b700b410b120ae30ab40a850a560a0009aa095408fe08cf08a008710842081307e407b507860757072806f806c90699066a063b060c05dd05ae057f0550052104f204dc04c604b0049a0484046e04580442042c03c803640300029c0238020901db01ad017f0150012200f400c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x2000c105e02e01600a00206082f4172041c105e82e4143820bf05081070417e0bd020e082fc17a0a1c105f82f4173fe0bf05b82bffc17e0bb05bff830417e03fff06082fc13ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057e082fc17603fff06082fc177820bf05d82bf0417e0bb05be002e416c0b40540260071f00c005c82d816809801c7c02e416c0b40540260071820b905480e7e41820b9054fc82e416e0a9c105c82dc073f20c105c82df041720b7054fc83dc1720b7c105f82e416fec0be05c02dc14c09601b7b02f816e0b2053025806dee0b905b829ef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbbc17e0af047df82bc14e08fef05782ac11fde0af055829fa01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a01700b00548290110028e905c82a4053720b7054829edc15e0a7013db82bc14e087a9053821c04f6e0a9053809edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053f08304142021e10508244043820a10488087841820a1048f0830414209d,0xe0a0db30d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709b1095b090508d608a708780849081a07eb07bc078d073706e106b2065c060605b0055a052b04fc04cd049e044803f2039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7a83541a60c5f107083440a3e20e10688247c41a20c9048f08344192091f10708344193e20e10688337c41a20cd064f8834419e091f1070834419fe20d10678327b81bc0d0067832818c04ede068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b7c19e0c7047f7837c19e0c7ef067832c11fbe0cf065823fbc1be0cf065f7833c1960c7ec06803341940c40460133b01b80d0066832811804cdd066831411bba0cd0658317ac1b60cb025ed833c19a0cbe806c03401920c60620223a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e90648224093d20d90648127a41920c5024f483641920c5e9064831c093d20c90638227a41b20c9063e4831c18a089c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d5062821408baa0cd06281172418a085022f2832418a085d5064831408baa0c90628217941aa0c9062e6832418a045cd064831410bca0cd06483175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02c0140040,0xe330e040dd50da60d770d480d190cea0cbb0c8c0c5d0c2e0bd80b820b2c0ad60aa70a780a490a1a09eb09bc0966091008e108b20883085407fe07a8075206fc06a60650062105f205c3059405650536050704d804a9047a044b041c03ed03be038f03600331030202d302a402750246021701e801b9018a015b010400ae00570000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3e41e20e9073c001c20de06e03601a00a08003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841b20d1050f08374142061e106e83440c3c20dd06c8187841ba0d9050c041c20dd06cf0837c142061e106f83440c3c20df06c8287841be0dd030f0837c1ba0a18083841be0dde106f83741b3fe0e106f817ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d702ff0837c1ae09fff070837c1afc20df06b833f841be0db02fff83841be0dbe106f836c19fc20df06d835ff01ba0da06a033013805ce106e82740bbfa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41c20dd06df083741b60cde106e836c1abf00d906b035019009802c7c8364192059f907083640b3c20d90648167e41c20d9064fc83641aa0c9f907083641abc20d906a8327e41b20d7064fc83841b20d7e106c835c193c20d906b8357841be0d906bfe83d41ba0d5e106e83641abe80dc06c03541a409402a7a83741aa0c5,0xd260cf70ca00c490bf30b9c0b450aee0abf0a900a610a320a0309d309a409750946091708e808b80889085a082b07fc07cd079e076f0740071106e206b306840655062605d005a105720543051404e504b604870458042903fa03cb039c036d031702e802b9028a025b022c01fd01ce019f01700141011200e300b40085002f0000) else (0x7f83f41f60f38003e41ec0f407403600f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41b20b9f907a8364173f20f507482e7fc1ee0b703bff83dc1ae0b7ff07b839c0effe0f707982dfe41ee0d703bfc83dc1ae0b7f907b839c0eff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839fe41ee0f306bfc03d41e40e406a02d00e9fa0f50728357e41ea0d503afc83d41ca0d5fd07c83d41abfa0f907a8397f41ea0f306afc83d41e60d5fd07c83d41e70007883b81d80e806802c2000f107603a01a00b00387883a41a20718083c41d2071f107683440e3e20ed07481c7c41de0d1038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833ffc1e20ef073f883bc1d60aff107783ac19ffe0f107783afe01e00e90730390150068e906482a40d3f20e906481a7e41d20c9054f883a4152069f107483240d3e20e906482a7e41e20e9034fc83c41d20a9f907883a4193d20e506482a7c41d20e5054f883a41ca0c9f907883a41cbd20e706482a7c41d20e7054f883a41ce0c9,0xcd70ca80c510bfa0ba30b740b450b160ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e208b3085d082e07ff07d007a107720743071406e5068e0637060805d805a9057a054b051c04ed04be048f04600431040203d303a40375034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0xf483a3c2060ef817bba0dcec8363ae0d6ea8153a60d2e883439e0cee6833392048e3811b8a044e083037e0bedc80e36e036da82d35e0aed482a342020cc82632e016ca825322010c7823b120888083841820818083c41c20c18083e41c20818083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20e18083f41f20f18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20e18083fc1f20f18083fc1fa0e18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0ef06f82fffc1ee0ef06fff83ec1be0bfff07d83bc0fffe0fb077837ffc1f60f705fff83ec1ee0ef8003f41f40f407602f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83ec1ea0ddfe07d83c81d40da05d01ebfc1f60bb03dff83f41f60eb,0xa7c0a660a500a3a0a240a0e09f809e209cc09b609a0098a0974095e09480932091c090608f008da08c408ae08980882086c08560840082a081407e407b407840754072406f406c4069406640634060405d405a405740544051404e4048d043603df03880331030202d302a402750246021701e80191013a00e300b4005e002f0000) else (0x3c41c20b7038818406fe20c905b81c4092037f106082dc0e204101bff83c415e07f03880bfc41820af038810405ffe0f105481fc0e2029fd07882a40fa071014fc83c415207903880a7dc1e20a903b81c4053ea0f105481d40e2029f107082a40e2061014f8837c15207102f80a7c41920a903881240539a0c90548134092029f106382a40e2047014f8830415207102080a7c416e0a903880dc053e20c905381c4092027f1060829c0e2041013f883341420710268087c41920a10388124043e20c904b81c4092017f1054825c0e202900be482a412e049014805ffc1e209103f81c4023fa0f104881f40e2011f107082440e2061008f8837c12207102f8047c41ba0910388174023e20cf04881c409e011f106682440e204d008f8832c1220710258047c41920910388124023c20c90488184092011df06482440be049008e6832412204d02480472c1920910258124023e20c704881c408e011f106282440e2045008f883041220710208047c417e09103880fc023c20bf048818407e011f105782440e202f008fc82a41220790148047dc15209103b80a4023e20a904881c4052011e105482440c2029008ef82a412205f01480477415209102e80a40239a0a90488134052011c90548244092029008e382a41220470148046fc15209101f80a40236e0a904880dc052011f105382440e2027008c02100ff81fbfa0fcfd83ebf2078fb83dbea074f883c3de06e,0x1076102d0fe40f9b0f520f090ec00e770e2e0de50d9c0d530d0a0cc10c780c2f0be60b9d0b540b0b0ac20a790a3009e7099e0955090c08c3087a083107e8079f0756070d06c4067b063205e905a00557050e04c5047c043303ea03a10358030f02c6027d023401eb01a20159011000c700b0009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x1100680163809c00f1c02e0079c02e0078e00f003ce00f003dc01e0078a015002d401a00585002f002f02377eee36dec4358ff02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a5a010c069800b402000d2d816803601a5a02b806802eb405400d0051680a301a5a00d00476809801a0062d0126034b404580d2d006800bff07c83c40fe079038ff83c41c207f0388187dc1e20e103b81c40c3ea0f107081d40e2061f106a833c0e2055027ff83c419a07f0388137c41c20cd038818409bf20f106581e40e204bfb07883240f6071024fa83c41920750388127c41be0c9038817c093e20dd06481c40ba049f106a83240e2055024f8833c1920710278127c419a0c90388134093e20cd06381c409a047f107083140e2061022ff83c418207f0388107f41e20c103e81c4083f20f106081e40e2041f707883040ee071020f8837418207102e8107c41aa0c10388154083e20cd06081c409a041f106483040e2049020fe83c417e07d03880ffc41c20bf038818407fe20cd05f81c409a03f,0xd390d1a0cf90cd80cb80c970c770c580c370c180c030bf30bdb0bc30bab0b7c0b4d0b1e0aef0ac00a910a620a330a0409d509b3099109620933090408d508b3089108620840081e07fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xc504a82171411a085c504482169411208595044821634112085c20510248114086042438217d81dc0e7dc0ea073e206d026fd03881b7e81b40d7bc0d604bf606f035f503281179c0cfca065f605b025fb02d814ef816c097740b604bfa03d00efd02080f6080f403bf407a03b8203d01dfb01d80aff01d80af880c4023c408203182031008f101880a710148047880c405f880bc0230406202fed036de80f6c4063b407be8037680965006fa025da02bac01be80aeb012d580af580bc057d80bc0574a025ca029012d2025002fe01f00bc201d00aed816eec0773e01f8d006cd00e80366803400b3402200d,0x75c073a071806f606d406b2069006470632061105f005cf05ae058d056c054b052a0515050004df04be049d047c045b043a041903f803d703b60396037503540333031202f202d102b10290027b02660251023d022a0216020301f001dc01c901b601a3018e016d014d0138011700f700d700b700a2008d00780063004200210000)) else (if page < 15 then (0xf3075f9839fac1cbf60db065fd837c1b7be0db065ef836c1a7ba0db065fe830417b820bd04efe82f4177820bd05dfd82fc177e20b1048f88304163820b1048f882c4153620a9048f882c415f620af048f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ed058d88236f4163da0abab046de82aeac14b620abeb05782aeec15e0abe50548296a414a085df05f827f7c13e08fbf04f823e7c12e08fbf050827e8413e08fdd04e82576817409e04e0248115b609fbb04fed8276ec13b3e09dcd04e82373411a085cd04882367412208d9104682171c14e087c704b821f1c11e087a7047821e5c11e087a7044821f1414a085,0x7b0079b07860771074f072d070b06e906c706a506830661063f061d05fb05d905b7059505730551052f04e604d104bc04a70492047d04680453043e0429041403ff03ea03d503c0039e037c035a0338031602f402d202b0028e026c024a020101ec01d701c201ad0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x5f01f808003e81e80d805501e4001fe0e106c035c1a00a00304001c20de06c0334140060ec06e033c19a0c40460133b01b80cd065032411804cb003800c205c02b81540a004f0106c03401920c604401c40d2029c906102881240910450227401600a504882381100108003c41dc0e806801c3081520a20490244114089be03f010007f03e81bc0d805c01f80f2980c906282140d805c02a814009a00cff07c83dc16805601a7e83e41ea0ea07303081450007f83e41dc0e706f02f80fd6104801400600200088030011e40f107783901840af0517e83ec1d609e04e0248115dc0be057829811c02ed0050024411c0880087f83ec1d609e04e0248115fe0f907b03c41bc0be03f01bee008003881b80d80680278134061fc0f804001fc0f207603701a00bc05801f00e2c00e004001840aa05002680800337107f02000fe07a03b01b807dfe0fd07d82781380920455f81fc08003f81d80e205e02780faf81600af05502980fe071037c001820bc05782800fe03f01bfe83841ba0ba04f024811500070836c1b00d00500182800c003f81f408203e0180082000f1074038419a0b003877036817c0b0057829813c09c04900ba500a803400e00520260045e01f008003f81e40e806801c00df701a00cd0650310099f60f3059fb83cc1a7f60f7079fb83d41e7fa0ed066f883b419bfa0f1076f883b41cbda0eb066fe83b41d7e20ed075fd83ac157de0eb055f783ac197f60ef075f3831c14fee0e7053fb839c18fde0e7053f7839c18fee0ef073f4839c18fea0e5052fa839418be40ea07303901840a2,0x121f11bb1157110010aa10540fe30f800f2a0ed40e8a0e340db60d380cef0c990c350bd10b7b0b250adc0a930a3d09da096908d2086107fd07a7073606d3066f061905c2055e0507048a043303c2037903570335031302f102cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000) else (0xe806c03401920c40438122000ff06082f015e0a00207c83841b80d00648304140060f907083041780a90500103fc1f20e106e03601a00cf0307f83e41c20d806b831812c056ff07c83781b00d706302580add00af05482901100870147c83c41aa0cd0648220091e20c905002441180880087e030010007d03a01b00b804101e00e0060020a0030010004101e00e0032011d60689bc03e010007f03c81a00ae03800cde01f008003c81d80d005701c0067fc1c20dc06c03401400608003c41d00d005e81c30013008002c0104078038018008003201400450413005801c008003201400453418008002080f00700300107f83e41c20dc06b82800c10007c83d81d00d805b82a40f1f20f107083701b00a00488182800c0040010407c03c0180067a01700b705782a4148028a683200b00500248118088008e106682f014009d04a7883341600a0048823010e010d0058028012208c04380428008002080f807803001480800337c07c83d41aa08003e81b00b803cff07b83a81c80d7061028b841aa0bc050027410b2805400e006e03001780a4048008f907883041780b80500102f00f804001e40ec07402a8104033d00b80548298110028f107403601aa0cd06482200914806401e40d00570278124032011a603300d805c02681240880118003f41c20d80668324140060ff070837c17409c049022a000fd07b83cc15607ce806102e015e0a905102481140880147402e01600a9052021c051a00cf05782441180880086483081520a204902281130007e83e81c20cd05e01f3841820be05e02e01600408003f41f40f406e01f3fc1fa0fb07082841240910456b03200f205900cf0030010006102e01600a004101e00e0060020a0030010004101f00e0041f20f106082f81520a002063029812c08e044021fe01e008003c81d80e807103601a00a00380187883841400910460220021fe0f907a03c41d00b805b81e2000ff06082f01700af02052019006802b81400920440047083741aa0ba04f02481157c07e02000fa07a03a0173f41f609e04e024811407b,0x17b0175a170316a0164a15e71584152114cb1475141f13881324130c129b122a11d4118a10f3108f102b0fd50f710f0e0eaa0e540df00da70d440cee0c7d0c0c0bb60b6d0afc0aa60a3509ec0989091808b4085007fa07b0073306dd0687063105da0584053a04d7049b040403ad0357030e0277022101be0167010300ad00560000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x3b41a00a00488220021e40f107503a41920c20517e83ec1cc0e4061028813c09c049022bbc1d80bc05802bc14808f046500180080036810407c0380184001fa0ef07603981c80dc06102f014407c8003f41f40ec06a82f00f9d00d5068032418c0880247f83f41e20d505e027813809204501f3fc1fa0f407882f013c09c04902280f9c20df05a015809c0348003e01820bc05a02c01500a004c01000714503901a80cc064021008a2a07203501980c80420115c41cc07603701a00ce0460135841c807403601a00ca0440125040d803c01800a804800cb881b007803001500900194d043011804c016007002000f11043011804c016007002000f4f043011804c016007002000f41043011804c016007002000f79043011804c016007002000f29043011804c016007002000f19043011804c016007002000f71043011804c016007002000f110420110048014006002000b190420110048014006002000b740b4e0a20115540450210014004aa808a043002800d980c6e0ba01d63630682d0069a28cc20c202168832f8308085bb8d8a0da02d6da359eb2345e5e31be0c2e8e0024010006d02801040700200088022000f907403841aa0b803c01d7401840a9051028013a0910085f81fc08003f81e80dc05e01bc6013005702480e006e01900a00225c0ae03700dc06002f015003b841b80d806b833c19a0a00306082f01700b005002040fa071c105f82d006c0340174001fe0e106e033c19a0a00307f83b81c20cf066831811c04ef807403001680b0054829013008801c00a2900c803401600aa050024804400b4c06601f40b60500278134089fe0f607083601ae0c604b015b9604f026c6013005802b80e0040019008801fa01700a90468220051f20e806b834019e0c90440122000ff07883b01d00d006782c2e00f107782000e206c0340140061d00d806b833c19a0c90620123a01b00d7068033c1920c40247c83a01820b0054829010e028,0x1652160915b3153614d3146f13e4138d133712ba123d11f41169111210bb10570ff30f9c0f450ee10e7d0e190db50d510ced0c890c250bc10b5d0b2b0aec0aad0a7b0a490a1709e509b3099b0983096b095308d60872080f07ab073a06d60673061005c7056305000476040503a1033e031b02aa026101fe019a012900c600630000) else (0x17e07f02000fe06e02f015c0820379402a00d003d01c00a4011e20d5066832411807d0308176f00f804001e40e805702a80e006ffa0f107403841a00b00386202a412808c0440216c20fc04001f40e806c02e00f3fc1e20ec068033c1820b00384001fe0c105e02c014003f010c001c20de06c03541a00ba04f0248114060bc03e010007903a01a00ae038d706482dc14c08e044021ffc1e20ec07083401600af0387f02d015c04101f80d2980cc036017009e04d0220032000ff06d03041780b0050027012408a0207f83681820bf04e0248115b40c105f82bc1380920457f03bc18008003f81d80bc04101c00bc0410007f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d706a034c1a00cc06583281900c70620065d00d806683241840b0051024812208a0440120021f00c004001e40e806802c010407803801800830015c080037010407c03801800bc04c0200076802f41400910440042f00f804001fc0f207402b8154071de0ec07582f01600a40467c83c81e20ea07483081450007e83e41d80d505f82f013c09c04902280f94e06701b80bc04f026811801d4c0a0033018008002e014009a04402080e00416007001840ae0550278134041e20cf05802bc1540a604880bb4017a0b0048823811001094830010004101e00e0060020fa07703b01d60ca05567832414c096048822010fdc0be05b82bc1220870176802c01560910470220021d00d806783241220880438123f41e20c105c02c0140040b805802a414c08804280a33c1920c205802881400920488228110010fd07a03c41ca0c9042ff83f41f60f107783901840a2bf04001fc0f907a03a01b008003f81b80bc04101bff83f41f60e60720308145d00d806a83401920c205102801240910450220090010d006382801220880438042000f107603a01920910387f83e41ee0ea07203081457907f02000fe07a03b017807dec0ee074039c18c0a6c40520250118088042ff83c81e20ef0720308145700b705802a414808804380a3d41a80cc0628308108055026fa839412808c0440217e01800b905a02bc14e08701c7f82c015e0aa053023805dfa0f507503981aa0c20517f83e81780bb05b82a8067fe0fd07a03b01b80bc03e6602b80d805c028013408803e01e80c005e02600769c05e029,0x1add1a6c1a1519b2194118eb18a2183e17db177716ec1688163215cf158615221497144113eb1361116910c5102e0f970f4e0edd0e870e310d990d350c9d0c390bd60b800b1c0ad30a7d0a2709d1096e091808c2083807ef078c06e7069105e0058a053304dd0479043003e70391032e02cb0282021f01c90173011d00c700230000)) else (if page < 20 then (0x3f01f008003e81e80f207603a01b00b003c01c7b03781ae0d506302580ade20c906102e01520a40510248114028f807802000f207603881b00d005802800e0061fa0f106082f8140040fd06e833417409e049022a000ff06082e016e0a00204b815c07f03880ec06002f0136783341600a0048822010fc20d006082441180880087083341820a004e8253fc1fa0ee070833c16e09e04e024811407ee0607d03c81d40d4066d006102bc1440a004902441140880086802c014009104402140217008003c41dc0ec06802c010006e03601400610006082f81700a002070833c15e0a00488230021fe0fd07c83d81d00d806a81e3f41f20f4076037018207c9702b80e204f01f00c005e02a008e802bc140091046022010fb00d0064831011007103480a6bf82d00695502900c804501a00b0050027813409200a00453019807d036016c0a004f02680326c0b603f815c07c03801b8098033fe0f6078838419e0be03f4001fa0fa07a03841b20a103e4001fa0f9070835415607caa814806402280d0058028013c09a0490088028011cc0b605a02b814e08601a5b02a00ec03e01c00dc060029013009002c008e106682c01400910440042aa04a015008a03400e005e0290050022000ff07b03b81b60be03f78833c15e0a00488230021f20c906102f41700a90510248114028c805402601200890044001c20de06a8340140060aa811004802280a004f018008002200a0047083241600a00488238118088b082a013005801c00c00520240100064010007b805802a414808f04380a3f81e00ef075031c0dc04faa808a0148064014009d00580244118088017803c00fde0b6053828811e0860136a832414808c044021402bfe0fd07b03b81bc0be03f70303901a80cc0648802400a002000880380112e05f82b80dc03701800bc05200ef305f02e016e0a604b00da000e106f03601a002100c80465c0ae03700f806002f0070037fc1e20c105e02e016e0b00207f83e41e20e806c02e016e078c906282d009a04501a4001e20ee07583a0160070f707a03cc1b80d806a82500a9e20cd0500244110010e807203501a00cc0648308144092047822811008402a8134091e40f107683981840a2,0x192a1893183d17c0172916e0168a163315cf1579152314da14501404138713311299124f11f91196114010cf107910160ff10f570ee60e750e1f0dbb0d640cbd0c670bd00b7a0afa0aa30a4d09d00987093008a3084007a8075206fc06b0064d05f705a1054b050c04b5044403ee038a032602c30260021701c0015d011400490000) else (0x3f41f20ec06e035418207ce806c03401920b0054824411008702400a00210007e83e41c20d505f02c015e0a604701f005d7007802000e206c028013c05f0007e83e81f20e106a81f2b80e205002780f806002f013008002200c0047c83781ae0d506302dc12c056e8070836019e0c9044021c0910007c83d01d00d805b81e3c41d00d806a83341920870247e83e41d00d806a8304170078bc03e0100079034015c09203801bd0018008002080e004a019008d402100d004401c00c0052014006002000bc20d5066832416204cb803c00f20710268124082030c0054024010006802801040700300148080022008e106f833c17409c049022a800c003e81840820380180083f41f20e106a8340140060fd07c830417c0b80580283601aa0cd06483181220880247f83f41f20e806c035c1aa0789402a00d003701800a4048008f907b03d01d00d806081e2200e106082840a001100700234019a0b0050024410e0109b02d80f205701f00e006e02600ccb815c07f02780dc06002f013003ba01c20d706803241100870247083341600a00488238111c00c003e81840b005502801040700300104b815c06e01f00c005e017003c6013005502480e0040019002c6013005801c0080032016002df02c015e0aa053024410e02e8802400c204d0180080022008a001fc0fa04101c00dc060020a003000fa07902080c00400198c02600aa038010006402c008de068033c1940c9047021c09d4806401a00aa0500248118011fe0fb07a83981c80c205102781380920454b81700b705802b81520a404401b807c03001780a001dfe0fa07603ac1b60cf0557703781a00cf064823810e04ea703380dc05e02b814009e04900750018008003e81040700300104001fa0fa076037008203da003000fa07902080e0060020f907a83a81cc0d5061028bfc1f20e807083601700b703c7702f817a0af04700baf00f804001f40f207602b81540714c07803300fa06102681100235502200ae04f024011e08a01800bc0400110050022800c004001fc0820370148083b81da0be057823805d4006002000fe04101c00dc041d00d806a83341920910440123a01840a9053029014409204882280511804c016008203800c8058022008ee05f02c015e0a9048821c05d9e0cd06102a41440a00490244114087,0x1a5a1a04196d18d51871181a1783172016bd1666160315a0152f14cb144113f8139412f0129a123611e0118a112710c41060100a0fa60f500edf0e6e0e0b0db50d2b0cc70c630bff0b9c0b380ad40a700a0c09a9094508bb080907b3075006df067b062405c0056a050704be044d03e9034202de0295023101ce015100e0007d0000))) else (if page < 23 then (if page < 22 then (0xff07c83a01c20d805b82a40f140060020008203701780800332805401c409203801800a40480198003fc1f40f6077038415e09c04902280fd0007f83f41d80df06e02fc17807cff07c83a01b00c105c02dc0f14006001f40e204101f00e00617007801fc0f207103601a006002fff07e83b81c20cf05b827012409104782280fd2907c02000f20760340160071fe0f1070836019e0a00305c01e008003881a009a030008d301980c503e81c40aa05002680338181fc0fa07b03301930010007103701a009a04101f00e0060019008e002000e206e03601a00a004101f00e0060020b802000fe07103601a00a004f01877033c17c0af053021c05d7106401a00b00500248118011500a7051021c052027b803c010007f03881b00a0030017f883a01c20c906082e01600a00380103f41c20c105c02c0140040c705b02b814e0a20134001fa0f107603a41aa0c906102f014409e04e024811407cec070835419a0910428132000f107703a01a00cd0584001fa0f406e02c40f97007801f40e206803080c0023f00c004001fc0f206802c010406e020b802000e206e034014009a030d005782441180880438042e00f004001c40d006102680c3fc1fa0e106f82f41380920456683241600a004882200214005f82dc15e08002080f0070030f907883b81d00e10678237e41e20b705802a414c0a40447e83841a00cd062023009950084034015409a03801800a403200c00400163009803c815c07003700c80500111006802c014008c0440140060020008803001110048018409a04101800440115502820a804501a00a0038014808002200c0055c41800a804001a008203801800a4040008aa812805402280d004101800a40480190057e83e41c20cd06482800c10006082f815e0a6050023808002ee8070836019a0c904402140919a0c906102a4144094049022810b5502500a804501a007003701800a40140088802400e204d0100044011c20cd05802801220870084a410804d0248090028008002c001f20e806c035c1820b703c6002a00fa07102481040700290120080011e40f1077839019e0878003e41d00d806b82e016e0788c02600ae0380100064028008b003800fa07103081540a002000cd3019807d03881540a004d0220032220c50420154048019006002000b3008402c0110070024010006402800c0040017e41e20e10648318110048,0x1b281ac51a6119f0196518f41891182d17bc172516c1166b16071596154a14b3141c13ab135512f112a8123711ba1164111b105c10060faf0f650f010e840e200dca0d660d030cad0c3c0be60b830b2d0a960a25098d0929088f08040777072106b0064d05dd055004f904a3043f03db0351030802a4024001cf015e00ed00560000) else (0x14c06601c40b805502681240239009003401600aa05002480c0040011002c001fe0f607702f80fc06102fe402180d0058028012408c02f0130058022008003e402180d0058028012408c02600b00380100078003f41e20e106c03341400608003f41e20e106f0334140060a482000e206e03601a00a00309703c41de0ae03f810406002f015009b9c1920b805b82a4110028ec070836c19e0cd0460133dc16e07903be002b810007f0388104070030017809804000ea6032418a08503881700aa04d008df01f808003e81d00d805c015dc01e007d03c81c40d00500187703781ba0db068033c18c04eff06f81840bff00c004001f40f206802a810406002000cf8030015c08003f81c40a00410178098041fc0fa07b03301900ba04d021008803c00ae106f835c17409c049022b2012006802c01340920300100044010005f806402000f207603401600ae05002480e0010007a603300fa07102a814009a00c002d7e2aa824a2a05a01d007803800ae406a03301900b404201d008803c01c0057f03e81ec0cc064021008803c01c00545012805401a007002a004ec06e034019a0890428132f814c07e033010007d036016c0a004d01e0033fc1c20d806a83341920a003055409402a011406801c00dc060029008802bf01f00dd04001f40f206c034015409204101c4a015006802480e0060029002d5409402a011406802480e006e030014802a980cc036014009a0440108076000fd07c835419a0bc03e7f83e41820b805782800819e0cd0580244118088008003ffc1820bc05c02c0140040ec07582f01760b00520232980cc03e815409a049008c001f00f107483241820bc05a02c014009802000e3681820bd04f02481159009003401600aa04d02480c00400110046f83681820bd049023c1150007083701b00d7068033c0c14004001b408203e01c00c0041d80e106a83341920910264001c20de06c035c1aa0d0063031412c06002b4641800a804001a008203801480640230007e83d01d80e105f82f013c09204501f3f41c20d806a83401820a00307e83841b00cd0648304140060ff07083041780af0500103e01e008003f81f40f2071034015c0aa030017dc010007103701a009a030008dc010007f03881b00d606802681240614806401a00b00550268124022008ff07883841bc0d806482800c10007903c41dc0e807303401840b00517c0320100079034015c0a004f02480e006e008,0x1bb91b551acb1a6719c3192c18c8186418001782172c16d616a71610159f153b14d71474144513bb133112a8125211c8112410b3108e10440fbb0f3f0ee80e920dfa0d970d0a0c730c0f0b820b1e0ac70a710a0e09b80962090b0866081d0793073d06d90675061f05870509047e041b03b8036202cb026701e90178011500970000)) else (if page < 24 then (0x1dc0b405802a814c08e01a00bbb01b80d005a02300aa04c02280d000bc20dc06c034019e0cd06383101400600267603701a00c405a02300980348003b01d40c105e02e01600a7052028011808abc82000fe07d03881a00a0030017d301d80dc068033418808c03e81b00aa0500248046e208402200900280110040017e01900b403881a4069d80ea07083041780b8058029c14808c0450102980dd06601b00aa0500268017f817e0ba05b02b813d7e0b605701fc07ffe0fd07603981c80dc06103041780a203e6802d01600a00440214068010fd07d03e41e80ec06082f00f9fe0fd06082e016e0b00507483641920a404a0230110085fd07c83b01cc0dc061030414409e04e024811407c8003fc1f20e607203781840be057828813c09c04902280fd7c07e02000fe07d03601980c805c02100f004401e00e002a900c805a01a00b005502800d0022005b404302100697007801fc0f207103601a005f820bc05c02d01600a003f0100069f60ae055822af20fc06402000fe07d03a01a00b805802a814009202200f0070014008bf83e010007903b01d00b0038ae04f024011e08a04300bc00fe20ee070837819e0c6047013ae008003f81f40e206802800c005f7c07083741aa08003e81d00d803c9702b80dc03e01800bc04c00dbc03e0100079034015c06e019c105e02e01600a004081e40e3fe0f907403601ae0c105c01e29a0fc04001f40f406c02a80f2ec16e0b0057823810e02eaa814d06402280d0058028013c09a0490050023f41d80d0067833417409e04e024811808a02678833c1840a2050024812208a0440043c41c20a00488238110010ff07b83c41d40e906102dc1520a2f106682c012208e0440043341920b00488238110010b882b80dc03e01800bc04c00ee106682a41400910440042000f107083601ae0cf0500182a814806a03200be05c02c015c0aa0500248110028008f807002040e2041bc03e010007903981600aa03801bea03300d805b02c015c0aa050026811002800cbf03f810007f03b01c40ae04f01f53019806c02d815409a049008e7027812008f043013c023fc0fa07b03501980c8042011007002200f0050013fc1f20e807083601700ae05382180f0026ff07c83841b80d806783340c1fe0f107083701b00d70680182e00f004001c40d804f0178047fc1fa0e6072038419a0c205e02880f90007883b01d00e106782be000f207883b01d00e4068030815e0a2a082000e206e03601a00a0030,0x1c291bc61b491abf1a5c19c4195318ae184a1801176a170616bd168115f71594153114db147813d41315125611d811a9114510d510a60fc00f5c0ef90e960e250db40d500cec0c890c260bc20b6c0ad20a3b09be096808f808a2084c07e80792072e067c064005cf053804c70463040d036a02e0027d021a01b6013900e200640000) else (if page < 25 then (0x55407c032011408003c81d80d005702a814009203800880280119e0cd0578280122088ce05a012408e034003df01f80b403c815409a04101a5e01f007f03e81e40e806801c00dff81ec0de06c031816809603c81dc069e20e10688138099e20e106c03541680a90440218090034f207883901840b705802bc1540a605101fc08203ff107083601aa0c9054822010a04888821808c037014806401c008003ef83701b60d806a8310128054ef06702400bc050027813408c02f0088030011fa0f107083601aa0d00500182d010e0340027c0320100079034015c09a04901c00dc022005f1070835419a0c40488132900c803c81a00a004902200a40337007c838419a0a904001f40e206802800c3f81f80c004081c6000f107703a01c20cd0586702c01540a604701fc0e206f8003841aa0b404f027012408a03f01f00f0034fc066030016809004001c408203801a00c00400110047f03f01ac0ce06002d8168080038810407c03801a00c2d816809204300d0052027fd07c83a01c20d806a82e00f10007e83d01d80dc05281f2fc0fe06b033816c0b404001c4082034be05a02c01540a604700d005dfe0e106c03541820b8058028012408a0300103841be0ba05a027012408a02b00d2e00f004001c40d004d02480c2d010e029012c001e20e106482f4152070fd07c83b01c20d506081f220090028013c05e0110060023f019008003e81d00d005802a813409203c00880232012006802c015409a049018004401c008f107082d014008804300d0021980c805a01f40d005802a80d0022008ae04802000e206c034014009e03e01780440110007883b01d00b005701fc0de02faa811004802280a002f010004401400880030417e0bc05c027808003fd405a01f40f2075d005c02bc1520a0048822010e028ce05701fc0e206fcc04801f40d8061028013408803001000440118d41b40c205d01fc0fa07b03301900858d42f80fc06d030817408003f81f40e806c033019008403cfc07c03841b00d506082e01600a00490228102071a603300d805c027813409200c002dc413805c01e0074032014008dd00510278138022b4c09c00e5d0051027804401ec680b401a4001fe0e106c03541820bf050027012408a030554088024011405001800bc040019008e401a00b005002681240480140040017f81820b8058021c1020710308102d01600a0048822010e04e02600d3f81f40f60660320108082022010807803200a,0x1bf71b291ae01a971a3319c219451909188c17e81778170716a4160d15aa157b14e4148e141d1392135612ff129c1204115310a2104c0fe90f920f140eb10e1a0daa0d460d170cc00c6a0c060b620ad80a7509f8096108f00870080c07d007600724068d060d054c04a8043703d30394036f0330030b027301f30176010600960000) else (0x7f83f41f20f407402e016e078fe06702d00c205f01a6702d00fe06102f80d3b817a0b0057829811c02e8003fc1f40f604f823c0fdfc0b405701c40de034fd07602ec1600af0520233901680a8052821330138090046821284122061010f803a40d2029a104881040435500140060027782fc15608afe07b81e40efe00e903c81a7e41ea07d03af883bc0df5f8120010e806102e016e0b0054824811408801453019806c030816c09e04d0065801c007d03881840bc04d0106a83341520940440214009fe0f107603a01c20af0384001e20ee07603841920a9f1070828012208e0460223b019e0cd065032410a04ce1067830412208e0460042880c4032015009004500251018806402a013008a004f907883941aa0c40527e838414009d04a0233a81b40ce0658308095cc0d6067031c10c046e6067032018e0860237303581900c7043011b9816c0a8053821804dc80d40660314108044ce057027811e0860076b0278130097043005b5016809804a8210029f00c005c82d0150098e106483041680920440214068010fc07802000fa07403881a00aa04d01e00c0023f00f003e81e40e206802c01540a003801857e070832418209204602200217003f81f40e205002781240530007883b01d60e8070833c16148067032016808503401540a004901a00a4015dc0da05d82dc1600af05302781380920177e02d00f207502ac001c20d806802800ba055026c001fa0f806e03501680a905281f00f3fe0fd07a03c41cc0c2054829414407cfd07a03b01cc0e407083081780a204f027012408a03e7f83f41e80e105d027813809204501f2e208402a8134052014006002000bfc0df06d035819c09ee906482a4108080038815409a02400a0044010005e606b033818e0c205a02180699c0cc03881440231006703301680ae04902400a00340148046820fc04001f40e806c02a8134079f80c804001f40f405802a813409204602200f0022008,0x163315d01587153e14e81491144813f213b6137a134b131c12ed12bb128c125d122e11ff11dd11b8113b10d71073101d0fc70f700f1a0ec40e6e0e170dc00d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a5409e4094d08c3085d07f9079506fd0673063705d3055504d8042703aa033902f0024c01e901ad012200b10000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x1fe0fd07c83981b80c205e02880f90007e83b01cc0e406e03081780a204f027012408a03e554064024011406802c013c09a049018004401c00abf03f81de0e106f833c16808003c81b807c034a004b81800b4057020008203801b80d0060011003dc01e20e106c02d014008003e81c40d006002800d006002ff107702f815e0a9048821c0e2011f105a02a412208702080fc06e034e106e83541980c005a01c409a049022010407c03801a0047841b00d506683241680a003f01800699c0b40388144068011f505a01e40ea034c005a02b8120080038813c08203801b80d004140060020008203b01c00dc061fe0e106e02d014a09e04e01f0069f20e607203841aa0c205a028813c09c04902280f8034ce05a01fc0e206f01a57e2aa05202200c804802280d004f0258124088030006002be41e20b80548290110028bf03841be0cf05b02d010007903880f806802fbc03e00fe07903881a00aa03801bd7e07883841840a905102481140850108042f00f803e81e40e206802a812407190079034014009204601b809803200e004001ebf044012005002780bc010005afc0f106782bc1100850084001fe0fa07c83b81c20d703f4a015e0a704380e00600290120023e41d00e106483181220880247802b815007103701b00d005001800bc0520260070023e41b00d006483101840b005702a414e0a2049022811002801368024411c088030808403350098034016009203801800a404001900a002000b0007f83f41f20e606a83241840b0057829814408e03e00bb841b60d0067833418804cbc82600b00380100064028008aa80f8054022810007903a012405e02900c802801155025208a042015408802900c8044014008aa802700780280093008402c011007002400c805802800c0040017841ae0cf0648310152048e106782bc1400910460222000fd07d03e41cc0c2051028413a07cfe07d03d81980c8042011008403201100546013005801b80800320140047c83c81e20ee07403981c20d006102a41450007903c41dc0e807303401840a90516c03401920c4044013c08e007e805802a411e08d044021c05111027812406e02f00c804400ffe0ee070834019e0c9047021c09d4006001f40f204100c8047c41de0cf06102d81520a70510278138092045001fb01c20cf06682bc15609e04e024811404cf106483081700b705802a414409204500a2aa04a015008a038812407003701800a401555015008502b813c08c03801b80a404801100500225c12805701b80d003701800bc05200e0044a4108055026809003200c0040017a4192069014c001fa0eb06e03341920bc04601f00997009702b810007103701a00a0030017809801dfa0f106082e01520a003880a6000ff07e83d81dc0be04e023c10a07e,0x1f8d1f1d1e6b1dc41d2c1c871bc81b581ae81a2a19ad196419281891182d17bd170c16c3160215ac151414a3141613a5130e12a8124f11eb117a111710660f9b0f450ea10de20d8c0d280c810bf40bb50b1e0ac80a7209f4096b0907087d07ff079c073906d50665060e056a04e0045603c903220297022601f7017900e1007e0000) else (0x12806802d011c08c044021c0f203801a00640210007c83981c80e105a02a014209104381e40d004d01c00d0061e00ce066030016809e04c02000b004d0230110070034017808000bbe0c7057023c10c00e98043016008c03801b8098040019007002000fe20e807083601920b40500120068010aa80a804c01e40e206e02c013c09a04101c00c005202000c8028011f80c005a01e40aa04d01a00c0040019f907883241680850260120068028aa811804c01600aa03801b80800320110050023e41e20d5066832410e048dd05a01840ba034d405a027013009502a8066aa05c415009003401400700290088028011f20c906082d01600a90478220068028a003f81800b4057020008203801a0082aa015c0aa01900b80540150007c83c41de0e606e02f016807c01a5a00d00220098803a01c20d806482d012008803081400900340180080022008f9074032418e0c105a00d005155002e00f0050012aa04441500980340160070030014808003200a0047883a01b00d5067832416808802400d3fc1f20c105e02dc140040f906483041680af04400d00510006f83681820b8058028012408a0204a01680a803c8124070034017c001f20c905a02c00a204901a0046300fd0708324168098048813009203801a0083e41a00c905a02801220340140042d00f204101c80d3f41f20c105a02c00e206f02000d80695502500a80340124070030014805c01400894030417e0b405401a007003401480440116007001f40f206102681240412808c03541920b40540230110085034016007003401800a402c008b402480d0013be0d705a02c013c09c048821c0e206f02780d2e20c805402100d005002481100600290120064018008002da02c415009103881b00d005002780d0048019f306f03601ae0d506302dc12d8009804202000b004402080e004001900a0044018008002c6410804401e8050018008002ca015003801800ac0520260044a01fe0f105f02dc1680b005502a00d003801a00a401100078838417a0b403c81a4068029ff070837c1820bd049022a000f907883b81d80e105a02c00d2034014ff83c417c0b405802a809e034008803e500ff07882d015008e04301a00700340148022aa02a0114068028010405202400c804401c00c0050022000ff07083341780b404f02700f8034f107082d014009f04400d00216809e02d00e806801e00e4001e20ee0760324152091f107603841aa0b4046012408a034002d7e07883341680b0044021c09c03400857e078833c19a0b0044021c021fe0f907883b81d80d0054e002b810007103701a00a004101f00e005e0200075a02c012208804381c40c205101a7c82e016c0b405802b811008601a00a3f41c20c905a0214098034,0x1f251e8d1dc11ce91ca01c091b8c1ab11a3419c4192a18d41898184217b5173816ba166115e315b414e814851446139f132212cc126911eb11871116107e100e0fd20f550ec80e3d0dd90d000cd10c3a0b7b0ae40a8109c3095f08fb084907d8078206f7067a05e2052e04b0044d03f703a0032302a3023d01e7014300d300560000)) else (if page < 29 then (0x3e41e20c105482901100288003c41920c205802a41440a0049024411408703800a2aa03401600a8050026012208a04401e40d0055028013407003001480800320110050022aa052415008a0340140092041014806402200a0047803841820b404881a0082034008d5406402600d00550268124070030010006402200a0045c41680a804c01a00b004101a0046980dd06a033016806c0280134068005b405702a00dc06801f00e00680300148038010007c105c82d015203601a7883b01d00e4070834019a0bc05a02c00f804101f80f40690007f03c81e20ec07403901a00c205a028808203f01a5e01f00d405a02000fa07903400e0068019e106682a41220880208084033f20e106e03601ae0d005a02040e204101a70834019a0c805a02180e2068028013008c04101c80d00320168003841bc0d006682d00b204901a0067fc1e00e006d81fe0e807082e016e0b405702040f807803880f806803001400800330007c83841700b405781f80f803601a00a0033d00b805a02c014c09701a00a2e20ae03701a007c03801800bc0520260045c01f20c105e02d015c0a805002000fe07103701a00a004001a0022e00f004001f40e206802780c3b81b40c105802bc15409c049023811402e9402d015006801c00d006002400440019a0bc05a01f00b204901a0066000fd07c83341780b403e01500694806402d00d00580280118068008b803c01920b4054028012208003881a00c203801a00c0040011aa817105401a00a003801800a40400110050023e41e20c905a02a014009104001c40d8068028013c07003401800a40216c0b4048823c06e034014809e000f905b82d015e0a002000d2000f906082dc15e0a002044418a0b404382100aa02900c8044010005aa8111042813c08c037014806402200a0044401e20d106482d0068030010440168090028013c06803001044016805001a00c00400110070032800c005b02d013c08002d00d00600290107f83e41e20ec07403401600afafc0f107403601920c2051028012408a0440120021e20c905a02440fa06102e80d3b019e0ca06482d010a04c01a50018007f038810406e0290107f03ec17e0b6057027bfc1f20e606e02d008203d01a5f01f80f907a82000fa06c02e00f2000fe07c83c41d40e807303601ac0bc05a01f00f0034bf03f81d00e106c03401920b605a022010e08003881200820348003841ba0d806802d014005d02680d3e41920b403c80d2000e106d83601a00cf06681838419e0cd06082f413c09c04902280997907e02a010007d03a01b00d005c01c00a4011680ae05402400dc03801a00a4040011006001f5016803400c805400b4105a02a012006801c00d00400118003841b00d006082e01600a004902280c0040b404f017409603a01a00780397007801e40e206e0268047f41d80e106e82c015e0a404f024811808a8c038419a0c905a026012207903881b409803801a00800111804c01600aa0380100064010005,0x21be216820b61f9a1ef31e831dcf1d5e1ce01c3c1bf31b351a8319f81995190b184017c216b5161d15ba152f145613f2136812f71286121511a410d8103e0f590ef60e920e3b0db00d230cbf0c5b0bea0b5f0afc0a5509f2098f092b08e2087f080e075c0690061205d6057204f5045d03c6037d030c0274021101ba013000710000) else (0x8c83e01e20e006082d00f207103401840aa05001c00d0040019e806082dc16808801a00a2aa03c413009104001c40d005802a814008203801480800320110050022aa030015008a04001b40d005002080e00600290100044015f00f506002d0100079034016008203c01c00d00600209402d015006801c00d0060029012001fa01840a9051024812208f046822810e028e806102a414c0a2049024411a08a0145a02400f207103080d00411807883a01920b404281e40b00340140080023980b404801c40b805002200d0041fa0f1074034019e0b405801f8069fe0fd07883a01a00cf0586483141680340088036200f106e032416809003881400680208003b81700b405802a408003601a00bbc41d00b405482400f206802c01400720340180080032005ff07b030416e0a9053025806d40094030010006802080e006002901300800115501680a804c02400d005802800e00680300148080032011005002000f820bf05a02a012007903401400700340180082d01500900340140070034018008000b7c07e03b01a00b404282000f406c03080f0069d00c206082dc15209204502200514907f82d00f2071030812408203400cde028010007e83b01b80d504001f00f206802c01040700300105001fa0bd04001040700300105e01fa0f506a82000f206802c00e3e01e20d5068033c1800b402400e006802888815409202400c8030010005a003f417a0b404000e0068019008f0837416807103680d280100070834019e0c005a02c00f207002080e0068019008fc83c41da0e106782d015c04101f80d2bf03c41c20c206002b81520a2049024411408504001b808203e01c00c005e026008001f841820b40488104069c20d905a013409204702280d3401840b40510280124091045022006802e0087e03c41ba0c103e81e40e206802a81240820389402d01500680248104070034002d302000e106f03401980b405001b00c005001a0017f41e20e106e82c015e0a404f024811808ae106082d012207802080d2a010806802a8134070030014806401000594038419e0b4054028012206802480e00680300084001c20d505a027813809204502040fc07803881040690007083601a00b405001800ba04d01a4001d80e907083301920bc05a02100f807902c015409e04101a00bc03200cfd07483841920b404201c00aa04d01c00d00600190065302000e106c03541a00cc05001f409e04d0220033f01a80b403c81600aa04d02201040680148003f01c20d0066028013e08f03e818009b0007083781a00b405001800a80348003f41e20e806802c00df0007e83e41e20ef073038419a0c105a01f00695502e20c805401a00b005002480e00600290050022e00e106c02d014008003881b80d006002800d00610007c83841a00b4050016409c04901a0067841b00d706a82d01400810388180082034a403841900b4058028012206802c014009e0340084a410c057024809803200e004001f841680a904c80d2500b605a02a00d004101a00c0011e20e807083041680a904881c0068028,0x22d4220821b220ca20091f581eda1e501dd31d7d1ce51c751c051baf1b661ae81a6a19ac194918b117c9173216b5161d15ad152f146313ff138e130412a0122f11e6112710aa0f8e0f450ee20e4b0db40d430c9e0c140bbe0b340a8f09dd095f086c07bb0716068c06010590053904a103fa035502ca0240019b012a00ee007d0000))) else (if page < 32 then (if page < 31 then (0xf907882d00e2061028012408003601a00c0041d00b805b82d01220340147f83e41e20b705a01c40c205002481000680300107c83c41d20b403881840a004901a0082a013006802c00e0052026010006402c008a804c01a00b004902280e00600290100064010005b804b82000f107703b01a00bf05c02dc1680b0057021c0e20610280100068030017803a5010007c83b81680b005401a006803001200640100078003681820b805b82c013c09c04902280810006082ec1700b70580103c416809003881840a004901a4441900b4054026011006802c01540a004901a00c00400118803201680a804801a00b005002480d00600208002e01680b0054024010007d03881a00a003d01a0080011fe0f907883a01aa0c105b81e2200f106882d012006102800d00600200047402e01680b0052021c068028f905c82d00720348884001e80f107603a01b00b905a02000f807803881840b005001a00440111007883bc16809002800d006002000cc442000f907a03b01c00b905a02000f806102c0140068019008ff83c41d00d805c02d00f003400c805f5816c0b401a006402f4006002d00fa06101c00d0060020a004b81800b405701b807003701a00c004000ec00540240100068028010406002901000640220088803fc1fa0f1074034016809002800d006002000cf882d013207101a7882dc16808803f81c40de0340085c41680ae04f01fc0e205a01a00c005e02600f0073381680ae04802000e206c034014007c03401780440114106402d015006802c014008203801a00a7001680a804001c40dc050024810407c03801a00a40417e0b402080fc069e20cd064030417e0b403881600aa04d01c00d005201194030417e0b405401a009203801a00c0052008b803f81f80b4038814009e04901a00a74017c0b405802bc12208804380d806802e0086602d009204501a0016aa00bc02200f0050013c41b00d506783241680a904401c40680299403c419e0c105a02440e206801c00d00520118003f41e80ec06e03040f955015008a04001c40d8068028013c07002f0148028011fe0f107782d015008003881b00d005001c00d00520088003fc1dc0e106b82f816e07eff07b82dc16805601a7f83c41c20dc06c034016806002b00d3a01c20d8067833416808802400d2aa015c0920470050013081680a20490228108029012f883841b00cf06082f41400920450183c41c20d8067830417c0a004902280c004001a5c01c20d805a028010007f03881a00c004f01a00c0023550052025005001af00f805b02d010007f0340160070034a403c41d80e106b03541900b404601a00a004901a002000bdc0de068033c1120870277883b01c20b4046015009204501a0016900c805a01a00b0055028013c0920340148022e008003881b80d005001e80c30417e0b401f80d005f7807c02d010007f034016007003701a7883841aa0c905a0244098034,0x2114207d20271f831f061e7c1dd81cbe1c0c1b811b2a1ac71a08197018b1184e17c317601724163115b314e7146a142113b01318127411cf11931123107e0fcd0f420e910e550da40d0c0c8e0bf70bae0b620ad80a4009e909350884082007d7075a06ea069e063b05be05270475043603b802f902a30226018e012a00e100630000) else (0x7e83541920b40488130069c00ce06402d010006803081600ae05002480d0040008b882d012208f04381c40d805a01a00c004801e00e0038019f20f107482d0090034f106482d007203701a00a7fc1e20c1057828011c0400174a00d003801b80bc052024004554064831c11404f023802a980fc06602d00c204f026811006800ca7033816806e030815c0a004601a003a5c12805a02b80dc06801b80d00600290070022d012208f04381c40de034ce05a02b80e206f01a7802000e206803081340600200088038011800a80400104070030014809804000d0046002d81680ae05401c40c2034014809804000e0045a02c015e0aa05302380e206f01a00bad816803901a00a40339a0c9060828012208e0446482d01600a0048822006800f003da024411e034007ca01680a803400e0068030014803c01129078030010007103701a008203801800834019e0b4057824411008601a0042500b4053828810e06802080c0052008d005a024411008602780d001fb00d7068032418808802c811ffc1f20f307882f016809e04e01f0069d80db06802d011804902280d000bfc0c005a02b815008003400f007003401800a4011cc0e106f833818e0c205d02d01380920450218069fe0fd07b03b81c20af04f027012408a03f4001c20d805a028012207103681800692e07f02d015c07102080d00600260077f83e41c20d80678324140060f006002b810007103701a008203e01c00c005e00eb8830015c080037010407c03801800bc01dd00e106c02d01100710288120068011df068033c18e0b00500244118088e105a02c014009104401c40a20340087c83841780b805a028012204001a4401a00b0050024411808802800c004000c00455409402a011407903400bc0520190057403841b00cd06483081600a2050024812208a0440122900e106402d01600a004882200d005802800d00214c06602d00fa05502480d00230006f83681700b405802800800349402d015008703400e00680300148022900f106882d012206802c014009203400455405a0228052025005001ad00c204101a0086800c0040010407603801800bf0016c0b405702a010006802080d005202600700230016c0b405702a01000710248104068029013003bc41820b403881a00c205802481040700340148093c41820b404801c40d00580248104068029f907403841820bc05a02a4122034f907883041780b80488184042019f106a83441820b805a02440f206102480d0033e20d106082e016809103e81e40c204901a0084033f20e806c035c1820b805a01f80f0034b404a821406801900af883a01700b705a01c40d006102801240820340105202500f105a02a010007103401600a004902080d0052020,0x1f1b1ec51e141d551d0c1cb61c531bef1b961b181a9a1a0219ac196318d9184f17ab172e16e5168f161f15e3156514da146a13ec1389132612a91239119510f110670fe90f6b0f080e640dd90d5c0cec0c6f0bff0b670ae70a360991092d08bc083e07b3075a071e06ba0616057204ce044403d4036402cd022901ac016300bf0000)) else (if page < 33 then (0x8003fc1ec0f106f030415e07eb003c41c00b404882000fa06102f01600a00348083e41e20e805a02440c2034f907403541a00cf05a0244090034b0038019c0b403f81f40c205c02800d00416007001fc0fa06102b8140040019fe07402e016e0b405802a412204101f80d3e416807903080d2bf0300120080030813408203c01c0023e41820b403c81840697e07f030417e0b404001fc0f206e02f00f806802e8003d01cc0e406e02d013c09c03e00d2aa05202200c804801a00b005002681240600110050022220c805a02600d005802800e0068020c805a02a013006802c014007003701a00c0052020a0832016809803401600a004901c00d00417106402d013006802c014009203801a00829011806402d013006802c014009203801a0083e41e80c906082d012206101a7c83dc16807e02b00d3e41ee0d705a01f8069d00d806803241840b005102801240910450120021f20f407083241680910388184069f20f406482d01220710308154068020aa80cc064831413008a03601840aa05002680e006e02000c8044014008e8070836019a0c9061030414409204882280c3d00d8068032416808802a813408a034e006482d012208003881840aa05001c00dc06802000c8020009fc0c004001fc0ec07102f010407002f0107c83641920b404c02000fe06102800e006802000c8023fc1f20f406483001700b404c02000c205001c00d00600200047c83c41920c105c02441100610108067e41e80c905a02440e206101c80d3e41e80e807083241820b803c7c83d01920b40388144069a00b4048823011006101a0084033800b4054026010005501c00d006002f010006402c007f9074032416808403881840a20340087c83a01c20c905a01fc0e205101a0043a01c20d8067832416809104681c40a2034f907402d012204101c80d0033f20e8070833c1920c005a02b811808003881b80a203e01c00d0021c20d006002d01600ae046022010007103701600a203e01c00d0032016008001ffc1f20f407503a01c80e106c0308144078ff075833c19a0bb04f027012408af907a03a41920b401a55408882b815008a03400dc06002f01480440140088803841820b4050814009e0340187c83981c80cf06002d015007e03881a00c203401780671b82d00fe07d03d80d003c01ce106d033c19a0c105c02d015e0a104f0130072034014f6033c19a0ca06482d010c04c01a5a00d0052009b883401800b4054024411008003400e0068030c005a02a012008003e81a007003401800640237008003601a00b4050027c10007f03881a00c00340180047e41e00b905a02a010207f034014009a03801a55407802a011407f03e81c40d003801780a4014008ef076033c19a0c905a02c01220710308144069fe0fd07083341780b404f02700f8034ff07e83d01d80bc050827813809804902280f8020b404c82440690007e83e81d80bc05a01f00f207501a77033c1760b705a024406802e,0x2190212c209420301fc01f351ec41e3a1dfe1d7e1d351c901c121b5e1ae01a3c19b11926188e182b17e2179916f51685160815201489140c134112b71206113b10be104e0feb0f950f250e740df70d7a0cf00c8d0bb50ab60a2c09bc097308cc085b07aa07440693062305f4055c04c50406036f02c8023101b4011000e100630000) else (if page < 34 then (0xf9078832416808503e81c40c204f02681040680200085c02000f107403401680b004001f00e206c0340140068030aa80cc04502100d805c02a814009a02400c8028010005e807203401980c905a023c11008702400d3e41e20c905a02a412208c03880d005e029f9074034019e0c905a022009003400c805c00f9c0c7057027811e00ef907403401920b4044013c08e034003d5408c03541920a904c024411408802c00e004001900b002b541920a9048822010a015c905b02d00f207103401840a00340100046300c906382d013005801c00dc068020008e482d015e09104401c40c205101a5801d80c905a02bc12208804001840b005002600d0040010b003741680a104001840b005001a0082c00e005a01fc0f20710308124068020008eb833c16e0a9048822010f68079038818409203801a0080023fa0f407883701780b403f01f0069820b405402440f20710308124070034008d540b082a013006802c0124070030014808003200a0046082dc1680b004081c40c20348003fc1f20ee06f02f816e07ef906482d015209102080e4068019f907882e016e0b403881a00c20500248104068020fd078830416e0b00500102aa04b82200ae04801b80a003001780a402200e0050022d816807103081240699e0b404780d002200fb8821808c037017805801c008003ca419806c02e0134092011002c001820bc05a02800fc04001a00bbe41e20c906082d015209101a00a0021e20e105a028012208f04401c40de0340085841900b404c01a00b005002480e0068020b005201e20ec070034016809104001f40d006102c01500a004901a0083fc1f20ec07303901aa0c205e02d014407c01a5e41900b404c01a00b005002480e0068020ff06082d015208e04381bc06802eb402080e406e034b883c41d20b404c01a00b005002480e00680300105a01c40d206102480d3a01700a9047821c051e00c005a02c015e0aa0530238100071036014007003401800b8041820b403881a40c204901a7f83e41d00d506082e016e078f907402d00e2034018ff83f01d00e706082e016807801a57e07403081700b0054828812409004502100aa05002480c005002000c802801155023009802c015c07002000c8044014004aa814806401a00b0055028013c09200a0045801f20f107402d012206102781240695502900c8045015c0a004f024811003200afb03f81ec0cc064021008803c01c0057f03c81e20ef072030817e0ba05b028813de20d105a02a012206802c014009203801b80d0060029b003800fe06102c014009e0410105801f20f107402d0122071030813c09204101a00a4041fa0f907082dc1680b005001000694c06602d00fa0610278124068005f907402dc1680b004880d0051680ae037013c09203e01b80d00540190070013381680ae04f024411e08601a7c83a01a00c105a02801220710348124068010,0x20c820171f581ea41e1a1d901cf91cb01c331b721b1c1a921a07199718d8185a17cf177917091699160f155b14f8149414241380132a1276122d11e41173110f109e10210f970f0c0e260d8f0d040c940c580bb30b6a0b210a4909f30990094708d707d5074806bb063d05b0053304a903f8038702d5026501f4019100fa00970000) else (0x1e20e606e03401980c906102f01680a2049024411c08a04001c40c2050027812008203400c803000bf20f107403801980b404881c40c205002400d0040005f106482d012208703881840a004801a00800234809403c41920b404882000e2068030814009203401078832416809103c81c40c2034f106482d014c0a404881e40e206901a5a02a013006802c0140070034018008002c011003db02d015009804301a00b003801a008000fe20e1068030412208c04401c40c3e20c905a02440f20710308124069e20c906082dc16808801a00a3c41920c005a02440f207103080d2d01600aa053023808203f01a00ba300e806a834016809804402100c204801c00dc068020b003fc1e20ef07002d00f80710308154068020b004441e20ef070032416807f03e01e00e206102c0140068020008d801e20ec07403801900b404881f00e206102a814009e0340107f83f41d80dc060827813809204501f2c00f907883801680910388120068020b083e41e20e806a033c18a0b404881c40c204801a0083e41e20e8070035018a0b404881c409e04801a0082800fe07c83a01800b405702441000340107c83c41d00e006a82d012204801a7883a01a00b404401840b204801a0066000f907b03a81d00e606482d00c205901a0066b815006e034014007c02f0148080022008003c001f20e105a02440fe03f01a00be000f906082f816e0a00207002000fe07d03881a00c205502480bc040019b003c41c00d506802d012208f03f81f40f206102800d0041d80d006502d011807d03081740690007c83bc1d80e406082f01680b005702a011808904001f40dc06801f00d00400198003e41820bc05a02c00fe03f01a00bfe41e20ed067832416807103081340680108003c41d00cf0578244110010fd07c83c41920c105a02440e206102680d00414e07c83a01a00ce06482d012208503701780a0034f907883241680af04281c40c204d02080d0040010,0x163914f9144813b112ff129c121f117b10f1108110110fae0f3e0ece0e1c0d840cab0bdf0b620ae40a32098e090308930816077e06e70676061f058804c90459034c02ce024401e0014900a40000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2214 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (8052+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8052 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8052 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8052 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8052 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8052 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8052 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8052 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8052 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8052 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8052 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8052 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8052 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8052 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8052 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8052 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8052 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8052 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8052 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8052 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8052 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8052 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8052 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8052 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8052 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8052 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8052 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8052 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8052 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8052 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8052 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8052 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8052 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8052 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8052 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 38, refAt (2176+i.val) < 8052 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2214) : refAt (i) < 8052 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8052, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2214) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8052, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2214
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecb0801809520bab063d0321818ec0c9e07f102df83d240c7e002b032f80644020a01e5030380f240bae0ac50331844e40cb602f9017f8080c1be204950322837040d860db501fc81d9418c60fe9061e834fc05de0a91001181d440cc208ef032b40f260056065f089c8196c0b7e063d0321818ec0c9e07f101fc842f40fad010580158197c03ca06c306e080b3c07f2063d0321818ec0c9e07f103038080c1be20495080a80eec2272065b0082833a41d1d020380158197c059e1139032d807940b7e063d0321818ec0c9e07f103b28274402a2014901068194c0caa071306c582cec17a5010580158197c1b8202cf03618181c03ca0f49031f806441b6a03f903b2837c4097e04b7025d81254215e09e1035581abc127a0e4e8015c04140406002a8082c123c2146064b00828175c0606065b08648055c0bfa0f7e8082c192c0a7e048f0851816fc1b6a063d0321818ec0c9e07f101fc81d9413ca092d084082f8c12a20dc303eb8191c0caa06f301bf80e040bce0fd700fd830f41eba03470727819240203009704cb400ae0c42066302478428c0b7e063d0321818ec0c9e07f101fc81d941e92063f081780b1400560abb04968370c0ca6065500f58179c0dd601510721400ae0bae0101032d814f40055010183108198c058a010107a4818fc091e102f03038428c0b7e0db5031e8190c0c76064f03f881d9413a20b4d031c842b4031610c900ab83e0c210e034b06a083cfc21ae06eb087282592005705d703108198c058a010107a4818fc091e102f0303838640b7e03f903b28193c0c86065b08198106405f2002b0330804140c92108705378179c098e04cd073483cfa020b066103108198c091e05bf081980b1402020f49031f840bc0c0e10a306da818f413a20b4d031d818e4016a08150116803441b8a06eb030d8087c020a00430020800bc11860ce7051e819bc0cae114b02158133c1891002b832d810640c4206630247816fc206602c507a4818fc205e06070851836d40c7a0643031d8193c0fe203f903b282744169a064d0320818e40dd206d106a080324210e022d006880acc0c92021f00f08076c020a0043002081754005e003500158230c19ce0659051e80084074e065705a380f2416320623045441886091e10a302df836d407f2076507a4818fc0c7a09d105a6818ec0c7205290310813141c5e04af0251812a40c8e065500a48189c0c0e102f04b081924219200b1032d810640a3206e9016582bcc1a820ab70068803541b86010502eb8010c0baa0a3f001a8230c0cb204490439c0e9c10e50519832d810640a52048f01fc81d94098a04a90251838640c9e063d031d8190c0cc207e3027e814640a1e0b050286834ac05f2076b83b583242156f0529024780fe40eca062102628128c09520e2f0323812bc0caa01490313825842192065b020c8192401620f49031f840bc0c0e10a3055b81abc0dd606e907df8032c0cc205d7006883712156f0529024780fe40eca062102628128c09520e2f0323812bc0caa01490313825840c920f49031f840bc0c0e10a302df8087c1a82022d06e18175c15f9096187a4818fc091e102f00a4838641b6a0765031e82744169a064f031d8190c0c72108700f58179c137601d1084c8196c08320a6f03f1819840dd202cb07944189e0a52048f0851816fc07f2076503258189c2192036307bd80d1c19da09de8313c192c0c7a0643031d8193c0fe209d1032d832940832030303a881c440c4b07bf04b041886091e10a302df818f40c86063b032781fc407f207a7047f8194c0bae015100808192c0606065b07bd84322020307a70329805440eca063d0321818ec0c9e07f101fc816fc0eaa02ef07eb823fc0bae07a5033081d3c0d6a048f0851836d41e92063f04e882d340c720607081781b4405960d41006481914210e022d019181924043e070702ee80404020a0df704614080e091e05bf031e8190c0c76064f03f880fe40eca0cdd055b8198c0a5204c5047f81d940c7a0643031d8193c0fe203f902df83374091e0ab70331814a4098a0755017783fa41fae0e95033081b440f3a07a3048e8080c040e0209010283d240c7e102f070c81b0c0c0e05d703938032401a601190142845140cb60419017f813f40c4a027b013f818840c4e0877057c832ca156f0cdd0247816fc0c7a0643031d8193c0fe203f907a3807e403ee10c90323819540cb60ab70412437c60c0e05bf031e8190c0c76064f03f880fe40eca0f49031f8197c0322113500f28196c1c060cdd06f881d540e1e04c50379814b41fd2066303eb8175c15890df1866e8080c0c0e065f089a8196c1b8201e5016783d240c7e01910361816fc1b6a063d0321818ec0c9e07f101fc81d9405de02eb07f48175c17a60b3b05628198c0a5a04c5074a81d3c0cc20df105198195c01a2099f002042b160cbe02cf056283d1c0c910b3b832f8370407f206530780836040f4e038d032b8198416760bf88701c181c0cbe1135032d83704059e06c302df836d40c7a0643031d8193c0fe203f903b283d24229e02eb02eb8454c0d5e06eb00648194c01a20e0288a9c1d940c7a0643031d8193c0fe203f902df8181c0cbe02cf06e08453c05de02eb0393844d40cb602ff02eb807941e92063f00c881b0c1a82021f0322808b404e20899040a828cc04aa074f03a581ccc0cc20d6903798401c22a30ac104b24453e0c7a0643031d8193c0fe2076507a481d340e260653037583504229b089903224452e0c9606c306318194c01b606eb06da818f40c86063b032781fc40eca0f49031f835040c8a1087043880c8c0c920647018b835c415fa022d006880354025a021f004880484024a0105034c81b541a4e0a3b00108452600560d9286a0c192c0d86063d0321818ec0c9e07f101fc807ac0bce1015010f411be2286065f024783d240c7e03f9031e8190c0c76064f03f88350418c6076508a380bbc174e07d703a881a1c22920a81023780c0c074203ab03258195405a60f49031f80fe40c7a0643031d8193c2295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37f0383802b411d2049502f380c8a020b002b032f844e40cb601e507a4818fc032205bf06da818f40c86063b032781fc40c0e06c301678370404060df1025f812ec092a03b9008280f240bae0ac503318175417a6070f02fe81a5c0d4e0917006483e1410b505fd83228197c1b8202cf0361807941b6a063d031d82a441c9e066100698098c1036) (ReplayFast.packedGroup 1 0x15c3d240c7e09d102df800ac0cbe1139032d804140c960545065583294060606f303a881d340fae))))
def a0 : List (Nat × Nat) := [(21,0x1e20d006483081680b0051024812208a04401c4092034), (128,0x12905f82b80dc03701800bc05200e), (567,0x3c41920b4048823810e0710308140090034), (652,0x1fe0f907883b01920b404881f00c0034), (786,0x2000ff07083601a00c105e02c014009c04902280c0040), (949,0x1fe0fd07a038417a09e04e024811407c), (1081,0xff07c83781b00d7064825810e056), (1378,0x1f00f106002d011007f03881bc0d005802080d0040010), (2212,0xb404f016807403701a0070032017), (2214,0x3e01d00c005a02c014809804400e0068028), (2216,0x3f81a00b4048823011008702080fc068010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x102f0361821bc1e0206eb012480b2c15e605cd0067804b4189e0e330090836740a3605c7023d409260c9e06430330810ac11e901af87a4818fc012600590015816fa029b076502478421c0c920645004983d240c7e102f0015818f40c86063b032781fc407f209d105a6818e41b86005f00a681964006a01af03798231414fa041f020c8175c147501af80a683d240c7e009301fc8370c00be076502478421c0c9206450015818f40c86063b032781fc413a20b4d031c819b40e1e0def03998339c05de0a070393801d4035e1079041282b441a8e03c3032d84494224d01af83b2818f40c86063b032781fc407f2070f017783f5c0c7209d105a6819b419ce06f102478024c005606550659843c42202030f065e8351c0cb5014d87a4818fc012603f906e18017c0eca048f0843819240c8a00e90817838640d86002b031e8190c0c76064f03f882744169a06390445810440caa0a7d01df80f0412ae0bd3046181c04074a0653038780e4c140e06eb01778195c22460075029e82684098a0d2503d2813640cc204fd036880b2c19be01a10435403a6012605b10074842fc0c8900e9804983ae40056065b07cd8449c039e048f088f8195c1e92063f031e8190c0c76064f03f880fe4223a102f036182744169a0639080b817840086004100138008c19ce08c504d5800c40e1e0697032c8245c111605fc8049c18f40c86063b032781fc41e92063f03258024c0136065f024783d740a7e014d07fb81924035e00e9032c81044151901af87a4818fc0c7a0643031d8193c0fe2064b00498026c0cbe0f5d033781d94029a0ff70324843542082002b01e48449c051a103f035981dbc0cc206e9071583882029b064b07a4818fc0c7a0643031d8193c0fe20093004d8197c1eba066f08208123c0056076502ea8191201d3064b07a4818fc0c7a0643031d8193c0fe20093004d8197c0a7e0f5d041d80bdc0eca0383061380bf40cde1041001580f24224e02b707fb81924113e036301ab843540cc601f900d780a94054e02490074819840f4a110504008142c13ea06528074c3d240c7e063d0321818ec0c9e07f103258024c0136065f07ae819bc0eca0ff7032484354202e02fd032080bdc182608b1045f800ac091e03c9088f8195c1bce1041089380744046a103f029f8428c13a20b4d0326818e40dd20cdf013b82304117a08b5045b8199c0cd20ae5036e81a5403c608e1010f8039401d2014d00ae840d40ca60ce7032a81e9c20160a9d07b840f261e92063f031e8190c0c76064f03f88192c0126009b032f83d740cde048f020c80f220cdf064b01fc81d940cb605450181813d406fd009b8051802a4226e06488049c192c0c7a0643031d8193c0fe203f903b283d240c7e009b03228405c0d7e0093032f8450c03ce065b02a280c0c11d2095103a981acc0ea2076f03b481db40cc206e90163819bc0cae0c2500c48188c04aa05c700d08098c0ca60bf9072780e341e35066f83b7819840eca03f9031e8190c0c76064f03f88196c060607510178825440a8a0f0102098170c1d32062783df82c920c470661032d8197c0c7a063b013d80a4404aa096b00ca818860cb205ed85aa811d20127064b0015818f40c86063b032781fc407f2076507a4818fc0a7e0093035981d440ede06610374813d420b6113b081c838ac05920cdf04b98449a09eb0751031e8190c0c76064f03f88196c0606041901788050e0f7e0b21023a4024e0c96053f02478026c0c8a06bf080b800ac0c7a0643031d8193c0fe203f903b282744169a0639004980d1c0c9204f5032d80c0c08320a8106fa83ea40702087b01df81efc08ea0fbf07da816cc1dca065302e3817240e62012100958050c1536020502f681bcc148a0709053883234135a061b83888257a0bdb063d0321818ec0c9e07f1038783ecc220504f581a381924091e002b031e8190c0c76064f03f880fe41e92063f04e88447420b604f501df80f24223e065702f6838b4060a11270892817f62246065482f6c3d240c7e063d04e882d340c72005b01978175e039e112681e4c00ac060605cb06fa40cbe00b60dec8049c192c0a7e048f004d819140d7e10170015818f40c86063b032781fc407f2076507a4818fc13a20b4d031c80dfc07060305018180bdc184e1127032d8447c039e01d3088e8195c1462004100118339c005e09ab0339819e40c92089f034f80d7c0125009b8325800ac0c7a0643031d8193c0fe203f903b283d240c7e0495004d8196c2286111d032f814fc069a111f08208195c224e01cf014680cbc070603c902eac421c1b9a10bf06c1816fe02ba114681e4c3d240c7e063d04e882d340c760639080b828c400820023067382314005e070f087b8227a065f1143032f8416c069a064f031e818ec0c8606b303b7826d40cc205ed0374838ac0592027a804dc12540c96063d0321818ec0c9e07f101fc81d940a8a0303004d8197c1f1e034d020c81d44020b113b07054026e0c96030302a2812540056063d0321818ec0c9e07f101fc81d9413a20b4d031c804140d8a05a5077e8026c17a608c3038781ccc1fb202f105038164c134204c5062b81ad40ea607a5032980e040cc2068100aa80cbc0b5e02c7032382b4411e203c3032b8309407320a8700d080a241206027a804dc18f40c86063b032781fc4092a064b0082816941dfa064906ed80c0c005603f903b283d240c7e06f10631829140cfe065900c1800d4013602f1038481c1c11e203c301918195c0b6606970101c008c1a61009b801580fe40c7a0643031d8193c0fe2049505228196418c6064b0082816941dfa064906ed80c0c0a8a076507a4818fc0ea2074d01c08281c0b5e070d02c9823c414920657004d8008c155d0105832580c0c0a8a04950015818f40c86063b032781fc407f2076507a4818fc13a20b4d031c832ac194a09e5055d825440fae0e2d0618823140d0e074d03238194c06fe0707020980d1422820323032b81924202e0c3d068583fca0057063d0321818ec0c9e07f101fc81d940055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d105a6818e40de608c5033f806bc0cb60419054080efc0e1a05b3019181a5c051a06570011823241461028d80a68193c0c76063d032181bcc035e065b029e8123c07f20765032281fc400560a81038680c8c0e9e04c5039a81cf40e960419053881954077e05b301d583ed40c7209d105a6823140cfe00930843819241ae20f49031f8016401d2) (ReplayFast.packedGroup 1 0x15bc04a40f4a0a87033040a360eca048f0843819241e92063f032c800d40126014d002c8376c0c8a102f0015818f40c86063b032781fc407f2))))
def a1 : List (Nat × Nat) := [(21,0x3c41920b404881c4092034), (73,0x3c41920b404881c4080034), (77,0xf1064830416808803c80e4068019), (116,0x7c83c41920c105a02440e2034), (130,0x8003c41c20d806803041700b0050024812208c04502200e2040), (161,0x4001c20d8068030417a0a0049023c114060), (166,0xf9078832416809103880d0050010), (215,0xf106482d01220870388184068011), (257,0x4c02100b005502200e004801900b0030010005), (292,0x4001de0ec07303901c20d505e02d00f8034), (326,0x1f20f106b032416809104201c4068028), (347,0x8c83c41da0cc05a01c40aa050026811006800c), (407,0x2aa046013006102c015407003700c8044014008), (634,0x4001f20d0064830417a0b405802440c0034), (747,0x2320f907883801680910388120068020), (758,0x4001c20d806b83401740a004e0248114060), (781,0x7f83681820bf049024411a08a), (784,0x10007083601a00ba05a028013809204501800ac034), (785,0x2000fc07c03401740b4050027010007403601a00c005c01e00e0068019), (787,0x4001c20d8068030417a0a004f0248114060)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d5020c8255c0ca606eb01fc80efc1502013300a68405c01d2009307a4818fc205e09d105a6818e4056e000f020081bcc118a0c3d038480bbc01aa075501c8814640cae041f80d0843ea01ab064f031d818f40c8606f301d58194c1316053d020c8123c1c3200d50814813e414de077f02518348c06a904018323807540056048f0000810641bea02f907a4818fc0126005f031e8190c0c76064f03f880fe4077e014d0074840bc0d86076504e882d340c72066d037881c3c07260ce70177843dc0cae103704d1843d4196500d5824781bcc196a03ab0264800b6122a0b028007c0adc0c8e01d500158123c0002041906fa80be40c820643017f8304c116208bf031d818f40c9e07f103b28255c0ca606eb07a4818fc0126005f01fc80efc0a7a0a81009980534202e00e903618198c224201f9011680344056600d5009f80a14043e01dd00f1800b40f06000e8016c123c1e92063f0049800ac000201d5020c837d400be00e9089080acc0c8e066300fc825940a7a014d0817838640d86063d0321818ec0c9e07f101fc82744169a0639027c829bc0c920355070e8018417a60ebb04614003e12ca066303238194c0c7a0643031d8193c0fe2041901df818fc205e09d105a6819340c82063900168107c14620047032b841e4072604cf02008134c0caa08c50330811ec1fe2002103688070404fe0947000782d1a083f0647031e82744169a063b031c800e4147e065905228230a005b0663032381064077e065304c5818fc0c7a09d105a6818ec0c7200430020828fc11860ce703788291414e20021065a819640caa04cf0016806dc0cc2101d015340ade0c8e0f49031f8024c0056048f00008075408320df5002f818f40c86063b032781fc407f203bf0540804cc029a10170074840bc0d8609d105a6818e4223a105302f581e0c056e00d1006980354008609bb01028107c12ca0a3f046181c2408dd041f8015818f40c86063b032781fc4091e03f900ea81064077e105303c1805340bd6000103b28255c0ca6098b07a4818fc01260df5002f803a4205e0e1907aa80d540686041f048a812bc099204c7032a832d421fe0660820fc07540c6a002b031e8190c0c76064f03f88123c07f2041901df8414c0f06000106fa811940eca0957032980be405fe053d0540813140a4a07550884828ac05de03ab084140ade08ca0647017c80bfc1e92063f002f814f4205e06c30327818f40c7606430064820541ea2112103598180c222e066107e48206c051b0915028f40756026600e9004983d240c7e048f081781b0c0056063d0321818ec0c9e07f101fc81d940cb6111f016983e6c223a107b032b8449c1482105100ea819840f4a04cd026381314170609150890404ce029a101700748024c1e92063f0247840bc0d86002b031e8190c0c76064f03f881d9413a20b4d031c8084c04220133032d83e6c1b0a10e708938230c0c8e01d100ea806be00c60eda8099c08240426000100748024c1e92063f0247840bc0056063d0321818ec0c9e07f101fc81d940832053d08198255c0cc6065300a281954206211070257840b41d7a04c48000c123c0056063d0321818ec0c9e07f10000805740cb6041907da40006051a065907a4818fc0126005900a68405c01d2048f0817800ac0c7a0643031d8193c0fe203f904e882d340c720001037982314035e065b020c82a04077e0a71038681c240b660655015b82a2c1c1e002b02478193c0c76063d0321800040de601af032d81fc408320a71032a80fe4077e05b30540816d40a7a063904e882d34118a067f00a6830f40b4a0f49031f8024c00b210170361821bc1e0206eb0099838cc1b32013b00938081412c6094702e38172408f5013380158123c0c9e063b031e8190c000206f300d78196c0fe2041905388195415020709038680eac0a7a009303b2800240c8e0133016580b140cc20d3d0331404ce0056048f0327818ec0c7a0643000081bcc035e065b03f88106414e206550003800241e0206eb0437818e413a20b4d046283d240c7e028d032c8024c00b2014d080b840bc01d20a81038681c2407f203bf02d980adc15160021029e819fc187a05a503618073c0566012d05548049412c60205036a804cc0b8e0853023d80bfc05f20d93034581b2c105a08df033181b1c079306c901534073e0c8e053d07a4818fc00b2076500e740ade0a7a0639031e82744169a063b0462819fc0c9e06430379830f40b4a0f49031f80164202e06c303b28012c010600d10464838cc00f6002300048083c0cae064700e7c21a4102a06d102d7829ec0cc100018146819641e92063f004980164029a10170247840bc0056063d0321818ec0c9e07f101fc82744169a063903368339c0062000101df8107c083205d7002140006051a065907a4818fc0c72063d04e882d340cda0ce7001881c3c029a05a5004980164202e00e90247840bc0d86002b0321818ec0c9e07f101fc81d941dca038d01c98194c0cae06eb00be828c4227e01cf0025803440252020f089383eb41c6607e7043480be40002019700d181b2c1b25028d80a6816941e92063f004980164202e00e90247840bc0d86002b031e8190c0c76064f03f880fe413a20b4d031c8222c0822065501df80f04029e0ee501d382f4c11860fcd01c680e4c1c660653032b8448c0096008100678049c0dd60a3103f3819e40b8e007d07318299a029b048f004981b0c0056063d0321818ec0c9e07f101fc81d941e92063f04e882d340c720645084381924029a0ddb002c80a3411160411032a80efc0782014f0772816d4074e0bd3046183f340e66002f07198281c0b2608d88146c3d240c7e009300a6801641bb6076502478421c0c92102f001580a340cda0def00aa80adc0cb6111f0169841240cad02b780a6818f40c86064f0247819140c76028d03998281c0b26002b06f7805540d0205c3037881d94210e064907a4818fc0cb200350049801641bb6102f03f880fe408320a81029e831c4077e079305688195c0b660c89051880adc1709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70108808339c0cae002903d283ab419e604c5023d812b41f850029832981bac0d86063f033081b44019200d1009680a1414620a87044a81ffc00520685013b8364a01ab0653020c8123c1c32064f0321838bc0f4a07a303ce8198401aa102903688337c072600c906418195a056f01a1013d4003e0002048f031d818f400560643032781fc40eca) (ReplayFast.packedGroup 0 0xa60c72066d037881c3c0726))))
def a2 : List (Nat × Nat) := [(0,0x7c83c41920b404881c4068011), (7,0xf907883241680ae04882000e2034), (20,0xaa810007c83c41d00e106c034019c0cc064831c18a0c206002d01600af04f0270130092048822810a08003f81c40a004f026811008203801a0080020008), (22,0x4001fe0f207883a01cc0e406803081600a2), (106,0xff07c83c41c20d0066032418e0c506002d01600af04c02000d804101c00d0060020), (153,0x7c83c41920b404881c40a2034), (166,0x7c83c41920b404881c4068028), (215,0x140094030010006802080e006002f0148080010007), (231,0x14007c83c41c20d506002d014c09104702000e204101c00d005c011), (234,0x7c83c41c00c905a02440e2034), (326,0x4001fe0fa07903c41c80de06102f814407e), (347,0x17c07e02000fa074036015409a03c), (484,0x17e07f02000fe06e02f00f807602b), (527,0xaa80cc04502100fa06c02a814009a02400c8028010005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28f05a083fea02cf064f031d818f40c86000f031a81bcc01260001032f8450c0cb60eb90361800ac0fe203f903b283d240c7e0a3301168034c02ce041300b68191402e70495053e405b60002065f08a18196c08260f01000781ba40a5a009306e080b3c0d86063d0321818ec0c9e07f1080b8079c187a0e4f06c883cbc19ba07d1032a4059e01260f49031f800040cbe1143032d83ae40d860a3300b6809a401a20639031e82744169a063b031a823140c9e0643037983704059e002b03f880fe40cae0c2502ea8062416b60023041c803ac1476049700b38291402e60658831ac024c0002065f08a18196c1d720dc1016781b0c0056063d0321818ec0c9e07f101fc81d941e92063f03878278c00be0a3300688034c0c5a065702ea82d6c03ce0701024b845320c5b0639031e82744169a066d067383d240c7e041301c9831b4077e064500f98405c1dea07b702e7c1a5c0b7f0679028ac267c008d04ff8329818f40c86063b032781fc407f207650322816fc092a0413053e4003e0002065f08a18196c0a5a0093075c837040056063d0321818ec0c9e07f101fc81d941e92063f04e882d340c72066100078173c09fe09a50322812541b220899028a81d2c0e9a0733039a8208405de10f90379413fe001e05cf07a4818fc0002065f031d818f42286065b0330810040cae018902968024c1d720dc1016781b0c0c86064f03f882744169a063903168194c1b02043104c28231409fe0a1f002f8008c10b9062d82e783d240c7e0001032f8195c0312009308a18196c1d720dc10361800ac0c7a0643031d8193c0fe203f903b282744169a06390316816fc03ce05f50301819b40e1e09e3067380bbc00be0fd70562837cc0caa0d4d0323802e41cdd06038754823120b7f0657031e8190c0c76064f03f880fe40eca0645024a822640e9a0733039a8260c05dd000f87a4818fc0002065f031d818f42286065b0330810040cae0189004983ae41b8202cf03218193c0fe203f903b282744169a06390007816fc1bb605cd00aa817ac118a050102fec1914092a05138399822620a03005900c480b3c03ce0efa827fc14b407f20765040d813fc0a020477047e8144c098905eb8340801640cda00230073836aa0b9b065302e3c1c4c156505bf800783d240c7e0001032f818ec0c7a1143032d819840802065700c4814b40126002b03218193c0fe203f903b2816fc0b8e0ce904a8821b4175a0c3104f2824b417c6068703848191c0caa0ea101e14171e001e05bf0329818ec0c7a0001032f8450c0cb6066102008195c0a5a0093075c83704059e06c300158190c0c9e07f101fc81d941e92063f04e882d340c7205d50064820541d9606a7035683cf40bd606f304628173401ce002302e3823220bd7065703308197c0c7e063d031d81c3c13c602ff017c8206c200e0de7050f835a4121e045d026bc135c0baf07ab0290417560cae009300008197c2286065b075c837040d86002b031e8190c0c76064f03f880fe40eca0f49031f82744169a063900688034c0b9a066d03878278c19ce02ff06f38245c0d2e073303228079c1de905cd831f8197c0312063d0321818ec0c9e07f101fc81d9413a20b4d031c81bcc118a002300208171e134a0645024a80f0c1132070903f7416fe1e92063f00008197c0c76063d08a18196c0cc20401032b806240a5a0093075c83704059e06c303218193c0fe203f903b281c4c1566043105d4826140bb20727017f8206c1bce0d63050f82074122e0d690379825540e0e11408007c3d240c7e0001032f818ec0c7a1143032d819840802065700c4814b401260eb906e080b3c0d860643032781fc40eca09d105a6818e4001e038d021880e3c0de608c50011816fc17520985039381c1c00be02ff040d8358c143e081d08a083bda0b7f0639031e82744169a063b0462818fc1bb600590772836aa0a4b0da900204003e1e92063f00008197c0c76063d08a18196c0cc20401032b806240a5a0093075c83704059e06c301fc81d940ca606eb04c58003c00b20ee500aa811bc024205c70292811dc08e6044f01db81954098a04b102898191c143e00090434816d6019e0e328292c194c02aa098b037583b941e9200930361800040cbe0dc1031d818f42286065b0330810040cae063f00c48016408de012102e3814b41d7202cf01fc8193c05fe081b050f82074029a086906b482444076e00d104aa8146603ce0eec8237c376c0c7e063d04e882d340c7201290093828c400820e330232c008c1ba90401829680fe408260c650215809de05fe01d5840d8053608f60abd02854003e0ca6098b0330800040cbe1143032d814b401260dc10015818f40c86063b032781fc407f2076507a4818fc13a20b4d031c8195c0312000f00f9812dc0912049501db832d40cda06f103878278c0e020ce7002f80bfc05f2113d04f4803a41d5a0cf30416811ea001f06570329819840a5a063d0321818ec0c9e07f101fc81d94098a0ee702588003c01d2066d0488804cc12a2086d06ca814340e2207c88099c206c138d00e98323819540c7a09d105a6818ec0c720ce704628318c001a070f006ac278c05de02f906594003e0c8e03f903b2819841dce0655032b8194c0c7a0643031d8193c0fe209d105a6818e41bea03c1017f80be4001e0ce704628318c001a070f0014c32cc05dd000f83b2819ac0cda08c3048881c24127e08ec8000c024c000202d3016580b140cc2066303d2814620003002b031e8190c0c76064f03f88123c07f201d5020c80efc0002076504ab8194c131606eb07a4818fc01260df5002f814f4150201330074840bc1c3206c304e882d340c72000f006a800a40de608c5052280eac1582068303aa81d44098a04a7070f81b44019202b3009683874150e0a6f050d8195a00530f4903b280fe4012606c3031f8123c205e00e900ea800ac0c7a0643031d8193c0fe20a81020c80efc0002095706fa8017c0ca606eb0007803540cc6053d088381954131602f9017f804cc029a101704e882d340051) (ReplayFast.packedGroup 2 0x16d86ed8024c0002065f06e081b0c03ce05a507d04059e0126000f036881ba40002065f08a18196c1d720dc1016781b0c0056063d0321818ec0c9e07f101fc81d941e92063f04e882d340c72063503798059c009e00550674821b41f620bad04f282aec125a068703a683f5c0e0e0fe903238194c09fe065508a08405c187a0f29010f817cc0462))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb5b024b814620bab000f0049800040cbe1143032d83ae41e92063f00b383464019e00d3002c814b40d860c63033f805b40c8a0d910258812bc0c8e065500048053c1c65) (ReplayFast.packedGroup 0 0x125e17a6070f03168195c0312))))
def a3 : List (Nat × Nat) := [(0,0x3e41e20c905a02440e2034), (7,0xff07883b01920b404881f00e2034), (20,0x34019c0b0057027812208c044021802000e), (106,0x70834019c0b00570244118088043021402000e), (116,0x3841a00ce05a02c015c09104400d0020004), (153,0x4001fe0fd07a03841b20a1049024411407c), (166,0x2000ff07e83e81d80e106e03601a009c04902280f8060), (179,0xff07883b01920b404881c4068010), (182,0x2500f106482d012208703880d0052011), (185,0x7883601a00c905802a41220880438120050010), (234,0x4001fe0fd07603841b80d8068028413809204882280f8060), (315,0x2000ff07e83b01c20dc06c034014209204882280f8060), (512,0x7f83f41e20ec070835419209204882280f8060), (562,0x15500aa01900b805401e00a), (567,0xa682d013005802a8140070034018008002200c), (587,0x9404601f00f107083401920c005a024411008604001f40f207102401040700340180080032011), (619,0x8003fc1f40f807a83901bc0d405f02d00fc074), (639,0x3e01e20e106603241800b404c024410e04801c00d0050010), (640,0x15501e209804881e40e2055028010407002900c8044014008), (649,0x3e01d00c005a02c01520980440214070028), (650,0x11806a8324148098046022010a038010006402c008), (658,0x4c02100b004401e80e004001900a0030010005), (730,0x14105a0140068030010004401c00c), (735,0x2300d5064829013008c04402140700270100064010007), (739,0x3f41c20d0066831012204c), (742,0x7e83841a00c405a0244098034), (743,0x2300d5064826011808804280e004e0250100064010007), (746,0xff07883b01920b4048821c0e2034), (747,0x8003fc1f40f5079837817c07e), (757,0x60026010005802a813408203800c8044010005), (766,0x7c03c41920c005a02c013008804280e0068028), (769,0x554054022810806802a81340700300148064014008), (790,0x12808c03c41c20d5068032416808c04402140e204801c00d0060020), (794,0xf106482d012208503e81c4068010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f9034381c4c0ca606eb006d816c41cc60b8b023d8198c11d60b5506d982ed4043e064901168282a0a03031700078197c1e92063f000081944019a018b032d814f407f60187032b806040cb201930044800ac0d860c6303b28193c0c7a063b03218140413ca0ac1017f80be40d0e0713032981bac01b605b1073182e2c08f606630475836cc01720ae08280c0c5c001e065f07a4818fc0002065100668062c0cb6053d01fd8061c0cae0181032c8064c0112002b03618318c0eca050105d480bbc0fae0653034381c4405f206eb006d816c41cc60b8b023d8259411d6081506d982e020b630653037581b0c0856042f0330804840da202cb042c414060cb20fd7038481c141fd2087501bcc198c12ca02c506c340c5e001e065f07a4818fc0002065100668062c0cb6053d01fd8061c0cae0181032c8064c0112002b036181d940c9e063d031d8190c00b20ce904f2820341b2a0bad0746811d41f7e0e8b032381c441b660fd702248087c12ca0fb68066c02240056000f032f81b0c18c600010328836d40eca0f49031f8193c0c7a063b0321805b40cb603fb00668016419d209e507d382034175a0647008a8045c0e9a0fd7038383fa41d620ab50248819241a1a0a068066c003c0cbe002b00b68196c0a7a03fb004481b0c18c600010328836d40eca0f490327818f40c76064308308417c07f20eb10248806dc059602c503308198c0f4a0e2f0773836240c8e065502548128c0fc60c9501bc8421c06460649018b81c1c016200cd035981ab40a1a0a75040d81f5a06f3008900158003c18c60c3d01bc402260002065100ac8022206f3065f00b68196c0a7a03fb0361800040ca20db503b283d240c9e064308308417c07f20b390248806dc059602c503308198c0f4a0e2f06c48191c095204a307f981f8c06f2064881fcc194401060115082e40de60cbe053d06da818fc09be04fd040581054069606570011834fa036f06c3006481abc0da210fc80b6c1b0c0002065103b283d24219202d307cd8055c1ef210870830803242176105f0846841ec14b606af032a81984043e009381f783a520057000f032f800040ca2076507a4818fc1d7205b1032d80224215a018b086483e6c1ef2002b08434003e0002065103b283d240c7e019100f280b3c001e0eb902d8818440cb60089004984324216a05fb012b8183c00560645077e80c4c068a04c1019381d3405d602ef01bc81c14067d002b861e83e4a001f02cf00008194403ca0f49031f806440d8607650007802240126002b0830828cc0192105f0838819840d5e065b02998087c07f60e9507f48124408fe048705d481f5c1bfa06528007c00040ca201e507a4818fc032206c30631836d40c7a09d105a6818ec0c720159002c8003c0c8a0f75073c83172005700010328807941e92063f00c8802240126106100154024e011202cf00008194403ca0f49031f806440d86076507cd833a40cb60fa704c282eb4045e065307f482b0a00570089016781b0c1e92063f0519803240d6606af0353800aa01130001032881d9413a2015100a4836340ca5002b833081e94059e00010328807941e92063f00c881b0c18c60db503b28417c216a021f012a83fa4158a0d6905d48198c120a0653006d8301c020e002307678195c0856065a8007c0b3c0002065100f283d240c7e019103618318c02b20059033f8417c20c210650434820541c6606af02d78087c19ba008906b98191a0003076507a4818fc0c9e063d031d8190c07f207f100158024c0002065f08a1837040cb60eb9000781d3c0eaa07a703d2812ec0f46066100db81bcc21f202ef068c8034c02da114c80dbc003c0f4a066103d38194c01260001032f8450c0cb60eb906e0818f40c86063b032781fc40eca0f49031f82744169a0639031a817f400b2015503408346403ce05a505544003e01260001032f8450c0cb60eb906e080b3c0d86063d0321818ec0c9e07f101fc81d941e92063f04e882d340c72000f033181404036e0bd30461830c40e1e063502fe8017c05de066100f383f5c0a6e0d81037581464104a065500fb80514043e022d080a83b2c0e6608f906c8414660d860647003182d9a036f050100078024c0002065f08a18196c1d720dc1016781b0c0c7a0643031d8193c0fe203f903b2806dc19d2086d07d882eb413ca0abb03a683f5c0e0e0fe90323825940ca60fb708a082b0a036f050100078198c01260001032f8450c0cb60eb906e080b3c0d86002b031e8190c0c76064f03f880fe40eca0f49031f806dc202e01e7061e813fc102a0a0f079e8259401720f34827fc197c01a60269072781254148a0865032c406de0a02000f03318024c0002065f08a18196c1d720dc10167800ac0c7a0643031d8193c0fe203f903b283d2413a20645027f812540e260d8b052282b040caa06590323806dc048210468280c003c0cc6009300008197c2286065b075c83704059e002b031e8190c0c76064f03f880fe41e92063f06ed801640a020c63028c81914092a0a45032c8060c048205d5040a803440566026905458095c00460205032b80a941d8e01b7032a4175601260001032f8450c0cb60eb903b2814640c8a049507a4818f40c86063b032781fc41b820899039e8198c0b5e0965005c820a4121a0a38828cc3d240c7e0093002c8198c0002065f08a18196c1d720dc1016781b0c0c7a0643031d8193c0fe203f900f38169402da10150069821a4102a0a0f0357816bc12ca00b90324824dc19ba04b306b58087a0a030f49031f8024c00b20ddb00008197c2286065b075c83704059e06c30015818f40c86063b032781fc407f2076504e882d340c720bd3046181c3c0bfa01e702d284054162e051900408034c14660869033081acc0d5a053706c0805541616050107d683a540cae02ff017c82b3a0a330f49031f81edc0c5a0497833c8059e146206568007c024c0002065f08a18196c1d720dc1016781b0c0056063d0321818ec0c9e07f101fc83d240c7e000f00b3801641a3200d1006981754092d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b036181d940ca606eb006d816c410a6047b017280bfc05f208eb06d98087c15c6022d080a82594222e030d00e740b9e0cfe065b038980b9c0ca60473006d816c20a03031700078197c1e92063f000081944019a018b032d814f407f60187032b806040cb201930044800ac0d860c6303b28193c0c7a063b0321814040c8e09e5056080b6405fe) (ReplayFast.packedGroup 1 0x1cf833180b1418c60501033f80c5c001e065f07a4818fc0002065100668062c0cb6053d01fd8061c0cae0181032c8064c0112))))
def a4 : List (Nat × Nat) := [(0,0x1e20c905a02440e2034), (7,0x1e20b4048822010e0790388104070034), (21,0x1e20c105a02441100870388104070034), (68,0x7882d012208804381c40a2034), (73,0x8003f41e20e806782c012206f), (102,0x3c4168091044021c0e206802c0104070034), (179,0x2300d405a0260070034010006402c008), (182,0x7c83c41800b404881c40d006102c0104070034), (219,0x1700a004001e20e806803001680b004001c40d005002080e0068020), (231,0x7f03c41980b4048822010e0710340104070034), (371,0x2000d806a83401800b404882340e2060028012408203801a0080022005), (395,0x3c4168091044021c0e206802080e0068021), (444,0x1fc0c005a02b80e206e034014008203801a00bc04000e), (508,0x2520c805a02600d005802800e0068020), (587,0x4601a80b404c00e00680270100064010007), (639,0x5041f00f107083401920b4044021c10007f03401200700340180090032008), (640,0x3c4168091044021c0e206802080e0068010), (652,0xc005a02b810007f0388104070034014808001c007), (728,0x1c20dd06a83301800b4038814008804101c00d004000c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3d056980dfc13be0649044f819840ea2036303748211c0cc60159033f807e4057e0db1010f405060a8a030301fd81d940fd6034f01bf81d2c0ea209510666816941351012d8003800040ca20f49031f8193c0c7a063b0321807b403d610ad05f7819140cb6102f07ae81fac0c9610ab04468004e06060ccc8003c00040ca2076500038192c002601ed0853807ac17de065b032280d341f1e00cd83a58209a002700070325800040ca20765006680fec0606001300a88056402e900138009800040ca20c6300668038c000e064b01818151407f60db503b283d240c7e064f031e818ec0c86012d0362819fc0b96014103f580acc05ea010708328044c1f5a0a3b051e81d440cae037f020580d141ea50141863181bc40ca20db5031f818f413a20b4d031d818e40c8a002b069a804ac07f2065700c983efc08e604290173404b60026000103288318c019a00e300038192c0606054501fd81d941e92063f05258211c0ca60751034381bac06fe038101a0819242192012d0015804ac07f2012100c983a8a025b065303758192c0606054501fd800040ca2076507a4818fc0c9e063d031d8190c0fd602b3017a83e9c0226012f051d83abc006a0409032c4004e0002065106318033401c60007032580c0c0a8a03fb03b283d240c7e064f031e818ec0c860177001e81fac0566001308648172c219a012d03304004e0002065103b28033407f60007032580c0c02ee0db506318038c1e92063f02a2800f40566010700a0804bc0c7a06430327818ec0fd602f5018b8194c0dd60eaf02048196400260baf03eb819541fae01b901e94004e18c60007006681d940002065101fd8192c0606017707a4818fc0a8a00e3001e80bd4062e0db501598041c025e0653037583abc08120659034180494024206d5059a805040c7a06430327818ec0fd6001300268172407a60ccd03a881c4410f2037f01c08197c068a073103248364c18c2068b0160820b40cc503d3816d83fa414460654818bc00040ca2076501fd8192c0606017706da8318c01c60f49031f815140566010700a0808bc0c7a06430327818ec0fd6071303d3826140b860a43050081b1400260c03016b83fa4062e047701e98124e0b9205c1009b40c5e0c96063d031d83b04084a0431010f82c940cc2087901638197a05eb00010328836d401c60f49031f81d9407f6064b02a280c0c056601070097809ac0c7a063b070583efc08e6034d032f80b9c08520b75032b8354c0cc102e7832981a0c1c3601208159c192c0c7a063b00c5806440326065f00e7c0d341c15003d863181bc40ca20db50322800ac187a011500838062c030e0193001e8195c08e60a9502148194a02ef001700a8805d6149606528071c037c01b600e3032b8317c0ca500cd80038192c18c600010328836d40eca0f49031f8193c0c7a063b03218196c031610c900ab8033400b60ced086681984025a07eb0015804541f3e0107052583cca025b065106da818f413a20b4d0327818ec0c86063905d7826140caa065305d984222019b065b00038192c0eca000103288432421aa015707a4818fc03160c630327818f40c760643085d842d407f201c506f4800ac0fd603450189803341dfa032707bc812fc0982048b024181d2c0e9a065f012a80dfc131e10dd06b480bdc05fa06630177841a422220c248066c00040ca2065b08648318c1e920157031f8062c07f2002b0189818f40c86064f031d81fac21760007032581d9421aa01c7085a81afc0bbe0f7f032f8095c0bde00cd0089828ec0ba60177076e819640cc610df067d403360ca20c6307a48196c02ae063f00c580fe4005605ef032f817a421920db50724841740bc60175077f819640cae0089817a827f200570645035f82ce2000f0c630000819441e92063f0327818f40c76064303618001c0fd6064500f582ce40056065b00c583e6c02ae03f88015c318c00020651031e8190c0c9e063b000381fac0c8a01eb036182ce404c6011500698020c187a0db503b283d240c7e03fb075c800ac147a0a91032b819840f4a042b0044814dc0cbe0191016783b3201330ec90284402260cc2042b03d281b0c0ca20db5029e81054099e0509076581d4404260e630787400ae022a0c630378819441b6a0059067482a5c0ca60151006d82a54001f003d00834001e0002065103b283d240c7e000f032f80334092601eb0856819140cb60007002c833a4101a0d1f05d64001e000206510066807ac0c8a076500078197c092610870324835c4215a065b029e80fec03b601e101058083c040a0089001581b0c18c60f49031f819340c9e064303208205401a202b3006780464025a0a3d032b81054000e009903298036c0d0601210092816c40daa0853023d80bfc05f201cf06098198c116208bf0459822ec10ce066501738114c088e097f032c40b9e0cc60649032a8311c023a01c1021f822a4054a08b90377804fe13360668804cc196c18c6063f03288205401a20a3d032b81054027e0119029e80fec0926076504e881c4c0f4e0ba906c5810a418ae0ac106c783f5c0caa047b03238254c039e066300e08256c026a0099007f828ea000f065b020a814f407f606c30000819440eca064f033f80b9c1c66000703d38170c08520c5701e9811ec0f2e05c10172c0f640eea0cbe8003c19fc0cb60415029e80fec0002065107a4818fc0c9a0641031c8194c01b605b10418811ec0b9201cf03318249c12fe08a90267823ac0cc2000705ab4073e0cb60651031e82744169a063b031c8112410ee0659084b81952019b008900158003c0cbe0c630000819441e92063f00668062c0302018700c98196c0cb2065701fd814f4062e0501033f8073c08920b8b072f83ccc0b6101cf80008194418c6002b004483d240c7e00cd00c58064c030e0657032d80fec001e065f029e80c5c0a0202e700c0819640d860765031e82744169a064f031d818e40cc602c500e781e9c0b860429072f80f4c11d60447021f8170403ee0cbf03cb8131409220645080a83be4043d) (ReplayFast.packedGroup 2 0xf7d0193812fc098204b7025d812440e96074d07b68197c06fe038304c7840e4014602f7017e8227c06be0663039181aec1f8e010701178075c022e0f73087083f5c05dd017786e0802940cbe06450248840ba0283000103288318c01c603fb00968001c0de20db503b283d240c7e064f031e818ec0c860eb901818151402820645035f802ac0142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6bf0054802840cbe0ab507bf81d2c1f1901d78000819441e92063f0003805dc0c960141032d843240626063d03218193c0c7607eb01a48055c0316012d0631836d40eca) (ReplayFast.packedGroup 0 0x5eb))))
def a5 : List (Nat × Nat) := [(3,0x3c416809104381c4070034), (7,0x2900c80340140092044010806402a008), (9,0x3c41c20c10488238118088), (21,0x12805a02a00e206802480e0068005), (30,0x8003841a00c805a02a014008703881a00a004401c00d0042019), (68,0x7b03781ae0d506302dc10e056), (76,0x17808003f41d80dc06a82f010007c03c81a00b0038), (102,0x3a017a0b805802a410e028), (113,0x7883841680910248114068005), (150,0x3c416809104381c40d2034), (159,0x6ef03901a80cc064), (160,0x7883841820b4048821c0e2034), (186,0xd005a02c01400910438130068010), (187,0x3c416809102080e4068019), (231,0x10007c83841b00d006082c01520a004902280c0040), (235,0x7882d015209104381c4068028), (345,0x8003841a00b405802a41400590248100068019), (370,0x1de0ea06f832c18404a), (371,0x29810007083741b00d006602d014006c0280110068005), (378,0x3c41820b805b82d01600a90530244110071030814009204001c80d0052019), (585,0xa703c41be0ce06582440e206e028013c02200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c503ab401d600020651031c818ec0c7a09d105a68001c11860655007882f4c0e660643032781fac0c9606c300a4805040cda0db503b283d240c7e02050107807b403d60bef01918421c0c92002f003a8235411ae08cf0064820541aca0135009c8011c146206cf005981b5c1f0a015785a582d1201ff0643031d818f40c9e09d107a4818fc000e0bd303258056c0e6607eb01fd805040e1e066d031c82d34118600010328836d40eca0157079e808d4050a0815010a8034403d610ad05f78075c064610870324800bc00ea00430023828c403020193007f8040c1f0a0657032c8235419a6044707eb8194c08f60d6f017740a16059602c5077481982042b0f4900008050402920643031d818f40c9e09d1031f8001c17a6064b00ad8055c1e7a0215032f814f4046a06c301fd81944102a022d0142841840316018100c38064c0cb206570223811ec1d82042f02158087c0cc20cdd03688210c09fa04d9027083492042b064b0328808540c7d023583258052402820001032883d240c7e01f302488197c042b0191016784184102901578321818ec0c7a064f04e883d240c7e000705e98192c02b6073303f581b0c07f601410387818e4169a08c30000819441b6a076500ab8353405c20d2d02598172c0b4a05c502d580bfc05f2033303ec828340e6e030f052e81c8c07c603e503b8803dc07960cb903298075c170a047b00f98102c1cea065680ebc14f4097e089880abc190c0c76063d0327827441e92063f000382f4c0c96015b03f580fec029201410387818e4169a08c303b28191c13460157016780b2c041e0207032f8198406f2049107734055e0c960157031e8190c0c9e063b03f5818e413a20b4d00038230c0eca0bd3038780fec0c8e09a307a4818fc02b607330361805040002065100eb8081403da01eb04a9801c4064501d783258055c028208150323805240002065107a4818fc1b0e01f908308198c1392019100c081f940cbd015b802c8355202af064700a4805040c72063b031e82744169a00070461800040ca20db507a4818fc12ca00b90058827240c9204df0277813c40cbe0bef032c82064059e0b5080a4c0504000e0bd30387818e40c76063d04e882d34118600010328836d40eca0f4900ad8084c0422015700a88052402b202090106808540cb60653032a81e9c16d6017703258075c101a0d4d017f80be40e460235017e83cf405e902fd811a827440002065100a481954000e0bd300ac83d240c72063b031e82d341186014100ad8084c04220151010480834042a0157032d8075c1a9a064706da81c3c0ca607a705b5805dc0c96063f05668195c030e076503278190c1d760679081540bd60c8e064f031e818ec0c860965005c802c40a5a04af0813827240c920bab062b408d613a200010328805240caa000705e9805641e920639031d818f4169a08c300a08056c0426021100a880824041a021500ab8196c03ae0d4d0323818fc1b6a070f032981e9c16d6017703258203400be0765059782b340cae01870322839bc227a1037028c83cf412ca003107918272203af0db503878194c0f4e0b6b00bb8192c159a0657031f818f413a20b4d0327818ec0c86063903f582d0c0df606450219810c407aa066103688075c00be00c900688034c1b7a0a3080ebc36d402ee064b033081b440c8a0765031e818ec05da09dd075383f5c05be03dd01ed8191c1f8a0283073781c8c0a5a07ff079e802e403a70503028f405de0eca064f031e818ec0c860eb901818151413da0cc904ee81fac1fae02df0323819141cde0b25078280e020283000705e981c3c0002065103b283d240c7e064f031e818ec0c8601770325805040c8a07eb01a781ccc064204c100e98055c02b209ed032d4074e0282063d03218193c0c76064503f583d240c7e017703258001c17a60733073f8197c03a6076f033080b1c0c7209d105a68230c0eca070f01a780c84098204b7025f8028c1dc209a3035d80c9c0c92030b018a807cc03ae065b0181830c413be05af01b18198c03f20ba505e14075e0282063d03218193c0c76064503f583d240c7e017703258001c17a60733073f8197c03a6076f033080b1c014606490000819440322076501a780c840906048b025d812dc098201f3025f81c3c2276103900eb8198c13e6066303b681cfc0ca20db50327818f40c760643017b80dd4164a09b90275813bc0f02065903ea8289c1ff901d787a4818fc0c7a06430327818ec0282064503f581d9402ee064b01a78001c17a607330190813040e1e1039089d839fc0cbe01d303b781984058e04b7025f8028c1dc206bb000081944032204bb00f982f0c2226022f011a842e203a70f49031f805dc0c960141032280d3c0c7a06430327818ec0fd60765000382f4c0e660321025b812fc1cfe065f005183b840d760327032480c2c062a0001032880644097601f3038780dfc0706098f03ab80c1406060365033181a74179a065b0161807e40122015701148074c178610e302858198202830f49031f805dc0c960001032881d940d7e00a90055802840cbe053f002880dfc060a0303032d8055c1efd005183258001c17a6070f0000819440c7a063b03b68014402ae015100a4805640cb60653032a83324025b02df070a401460c96076f0330814fc0c9206bf00008194403d60639031d818f413a20b4d00038230c1b6a076507a4818fc00a2065b01fd80c0c13be0e0b044f80d8c0326040f033181964057e0bc3002bc03cc15b50051832581dbc0cc2053f032481afc0002065100f5818e40c76063d04e882d34000e08c303b283d240c7e10d507bf833b400a2005704ef838f4113e036301b08018c0cc60b2505e181a341e8900078000819441b6a076507a4818fc18c600070096805dc0c960141032d8062c2192015701a48075c0c8a06bf005480284187a065f07bf833b40076005b07c68301c0ea2084903294075e1e92063f0003805dc0c9600010328805040cb610c901a48055c0eca064f031e818ec0c8607eb018980bd403ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70f06da814f4016600d1008c84184145a010b00c8806040326065701ce81964122e0f8500238075e005e06490273821520167053d0321818ec0c7a064f04e883d240c7e000705e98192c02b600ff01fd81fac0caa0fcd003a800040ca2063905a68230c01e207330361805240282070f06da81d94019201b7035981b44045e0661051681e940cae) (ReplayFast.packedGroup 0 0xb3831c82d34118600f10399805240282))))
def a6 : List (Nat × Nat) := [(3,0x1e20b4048821c0e2034), (40,0x3e41e20bd05c02d012207102000d8068029), (43,0x17106401a00b00570280124010007), (58,0x3c419c0c005a02a412207103480d004000e), (89,0x2bf03e41e20e807083201800b40548260124091045022010c08504001c40d004f02480d0040019), (127,0xf1070833c1800b405482440e2034), (150,0x38419e0cd06082f4138092048823c11404c), (160,0x1e20b404881c4072034), (164,0x1e20b404881c40a2034), (171,0x12805a02a00e806801e00e0054014004), (173,0x2bf03c41c20c2054828812408a0428104042019), (187,0xf107083681a00cf06082d012208c03701a00700340180040010007), (233,0x8003fc1dc0de05f02ec0fc07b), (235,0x8003e41d00d806b82d015207801a006402e007), (322,0x1e20e8068033c1680b004081c4082034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64704dd8018c012e011500198042407f200f10079819dc1f360ce9032a819641f7a052d05758103c00bd0033803a819140002065106da805040c76063d04e882d340c7201eb00348191c137600d3011383d240c7e076500038230c17a6070f01fd80034009e0033032581b0c0292018b00c88061c0326065f032b814f4036e0a6f06748133c1aea06608034c00cc001a00010328801d40c8a01eb032580fec02920141000382f4c0e1e0639031d818f413a20b4d046181d941e92063f00658089c01a6011500348062c0322018100c98197c0cb2053d00db802cc19d207fd03314032e0066000d00008194400ea064500f58192c0d8603fb00a4805041b6a076507a4818fc0c7a09d105a68193c0c760643031c83a0c137607b704be80c6c0196019100c38064c0cbe0657029e829bc09a204cf026481984170607dd03a180cdc12820371055c819540cc6022d06514032e028200010328836d40c9606c3003a8191403d60e4f035583a0c0f6e031b04be818ec0c7a09d105a6818e413760033000680fec0292000705e981c3c0eca0f49031f83d041d220ab90064821a4043e0ce9066e82774066e065503a1807dc098a052d0331400ce001a00010328801d40c8a01eb032581b0c07f6014900a08001c17a6070f031c818ec0c7a09d105a68230c1b6a076507a4818fc097e04b700198197c195a019107a083a4400be0647003483a0c0f6e097d072782cdc1b7a031b033e82ae4019606ab008481f64043e026b016e8095c16d2029d019f8198c01ff0f250658401a6022a00fe802fc19440c7e065f00c8819140c960db5031e82744169a063b031c826ec1a6e008300408045407f20069062e839241f360ce90744803cc0cf608eb0022826c402ca06568019c12ec097e000d00008194400ea064500f58192c0d8603fb00a480504000e0db503b283d240c7a09d105a6818ec0c72047f0243800cc0c8e09bb01138034c00be01f9005c823dc043d005f831f819441b6a0639031d818f413a20b4d04618192c0d8606470322807ac1376008100348034c0c9e064303318042c00be03f900648061c0d6606d1085b8195a02170663004b8089c0c8a0639031d818f413a20b4d04618191c00c601eb032581b0c17a6070f06da80bb41fae0e8706828196403f6040f022481954203e04748034c191400c6064b002c8000c1fc60e328027c19141b6a063b031e82744169a063900f58191c137600d3004b8018c0c9606c3032483e541aee0afd07eb833a405d90033825b812fc001a00010328801d40c8a01eb032581b0c07f6014900a08001c17a6070f031c818ec0c7a09d105a68230c1b6a0f49031f800cc21920e83008a803fc0166018100c38064c0cc60659032b8112409ba0d4b05c5811d40a3a07670085400ce096e04bf0006800040ca200750322807ac0c9606c301fd805240282000705e981c3c0c72063b031e82744169a08c306da81d941e92003303318013c045e0115008c826ec0f6e097d072782ae4063606ab03ec8087c05c20d5e8027c19440c8a01eb032581b0c1b6a063f031e82744169a063b031c802cc137607b704be8393c06360069033e81aac0d2a0a2d00848195c0316018100c981964009e0473023d80bfc05f2043f064e82d52009f064500f58192c0d860db50326819040c72042b021781984027a0ca3014782a9c04fa004f0600404f60c7a063b032a83a342002010b817c820120167064b0361819440c7e0227006980a0c01fe018b00c08061c03260657005983b040856042f010f819840da207e90579402ce0c9606c30239811ec00be08eb0064807dc1e0d003380598195c082a0033008a8042a006700b3032b8105406e200010328801d40c8a01eb01fd80504000e0db503b283d240c7e063d031d8366c1b4a0033016e81cdc03160181040283c8202170371025b812fc001a00010328801d40c8a01eb032581b0c07f6014900a08001c17a6070f031c818ec0c7a09d105a68230c1e92063f01138034c01fe018b00c08196408920f2505c5811d41d82005f010f80a84102900ff8328836d40c7e0e4901fc803c400b20ce904ee81952016700010328801d40c8a01eb0325805240282000705e981c3c1e92063f031c8061c0066011501fc8327c00b20ce904db400ce0c72063d04e882d3400ea000100a4819440282064b0361836d40c8a01eb074883d0409be0371025b812fc001a000703b283d240c9e063b03218366c0f6e097d072782cdc1b7a0da5016e80c6c019606ab039c8087c129602a107928148c196207b1019e4003600020651003a8191403d6064b0361805240282000705e981c3c0c72063b031e82744169a08c306da83d240c7e064f032180884059e02cb01628197c0cc206630006812dc08fe04870492829dc1a960657032c8061c01e6003100848044c022a004300228366c1d0609bb067483e1409be06470660833dc1f81000d832580b2c0cc207a501628198c059e065f01038088400020651003a8191403d606c301fd8052402820639031d818f413a20b4d00038230c1b6a076507a4818fc050a04c507178195409520647007880034197609bb0031839bc022a013d07438234401620a2d009a8196400660649032b8113414e50075832580fec000e0bd3033681d940c9e063d031d8190c0fd60733007f801d4044202cf016580b140cbe06610331812440f4a04c50717812a401d205a501918421c138100758321818ec0c7a064f04e883d240c7e000705e98192c02b600ff01fd81fac0caa0fcd003a81ccc0d86014900a081c3c0cda00010328836d40eca00b3025f812ec0922065f00c884184216a10650064828cc04aa06b30356819841ad20fad07198142405f20e050074402ce0c86063b031e8193c13a20f49031f8001c17a6064b00ad803fc07f607eb032a83f3400ea06c300a4805040002065103b2802cc0cbe019108308417c146601b7029b8198201670643031d818f40c9e09d107a4818fc000e0bd303258056c01fe03fb03f5819541f9a00750000802cc0ca1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x113008a8010c00be0069832281edc0d7e0f39088a8313200bf07eb0399839fc0b4a0d548027c18f413a20b4d031d818e4166e06448019c003406060141000382f4c0e1e064f031e818ec0c860d2d04db81fac1e5a06448006c0fec02920141031c818ec0c7a09d105a68001c118600010328836d40eca0f49032581b0c00ea064500f58003400d2) (ReplayFast.packedGroup 0 0x2fc18fc0c9e0643020a8103c0cae06590079800c4145a))))
def a7 : List (Nat × Nat) := [(6,0x3c41c20c005a02440e2034), (25,0x2500f1070833c1680af04881c40d0034), (39,0x12805a02a00d004901c00dc068030), (47,0xafc10007c83c41c20d906403041680a004c024812208a04302140e206802c014009204001c00d0010007), (52,0x9404001f20c105a02a014009204301c40d004902000e0068008), (127,0x8003fc1dc0e105f02dc13c09804b82180fc016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5180008274419b6015d07b5819441e92063f0325801641dde065f024780b4c0d8a0ddb035381ab40032022300408033c036e075f0727400ce102e000d80e281ab40fbd000784e88000419b6064b01698376c1e92063f002c80574115e0eef032f8198c0a520f6b032881b141dc6022300678087c01920815066e8388c1e7a07e08000c3d240c7e00010328805040292000d032d842b4031600070325805b40d860b9d07cd8197c20c210bb085a8205414b600c900e28071c04aa0257014f819840d660de906b48436a000f00010328800340cb610c907a4818fc031610ad00a4805040eca10d500198197c00a206c307cd841842176105f085a8071c04ae0007014d80a7c163a021e8003c01440002065100068196c215a0033032f805041e92063f00c5843240eca10d500a483e6c216a02570307842ec038e0639031d818f413a20b4d00038230c1b6a0663005983b3c095e0c7b0084401460066065f00068196c00020651086481d9421aa0f49031f8062c215a014900a08001c1b6a005101a280d040c8a00f50331814bc027a0ced0866823a40cc2073f0374836941e4e01d10131841f402320256809ec198c0c8a065f031f819440cb6018b06da80fe4217610b506e48366c1b4a01c7012b8191c065a011985b4802ca01eb0639031e82744169a00010328800340cb610c9002880d1402920141032281afc1b6a0f49031f8062c215a0e9100198197c0eca10d5007a80c1407f210bb085a82bec038e02570085c1aac020b029b010f403d60c72063d04e882d340002065100068196c2192005101a28052402820645035f836d41e92063f00c5842b41d220033032f843640eca10d5000382f4c0e1e10cd007a8198200a30033032f800340cb600010328843240eca10d507a4818fc031610ad00a480504000e0bd30387836d40c7a09d105a68193c0c760643031c8014419da005b0866819841f12103903f5819140d7e0e9100658198c01eb0ca305e181954136e06468065c14bc13e500b38331814bc06c60b7a8028c00cc0cbe000d032d800040ca210c903b2843541e92063f00c5842b402920141000382f4c217610b5086e80714038e0255012b82da400a204c101f7812f41f160655032b8309422550051832d837a400a2052f029c8198c016606608028c35a40cb60de90387801440166066103d283caa0167065b038781d941b720c2508888194c05de005f83d382d0a00a30765031e818ec0cc6036304c782d7413be052103a981dbc05ee0661059281de4221d003380068196c00020651086481d9421aa0f49031f8062c215a014900a08001c17a60db5031e82744169a0639029f80d1c00660645035f83a440166005f002881d4c0d66076f08488418c009e0661067680744050606e904ef841f41da6021f01b180a540cc500b3800081944001a065b0864842b402920f9b08674014600660645035f800040ca2000d032d84324068e10ad00a4805041e920051002fc19140a7e063f03288062c1b6a076501c183e3407f20f388019c00040ca2000d032d84324068e0149000382f4c1e92063f0327818f40c76064303f581ccc09220e7f0851817840bbe005107c683dfa001b000705e9800040ca2064f031e818ec0c86000d0019807ac17de064503f581ccc1cfd003380068151406060eb901fd80524028200070000819440eca0f49031f800cc0316019100c08061c032602b3032f819640cae04750322801a41d1a0a5902248089c1e6d003380068151406060eb901fd818f40c76005f032f800cc059a02c70160819840cc607a503b7827dc06b6036b03e082bdc08ed0033802f800340a8a030301fd805240282000705e981c3c0c72063b031e82744169a08c30000819441b6a0f49031f8193c0c8600b303f581ccc13da113b00198032c044a022f00848041c0cf605b3002283e14122d00cb83628087c1d1e0b0b035a83b040ca604770566801d6081204208019c1d94000e0bd3038780fec001a0303031e8190c0c9e063b005981fac05e20fd7002f815141d72014900a0818e413a20b4d0461800040ca20db507a4818fc19ba00cb01bf80d140c92002f00198392416ee026b003683c0c21810033800680c0c1d72076502a2833740196038101fd8001c17a6070f031e8190c0c9e063b005981fac227609ed003a818e413a20b4d0461800040ca20db50078803cc01ee0655047580fa4006609b1023b81dc40c8e065700fc8198c12be0725021b8212c01db0c2f03304032e0eca000705e981c3c07f6000d0181818f40c86064f031d802cc0fd602f107eb844ec13da005f032f815141d72014900a0818e413a20b4d0461800040ca20db507a4818fc0ede06610065803b41c920b7706a8809ac00620649012a81964068a0c2502058382a01db0303031e818ec01e200f3007b8195411d603e9016f811dc0ee20b248065c1cfc0b4a000705e981ccc0c7a06430327818ec0fd6063904e882d341186076502c980c9c068a03730324801b4066e06468059c01d400be065f00068151406060eb900a4805040c72063b031e82744169a00070461800040ca20db503b283d240c8a08e906e481edc0d7e0e91003d83ce40e7e0647003581aac110e0336803ac017c0cbe000d02a280c0c07f6014900a08001c17a6070f0336818e40c76063d04e882d34118600010328836d41e92063f03268193c0c86064101138020c022a026301fc80424020e0255012b803c401e6067b007a835a40dc206ed0475801141f0a068f00b28195c168a039d04d88094401da023d047284324227605ff031983314047606e703f58093c161206bf03224017e001a0545018183ae402920141000382f4c0e1e0639031d818f413a20b4d0461800040ca20db503b28193c0c86005f003a8191400d201150084803c401e60655032c82e84219205ff01a38014406fd007582a280c0c07f6076503f580d340209006986da818f400d1005f80068151406060eb900a4805040c72063b031e82744169a0007046182f4c0002065106da83d2400bd) (ReplayFast.packedGroup 2 0x104e88336c02ba0f6b03288046405a6005903628376c006601c706f4807341dc501198327818f40c760643004f80294014e00f58324819140167075f06894001e1e92063f04e88000419b6064b002c83bbc0cbe06630294805741ed60651024780b4c0d8a0ddb0327818f40c7606430003837a40066046b02368014410d200cf07068208c1bb1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x823041a4001e1e92063f04e88000419b6064b002c83bbc0cbe06630294805741ed60651008c80b4c000e0b5d009e8118c08be005104348033c1dc5013d87a4818fc0c96) (ReplayFast.packedGroup 0 0xa3))))
def a8 : List (Nat × Nat) := [(0,0xf105a02440e2034), (3,0xf106002d00fc07103401840b0034), (6,0x70024010006102e01600a003d0180080022008), (25,0x1c00c004802000c205c02c01400820380180080022008), (40,0x7883a01b00d506683241840a90510248114048), (47,0x3c41b80d0066822410a04c), (52,0x25010007c83041680a805002180e20680248100070034), (58,0x7c03841be0d906a0320130058), (89,0x1e20c906102e016e0a90510248114028), (101,0x3fc1e20c105c02dc140040), (118,0x1f80cc06402d00d005802a80d0022008), (122,0x3c41920c205c02d014409204500d8068028), (130,0x2e008003f81dc0e206c034017c0a0030), (133,0x2e008003f81dc0e206802f8140060025), (140,0x3c41920b402080e4068019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63d05a68193c0c760643031c82fbc1046032302fe81cd4118a08f50124839c204d301c70331805240ebe018b00038196c0a5a064b07a4818fc13a20001066d8034c019e08690368819840f4a04c502548088c04a2005900db81acc102a064f031e818ec0c8604310735814241afe078505f78208c1131025184e88000419b603fd00a783b9c0ca900d380c58001c0cb601c70331814b41e92063f04e88000419b6064b002c8376c153200d303298053c18ae023582578195202930f49031f8274400020cdb0325801640d8a014900648033c1c1a02110069405260c8a018b00e38198c000e065b03258274400020cdb03628376c1e92063f035381ab40da2066100a48084403d601e70069819440cbe008101fa8106400fa023503788318c10fe0a85032b8312c13b6023b81a180d52046b064500f38197c040a0007032d83d240c7e09d100008336c0c960059031e82d340c760639046183134046a0e1080a4c192c0da20661035681914038e066300038196c1e92063f04e88000419b6005903628376c0c9e063d031d8190c0292097d00aa80564029e00810329819440caa001d06c0812bc218e06f301d08226a031701c703318001c0cb60f49031f8274400020cdb0325801640d8a064f0321807cc0316015500ac8194c0ca2011902448125409020e0d0809821a40cc206b305c34071e000e065b07a4818fc13a20001066d8192c00b206c50327818f40c76064300e38084402aa015900a7819440caa0119011d812dc092a064507068404c141e08150330819241e7a00b906c08191c0de6024f818c82b720477023b032f83d240c7e064b04e88000419b601c700ac8194402320155032981e9c029e065500038196c07fa0211002c81b140c9e063d031d8190c049e075f041183c7c032a041302068195c0cb20b5b01208198404ae05370773809a4170a0de08127c3d240c7e064b04e88000419b601c700ac8194402320155032981e9c029e065501088001c0cb60059036283834202608150330802e40a6e0b850323408ee1e92063f03258274400020cdb00e3805640ca2011900aa8194c0f4e014f032a80844000e065b002c8193c0c7a063b03218123c0a7a041905c283ed40c8e0823005c83834102901c780038196c1e92063f04e88000419b6064b002c81b141bb6064f031e818ec0c860639006980254019e018b00e3814f404760dc1004f80294014e0119032481914042a065103af821440f7a06a1033081e94047a0657084f81ccc064a084f018a8191c18560090811ec10541895023b80038196c038e053d00c58034c019e022307a4818fc13a20001066d8192c00b206c506ed822bc10d208150368802d40172066103248191c0f4a0b85032a807dc043e0235032280d2c0429023580e881d6c0f4a053d03278190c03d60d9f03288129c095a041903f1829ba042b00b90323802d40c92030b03ad83cf40c9e06430427839640e7a073504ca831ba03a30e1900f281942038f018b00698033c04460007032d83d240c7e09d100008336c0c96005903628376c0c9e063d031d8190c0cbe0dc10519822bc10d20815033081acc1e7a00b5005c81e940a6e0649032382e140eb6065500fb8087c03ca0bef00f380fd40c8a030b041180c8c0bfa073d039a81bcc06720e6b087c4062e01a60f49031f8274400020cdb0325801640d8a01f300a48125409220651032f806441b82106480a4c274419b6064b002c8376c1e9a06448069c001c0cb60f49031f8274400020cdb0325801640d8a0ddb031e82d340c760639061482a64135e0f5904cc800640c8e06530639819540d5206ad033f81d6c0f4e0ce70631819cc0cea067700a48131403e600d3032f8123c09220e61052f8191201a701f307a4818fc13a20001066d8192c00b206c506ed8370410d200d100698383400860a31003f8124403220ec7032b4052613a20001066d8376c1e92063f03258016413320639031e82d340d8a0019033f8339c0ce60a9903298001c0cb6053d029b8197c0cc20dc1068c8034400860a3100c88195c0ca2042907714001e1e92063f04e88000419b6064b002c81b141bb6063d05a68193c0c760643031c805741dde02d307b58197c0ca2048f008c8001c208a014905558266400320f61035481ab40cfe0ee504348339c118a03bf0069819d41bde0823003e40526000209d1066d805741ed6065107a4818fc0c960059008c83bbc0cbe02d306ed8001c208a048f03628193c0c8601cd006783d44102a0661005a802e40f4a053303248191c14de04cd02678131c0cae0b8300c280fd407d6013d884781952000f0f49031f8192c000209d1066d805741ed60651008c801641dde065f024780b4c0d8a0ddb0331814a4027a0149033081e94000e016d082183d5c08320f5a80b6c000413a20cdb00ae83dac0ca20eef032f8123c0d8a0ddb07a4818fc1ec20f4a8003c05240cc2000104e88336c02ba0f6b032883d240c7e064b002c83bbc0cbe02d303628376c099e0657000383d8407ea03f100e681f340ca5000787a4818fc13a20001066d8192c00b20eef032f805240cc204cd03218198c0c9e04c7048a8133c0cae07a5009e8001c040a052900ae83dac0ca20119024780b4c0d8a0ddb031e82d340c720f4b05c183624009600cf0322801040192002303568384419cd01498003808141e92063f04e88000419b6064b002c83bbc0cbe0663029480b4c1bb6015d07b581944023208af0362818f4169a063b031c81b4414b6106f01168033c0ca60c2907ac83d840f4e064700a0c1d6c13c1013d87a4818fc13a20001066d8192c00b20eef032f814a402ba0f6b032880464091e02d303628376c0c7a0b4d0327818ec0c86063900c7805fc030a0659032b8137413b604fd03308314409a204c9052d80fc40f4e0b83006780146185206468003c198c1e92063f03258000413a20cdb00ae83dac0ca20119002c83bbc0cbe048f016981b141bb6064f031e818ec0c86000700c7805fc030a0659032b8137413b606610628801442025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d100008336c01a600cf043481b440cc2025103d281a84012a02230296801640d8a064f0321806dc1d2a04c50258812a40946064706b3800240c92008f018a801e404d2028500e880d2c0fc60cfe8142c194c038e066302548001c0cb6018b00a481d7c0c960f49031f8274400020cdb00698033c10d206d10330809440f4a06af03598049c0a5a) (ReplayFast.packedGroup 0 0x6de16fe0656803cc001c0cb601c703318062c0292075f032583d240c7e))))
def a9 : List (Nat × Nat) := [(3,0x1e20c005a01c40c2034), (40,0x2aa04401680ae04802280a00340100044014008), (60,0xf10680300168080038813c070034), (105,0x8803c41800b405802000e2034), (158,0x5801c00ce05a01fc0c20580280104068020), (160,0xb804001e20ee076034015e08003701b00a0030), (164,0x7883001680a804001c4070034), (182,0x11007f83f41e20b40388184068020), (197,0x3c41d20c005a02000e2034), (219,0x2980d406602d00e205c0268124068011), (227,0x3c41800b404001fc0e2034), (232,0x1f20b403c81c40d2034), (266,0x1e20e805c02d015207f02080fc068028), (282,0x1fe0f107782d009c034), (285,0x7c83dc1800b905a02a0130038), (286,0x3f41f20e80708354170078), (295,0x3b819e0be05b82bc10e02e), (296,0x1fe0fd07883a01c20b405801c40a2034)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb85078c82e8408a606470885819641152006101588272a014f009f0331801e40a7e076304e88000419b606c506ed818f4169a063b031c8084402aa015900ae8053c02be065303288196c0caa07a70247840ec083204c505c283ed40c8e00a7006280bec14220209023d80884078e087f01eb84062044303cf01d780f9a041306430327801e40a7e076302478194c0f4e0ca10262812ac14360657031e818ec10460645020c8386413a20001066d81b141bb60f49031f82d340c72045d01ec82d0c0fee07b30379823140d0e038f01c582a3c004607ab053283d7409f500c580538193c13a20001066d805640ca2103b0321801e40a7e014f032a81d8c02ba065b0247805540ca607a706508057c098a04ab03f1819840c7a063b020c83ed410460b850323808240422021307a4818fc018a0f1903fd8442c07be03c701c580f44221900a783218193c13a20001066d805640ca2103b003c814fc029e065503b1805740cb6048f00aa8194c0f4e0ca100af8131409560a1b032b818f40c76041907da8208c0c8a021106ed83d240c7e0b4d031c8016400ba0993070583c5c07b203df07ae8332c078e0dbb01c7834d2013f0079029f81d8c13a20001066d8027c02aa015900a78057c0ca60651032a81e9c091e0888804fc029c0cc20079029f81d8c13a20001066d81b141bb60f49031f808840ca20f6b032d8027c00b2005d012880a14053a029b01f98194c0d02001b061b8002c1fea0646814ec18f40c760449022183e8c1b42065907ae80d34068e038100a481922053700a70330808840002065107b583d240c7e09d1066d8027c00b2005d012880a140cb60079029f81d8c1bb6063d05a6818ec0c720993023b826c4083a040f032b8196401de029b03d38109408660e2f04af8191c102609df061b8353c0c8a0f5d01a381aa4118a0d0f032440a6e0ca20ddb032982ca4052b00d7042640a160cb60651003c814fc0ec609d100008336c1bb60f49031f8195407da044f025783a3413620c5702628195c0ea60c2f043c807ac0c89026983238274419b60ddb061b807ec00120d4f03518421204a30f49031f8274400020cdb004f801740442065107b58196c00f2053f03b181b141bb6063d05a6818ec0c7204c102488191404a2036301b480db40c9206470050805241a220061032c8025c04d2040f05d08195204d306c5061b807ec177d0251802e80164070209df06d0813dc1325009f8000808840ca20f6b032d801e40a7e09d1066d81b141bb60f49031f818f4169a063b031c82a64135e01c703298195418e601f302488027a04430079029f81d8c13a20001066d81b141bb60f49031f8123c0442005b051b83d841eb20acb032940886091e0079029f81d8c13a20001066d83d240c7e063d031d8196c07ea041900c58071c00b2005d04c98382c1f7607bf06d080d340702087d03228257c190a020783928212a038f007903b18274400020cdb03628376c1e92063f054c83d6418ae065280c5c196c07ea007904e88000419b60f49031f83b8c00ba087a8053c01e40a7e076304e88000419b606c506ed83d240c7e063d031d81dbc014e0059002e8016c07020b2d06e78196c06b6036b07ae80d340c9207c1042b81964018a014900b6c0fd410f501498322818fc0c7a09d105a6818e40ca201eb00c083ce40106011504538201c021200d3833883c72018b065b003c8274400020cdb01fe8056410f606508053c01e40ec609d100008336c02da065b0053805641ff202508053c05b40cb609d100008336c1bb60a990329810c407e607a5003c814fc0d8a0f49031f818f4169a063b031c826bc1eb20f4b0771819541b1201f303288027e1ece044f072f401e613a20001066d81b141bb60f49031f818f4169a063b031c8192c00b20007032d801e4042602cf01658083c058a065f03308198c0f4a009f054c826bc1eb20653032a831cc08620d89077182e340ca2041d07b34027e013e064b003c80b140cc602cb033080b3c0cbe020f010980884000e065b07a4818fc13a20001066d801640c9e064300538123c08fe0487032884194124a0187053b8195a014f0f49031f8274400020cdb032580164000e065b003c8084c041e02cf032f8027c014e0081002580b140cc602cb033081b141bb6063d05a6818e4018a0645074181edc1daa04df06738276c092d00c587a4818fc13a20001066d8192c00b20007032d801e40426020f01678197c013e00a701628198c018a0aff0324403160ebe0f49031f8274400020cdb032580164000e065b003c8084c041e02cf032f8027c014e02c5033180b2c0cc200c5006980fd40ca2018700c08195c14a606588069c033c012a009f0325801e40596066103d280b140cc602cf032f8081c1e92063f04e88000419b60059036283b9c1c5e06550323800241e9d00c587a4818fc13a20001066d8192c00b20007032d801e40426020f01678197c013e00a7002580b2c0cc207a501628198c04420ddb031e82d340c72106506f68333c0cae09db0287829da014f0419020e84192013f064b003c80b140cc6058f01678197c0596022100038196c0afa0f49031f8274400020cdb002c8158c0d8a009f00528029c018a055d0324819141cb60491072e401e6000e065b07a4818fc13a20001066d8192c00b206c506ed818f4169a064f031d8190c0c7201c703318062c00f20dc1004f80294014e0119032f819240c8a098d032881d7c082a040f00ac8034c0cae0659084f819b40de20733067380c94109e0031007980c540c8e0003046c401e6031601c703318001c0cb60f49031f8274400020cdb0325801640292075f00698012c019e01110093821a4102a06b3035781b440d9606cf03308094404d20ee7003c8195204d3066103d28192c1e7a0007032d8198c0a5a0f49031f8274400020cdb002c80fd407e604b90328806dc0a120269032f82fbc0322105c8134c194c0cc2066306ed818fc0c9e064306bf8133c09b6065704ce828c4172a045503488364a036f0653021c810ac036d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1066d81b141bb60f49031f818f40c760643032081e9c098a0cdd07ac8016400ba005b00268014c0cb6018b020c82a8c1d8204350212810cc13260e0b0330830441eba034d01a380afc118e06450324822c4117e101d010481954038208a9015e809f40d6606ad01c0830dc12ba06468104c19240cb60663003c814fc0ec60f49031f818f40c76) (ReplayFast.packedGroup 1 0xa16000a08c3067381bc4187a087f087d8262c0cae02e70216804ac12ba025186a482a820413048f00538027c0cc60079029f81d8c13a2))))
def a10 : List (Nat × Nat) := [(60,0xf106002d00e2034), (79,0x4401fe0f907882d00e2034), (83,0x4401f20f105a01c40a2034), (98,0x7c83c41680a003f81c40a2034), (105,0x15500ae049023811402a00a), (164,0x1900c105f82d0150098038815c0a003801b80d0060008), (182,0x7c83c41c20dc0648304140060), (197,0x2200f907883701920b403881800a0034), (219,0x2980fd07083741980b40388124068011), (227,0x22010007883a01c20b40388140068020), (259,0x1c20dd06682f014009d), (260,0x11007c83c41a00cd06482d00e2034), (272,0x1bc0dd068033c19a0c9062823811204e), (296,0x4a02000c105f02bc14008e043810007003001700a4048008), (308,0x8802d015c090038814009e04901f00dc068019), (322,0xaa810007403841ba0da06c03401980c906082d015e0a0049023811406c02e014009e04d024010007003401800b8052019008803c014008), (330,0x14d06401600aa050026812408c008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d100008336c1e92063f00b48014c009a005900538062c0ca20f6b032d8092c00760019006e81e9c053a009f0331801e40a7e0763031e818ec0c860641032a83a34040e04c505c28337409560647001e82dac01be06e9015f80a1c069a087904098372c1c160931035981db408ee09b1020783044086a0657032c8231c1bce08b1006b822fc203a027c8143c0afc13a20cdb03628376c0c7a0b4d031c8191403d60de505e14037e0a7e0e930330400f613a20cdb002c819441bb6063d05a68193c0c760643031c81d440e2a08790379823140c8a01eb06f283954007a02bf006f8392c0cc1020787a4818fc13a20001066d805a400b200a700c5819441ed6065b0125800ec003200dd014e801e40a7e076303628376c0c7a0b4d0327818ec0c86063900f9812440c8a020703a881c5406fe0381037982314068e04f7079c800f40ce2064904c98020c114e08ea8103c12440c8a01f30053800040316065107b58196c0496003b000c80a7400f2053f07a4818fc1d1a065504e88336c02d20059006e81e9c013e066303628376c0c7a0b4d031d818e416d601710323807e413760097008a8432c1c920107033b8339c01be0f0a80b8c14fc0ec6017103b683c6412ba01ed827b8277a02e3037f01c0813dc12ba02070239405a6014e000100c5819441ed6065b0125800ec0032029d003c814fc13a20cdb03628376c1e92063f031e82d340c76063904d78071c1d1a01f3024883d9a003307a7003c81d8c13a20001066d81b141bb60f49031f818f4169a063b031c80c24149a0301017d8408400320c2907ac819540d0e064705b58431c1a2a0e50806ec00ec049607a70053800040316065107b58196c00f2053f04e88336c0d8a0ddb031e82d340c76063907ae80374061202fb081080064185201c7032a81a1c0c8e049105b58406c0c8900dd80b483d74053a00a700008062c0ca20f6b032d801e40a7e0763031e818ec1c160931020e803740cc101698053800040316065107b58196c00f2053f04e88336c1e92063f002c80294038e0491032240376013e0663015f81ba41eba003b012581e9c053a00a700008062c0ca20f6b032d801e40a7e076304e88336c0d8a0ddb07a4818fc0c9a063d031d819040c720e0b041d8277c082a040f035981d2c0ea2076903b68195c0cb20de7006b81ffc01ba003f0117805a403da01e100ed834a4038d0169815f8316c178606450086c0284113d00dd83288376c0c7a09d105a6830340c9a064f031d818e401c200df006e82fe419ce0c630212803cc0062095d060e8191c03b6006f05bc4035e00f2076d03a881d2c0f4e0001032883dac0cb6076304e88336c0d8a0ddb07a4818f4169a063b031c80a3c050e003f00708037c17f20ce704628318c084a00f3048b82c9412ba0e4904d980d84040a01ed00f580c9413c2078d04e0400fe0ca2063d04e882d340c76063900868041c01e601ed00f583d7c1185003b812580a74014e000100c5819441ed6065b004f8198c00f2053f03b18274419b606c506ed83d240c7e063d05a6818ec0c860641031c81bac1532060902ec8013400a6029f035981dbc0eda0661060880afc118e08b1045f8407405520f5d001f800ec1c1609df020a8103c0c020657032c8068401ae07ff064080af40516028700b48419c173e0171010280a8a0553009f033183d240c7e09d100008336c1bb60a990026801e40ec6053f00538062c0ca20f6b032d80a740496060902ec80a7c0ede06610029819040c86076d06088231c116208bf080e80afc0e9606b3031e82d340c76063901548382c13be041d020a8103c0cae0659006b83cec1902064500798124405630827046140aa60ca209d1066d81b141bb6063d05a6818ec0c72034d01a3819140c9201eb068883794022a0ca3015840a7e0ca209d1066d81b141bb6063d05a6818e410f2038101bf819141eba01eb06dd83794022a106707468328c1c99024b814e8029c0002018b032883dac0cb60079029f81d8c13a20cdb03628376c1e92063f031e82d340c720653054c8016400ba029f0154821e40702037f032280d0403d6064906dd8092c022a02b187468419a0553029f04e88000419b60f49031f8376c0ca60a9900298013400ba0059014e8029c0316065107b58196c013e0663003c814fc0ec6063d031d8190c0c8206b303b781db40cc20c11015f8231c116208bf080e80a840cae0415070583c64069a0347032a8092c0c9102a1837580684176e0b7e814fc274400020cdb07a4818fc1bb60653054c8014c009a005d002c81bac053a00a700c5819441ed6065b004f8198c00f2053f03b1819340c7a063b0320818e41eba003f0705824c410760415033081acc0cae02bf0594830bc0342028900f08076c17ad029d8053800040316065107b58196c00f2053f03b18274419b606c506ed83d240c7e063d05a6818ec0c7204c101f980fb4097201c703298195400b2005d0340830dc003606470005800141c7e08c3032480a740c8a00a1012540a7610f2030d067c4092e0ca20653031c818f413a20b4d066d8376c0d8a0681000d8001419ce00db0375818ec0c8a0d1100f5804540256020986ae80492031709d100008336c0d8a0f49031f8062c07ea0e37002d8196a0317048f00538027c00f2053f03b18274400020cdb03628376c1e92063f031e82d340c76063901048194c0dd60a9903408016400ba005b00268014c0036065b00c5810641c360993070581efc1eba034d01a3819140c92024b032a80a14000a0d1108618339a0497064903228196c0cc6007904e88000419b606c506ed83d240c7e063d05a6818ec0c860641031c82e841e2e0453022881964017e0c0f001a8092c116208bf014e8191c00c200030789826fa053b09d100008336c0ca6068103758198c00f20ddb07a4818fc0c7a063b05c2825740f4a042d03308195c057e101d00be80aa4055e02b5015e801140242029b80b28200a050b0653070d8274419b60ddb03408006c0c7a0b4d031d818e40caa0c85061b8002c0509) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1066d8376c0c7a0b4d031c81dbc0cc200d70322807ac1bca0ca2806bc027c0cc60f49031f8274400020cdb00b48013400f2076f03308014c0c82064303b683044118e08b1045f84074057e06e9035980164014e018b032883dac0cb6024b001d80064053a053f03b1818f40c76034d040980acc1c16041502078195c0cb20de7006b81ffa007b) (ReplayFast.packedGroup 0 0x2078330839341666109b032b4035e007a00dd00c581944014e009f0331801e413a2))))
def a11 : List (Nat × Nat) := [(12,0x2200f107083341680a10388140098034), (29,0x4401f20f105a01c409a034), (30,0x4401f20f105a01c409c034), (31,0x14806402e01680b005201c40b00570280110068008), (107,0x4401f20f105e82d00e2034), (110,0x4401f20f105a01c4072034), (111,0x1f20f107783981c20cd06082d00f8034), (134,0x6082fc16803901a00b8052019), (180,0x4401f20f105a01c4068020), (184,0x3e41e20e907083681a00cf066830415e0a004902280c0040), (197,0x4401f20f106482d00e2034), (246,0x8003e41d20d906082f8140040), (259,0x5540a404001f20cd06402f016807c034014009e04901a0064014008), (260,0x15f8aa814c0a404401980c804802280d8068028013c09a04902200c001800a), (293,0x4401f20f106602d00e2034), (322,0x8804001d00e106e83681b00d006703301920c105a028012006c028012008003801a00c0052019), (333,0x17c07e02000fa07a02e015408a015), (336,0x3f019808003e81e80e20550268124078011), (344,0xaa80e805c02c01520a404500a0014006)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78080dcc18e40c7a09d105a6818ec118a064f032181bcc0cae0001066d81a04083203f5006283864091e003b003c814fc1bb60f49031f8375c075603ad01d080e9c187a0655032c8232c03720025012581324130e04fc8125c195413a20001066d81a0400f2076306ed8193c0c86098105c18131418ce064680e5c274400020cdb00b481a04083203f5070c8123c005606e9001d80a0400f2053f03b18193c0c7a063b032180f1c077e087f041182f4c0df206f500d6840f409f60cdf03d581e3c130204c503ab833940f32038303f18286c0da202cb015b8195a035b0639031d818f413a20b4d046182f4c00f2048f06eb8106407ea003b0040814fc0ec60001066d81b141bb60f49031f83d74068e0649062682cf4040a01c9032a80e7c074601ad065b831ac098a10c7000181d0c17fd01c987f8838e2035b09d100008336c1e92063f025980f7c13260e1080c7c274400020cdb00b481a04083203f50247800ec00f2053f03b18376c1e92063f031e82d340c9e063b0321818e40f4e0609062b8062c19ba03c701df821fc1bae0619041182f4c11860715037c81d5c19ca038301c083d74068e0309070881924170a0e39032a405a6083203f5070c8123c00760079029f81d8c13a20001066d8376c1e92063f031e82d340c9e063b031c8194c0f4e0c5700b481954031603c7043f8375c0f160c8907f882f4c1c720a9303244062e1bb6063d04e882d340c9e063b0321818e41dca038901c68195c0de608c5054281a5c0d2608810322405a60ca60ddb031e82744169a064f031d8190c0c720f1f04118191402d206fb077280e240de608c5032b80616187a0a8480b4c0f1c10fe03d7071482f4a018b048f001d8020400f2053f03b18274400020cdb03628376c1e92063f031e82d340c9e063b0321818e40422015500ac80574029e015f03298196c0caa0c57020c812cc1c2e0f1f02578191c1046066303228408c018a09bb032480c0405f60f5d005283dba005709d100008336c0cc2002b00aa8056402ba065303288196c086201688015c19840f4a003b00258073400f2053f03b18274400020cdb06ed83d240c7e063d05a6818e4005606510247838640316065b002d8063c14fe065700c2806b4098a03eb01f8819540ca6094303e681964058610d502088198c0c920bb907ae837b2035b0f49031f8196c030a09d100008336c00b601cd0896844bc0cc5018f84e88000419b60f49031f8062c0cb6005b001581944091e0661001d8073400f2076306f480724031e041100e28072c0cb202c300d68198c0caa020781f583b9a0393018b032d800ac0ca20e190247819840f4a003b0025801e40a7e076304e88000419b60f49012580724098a07890103407261e9209d100008336c00f2053f001d8012c0cc2048f070c8196c049603eb01f881954039206528125c18fc00b60ddb031e82744169a0639027d8293c1eba03470203819240cae018506f6407260cb60de904e88000419b60f49031f8016c0cc2003b00e680724080e065703fa81f340cb202c3082b4072613a20001066d83d240c7e065b002d819840f4a003b00408073400f2053f0362818f4169a063b031c813e414de0f5d01a6819240c8a0b3d010783d5c0392017f00d884162040f018b0015819441c32048f003c814fc04960207027e4092e13a20001066d83d240c7e065b002d838640cc2003b00e68193c0c86040702668131c0cae091500c2844b40cc50207825c8274400020cdb07a4818fc0316065b002d800ac0ca20e190247819840f4a003b003c814fc0c9e063d031d8190c09f20a6f05f083d74069a064903d681e540c8a07810053824ac0cae06f301c8821fa0317002b032883864091e066103d2800ec024e0079029f81d8c13a20001066d818f4169a064f031d8190c0c7203f5020c813141872065700b483b0408620439032981a0417d60121046280e64209606f9037a80f1c0eae078b03cc81f8c09fa092b041581e0202d3007903b1819840f4a053f024780fd4098a0419070c800ec012a09d100008336c0d8a064f0321827640a160ddd0266824a4095a078902558198c0c8e04fb032a80d34068e000903228192401bb006105234029e0ca2004b06ed818fc0c7a09d105a6818ec0c720a3100178230c19ce06f1071d821fa0057066103d2800ec024e0111003c814fc0ec609d100008336c0d8a0ddb07a4818fc0c7a0b4d0327818ec0c86063907b58196c0056034d005380c24060202fb006b8142c17b607db006e829fc103e065703b38061c02d201eb02f382c8c17aa0f090329823140caa0c73038a82ec202d3034d024881d8c213e073301928356c0dea0bec806ec01e4069a0491000083dac0cb607a503b18274419b606c506ed83d240c7e064f031e818ec0c860639030881784047a0657084f81ccc064a0d5b037a81d5c061e0bcc806bc10c4036d00a7803c800ac069a0491000083dac0cb6066103d2800ec024e053f03b18274419b606c506ed83d240c7e064f031e818ec0c860639043c8295c1a0600590308808f40cae109f039980c941ab606f503ab82fdc19ca079b062b806dc0a15003d8330818f40c760301017d8365c036e11288015c00041ed6065b033081e940076008100258088c00f2053f03b18274419b606c506ed83d240c7e063d05a6818ec0c72064500f58027c15f60d1104dd83ce40056003d061e819240c8e08c5033180d1c17be0d9b026f812c406020d00804fc191403d6066106ed818f413a20b4d031d818e41eba00a100528192406fe0dbf040f80d7c06c20365018480c04113e0949088c8195c11860ce7061e819fc1d89003d8322807ac0cc2063f031e82744169a063b031c82bec1a2209bb03db83ce41b7a06ab03248191c0636034701c380e0c061202c505188087c0cae09c503e2400ee00f2053f03b18274400020cdb03628376c1e92063f031e82d340c72009f03318029c0316065107b58196c0496003b006e8006402d20059001e8035c10f203810322807ac1bca0f39065180454040d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x28b025a8246409b604e30270813940cc60649032c80afc14a201bd01028078c1152029f8152802f6017a0b46814ec309c103d028b83be800ec012a0079029f81d8c13a20001066d81b140c9e0643026281d5c170604ab048a81a740c8e065503318442c13ad024b8125813241436028784c0825340989024b827e8100c0ee607af0391826041656) (ReplayFast.packedGroup 1 0x6e613160657009080e440726042f00d481bcc118a0473023d80c0405f60cef00dc82a04104607030322833c4187a08cb00128092c0dbe))))
def a12 : List (Nat × Nat) := [(21,0x3e41e20bc05a01f00e2034), (29,0x2200f907882d00e2034), (30,0x29810007f83b01c20c105e02d014207c0388124068011), (79,0x22210007c83b01c20c105e02d01600a803e01c40a004901c80d0032011), (83,0x2220e806c034016809802a812007003701a00a4040011), (94,0x1fc0fa07b033019008403f01b808803800a), (98,0x3e41e20c905a01c40a2034), (107,0x14c07e83841ba0b40388124068011), (110,0x12e05701fc09e03701800bc05200e), (180,0xf907883841920b40388130090034), (194,0x44418a0b404382100aa02900c8030010005), (197,0x8883e41d00cd06483141820b405800d0032011), (199,0x1f20f107083341920bc05a01c4090034), (214,0x7c83c41c20c906382e41680a804301c406800c), (220,0x5540bf053025011108003e41e20e807083601a00cc06483141840c105e02d01600a2049024011407d03c01c40d806002a014009a04802100d006002200c8030014008), (228,0x554088832418e08a042813c06e02900c8044014008), (229,0x1f20f107083241880bc05a01c4090034), (259,0x3fc1fa0f1074033c1920b0), (323,0x10007903c41d60e807303401840bc058029014408c), (334,0x10007083041780b8058027808003f), (335,0xbf03f810007f03e81ec0ec06e03301900bc04201b808803800a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81f03318191c0bb60b6e8077c063c0ca2000104e88336c02b20f6b032d800ec024e002b006c8195c1f4a03f3008881b1400f200810125803840dd2022303b1814fc18ae0cdd010f807ac0c8a06390321818ec0c7a064f06ed83d240c7e0275084f81ccc0f4e071503ab81a74064a00950077812bc0caa05db0717803ce0c8e00090047403be1e92063f00c78194401b2065700c38274400020cdb003c81d8c0a7e06c5001d802040496027500ac83dac0cb6004b06ed818f4169a064f031d8190c0c72081f01bf82024131e072901ad80c040c8e064904168349c1bda00a1001181914213e0ce7063181ccc1a3a0bc7003680c940caa0ad1068b82f1201c30f49031f81944030e000104e88336c02b20f6b032d801e40ec60ddb031e82d340c76063901658083c057e08a1040f830bc160e109b00838198c0602095f01f98195401c20d3a806cc063c0ca2000104e88336c02b20f6b032d81b1400f2003b00408092c00560415006c80b2c057e01cb0331803bc0cb100d980c781944000209d1066d805641ed6065b020a83d240c7e007903b1814fc0d8a003b00408092c04ea002b03748012c04460ddb006c8060401e6021f00e8806ec02720663085283d540c9210b10021404e600f209d100008336c0d8a003b00408063c0ca2024b00ac83dac0cb60415029f800ac0dd2022307a4818fc0ec60275006c803cc043e01d1027d806ec0c1e01eb0322822b4050202ad0326819040c720615010a804e2037709d100008336c0d8a0079001d80204031e06510125805641ed6065b020a814fc005606e9011183d240c7e0763013a8036401e6021f00e8813ec115a02810156819340c820639040f80dfc0e52029d00778198c049a013985cb804e407da06548079c063c0ca20f49031f8060413a20001066d801e40ec6053f0362800ec0102024b013a805641ed6065b00888376c0c7a0b4d031c8081419ba0109062b803cc0ca60b530673404e60dd2021f015280aac03c201db00de806ec08f60b47036982f0201df007903b1814fc031e065100008274419b6015907b58196c0d8a003b00408092c06fe081f039480a7406020f49031f80604082a0275009d8025400960ddb0327818f40c76064304048263c06b6095f032381924105a0805001a811ec008603ed025e812e401460655027c813ec01de09d70004807ec09a2091d028881a74027202bd81e6824ea04eb0059002e80dfa039702bf016383e1a01b3065900c781944000209d1066d805641ed6065b020a81b1400f2003b00408092c005602ad029f81d8c0c9a0641031c80364085e01c500e58081403c201db00e8813ec177204e702748198c0c9200b50152806fc089a01a9023d80fcc0ca500b5805a802fc103d01bf815280aac037e0b468002c19141bb6063d04e882d340c76063906738231418c60005068e800bc0e6608d90323809ce0622032480e5c063c0ca2000104e88336c02b20f6b032d81b1400f2003b00408092c005606e900888088c0a7e076306ed83d240c7e063d05a6818ec0c72021f066e8315c0ca601f704e18198c03220bb880e2c196c0caa08eb00d8c0fb408f500d9832c8063c0ca2000104e88336c02b20f6b032d810540d8a0079001d802040496002b03748049c02220223029f8376c1e92063f031e82d340c76063900d88194c1dd60681006d8048c19ce00d9027d807940322062905858273c02120cdd032a823ac01ef00f700dac0fb407d100d980d88194c031e065104e88000419b6015907758036401b6002b001d8049c16520f6b032d81b1400f20081012580a0400960223029f8376c1e92064f03218137409c204e7026c8198c13020649008182f0c1616064700fb82e140ca90103831c818f413a20b4d031d82314082a06e9031f819340c8201db00e88040c115a0a6b0693809ec10060f850369809cc04ea01b3847282d120363018f03288000413a20cdb00ac83dac0cb604150362801e4007600810125800ac0dd2028101568088c0a7e076301f98315c08520cdd0239811ec1716021f017d811340cc601d10456829ac09f6027b027481b44053a02a480c7c00ac0dd2003b00e6801e40a7e076304e88000419b606c507a4818fc0c9e0643024780314031e065b002d80b241ed60a89032b8105c0372013103d380fc410de0deb01e38131417a6078b038a81be412f60cc303ab807140f32017f03c08446c09b206588098c3d240c7e000104e88336c0d8a007903b1800ec0dd2048f00628196c039a005b05448195c0372041707b580b241c3202810093802040a7e0ddb031e82d340c9e063b0321818e40ca60681066a8067c038a012300bf819640396064500da83d74068e0649015981954036201b300988198c1c7204dd083f81bcc0c8e0c3d041e40ace07d6088280dac1914059206e904e88336c1bb6064d0320818e409f20a6b05dc8337c10860663040181b4c1eca01b50151c0774051701e305a34072e082e0e1902478193c0c7a063b032180d3410460bb906e8833f2037309d1066d8016c1bb6018b01ca8307c0ca5018f8062800ac0dd209d100008336c0d8a0ddb07a4818fc0372005b07b5805a4031e01cb04c58307a0373041901fa803140056003b0040801e40a7e076304e88000419b606c5031e818ec0372060701258207c1c160309014581ca4184e02a28145c02040446007904e88000419b606c5032280a2c03d60649044f80d8c0cc602a9815f82f0a0547048f070c801e413a20001066d81b14007600810125840f40832053f027d81eac07ea00c503b18376c0c9e063d031d8190c104605e7041b8356c105205dd03c881d3c0e6a064706a181e041dca0ca1053a81952051709d100008336c0d8a063d05a6818ec0c72064500f583fdc166d024b831e82744169a063b031c83d74069a03470322834440c9101b9820c80fd4018a0e190247800ac0dd2003b009380ab401020079029f81d8c13a20001066d81b141bb60f49031f818f4169a064d0327818ec0c860641031c805a40d02018f00e582b9c0371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xca307b580a04022200cf030983e04108a019300c080a5c038a060d013e403661e92063f04e88000419b6007903b1814fc0d8a003b00408063c0ca2024b013a805641ed6065b001581ba4024e0111004a8088c1bb6064f031e818ec0c860639006c8195c01c20fa503d38315c19ba021f00f581914213e0733038a80c940eae069d0672803bc0656) (ReplayFast.packedGroup 1 0x1c3018f03288092c1e92063f03b1814fc04ea00d900f9800ac1bb6049100ac80afc1eca06e901118087c0c8a))))
def a13 : List (Nat × Nat) := [(2,0x2220e805c02d016004f024811806e0340140064022004), (90,0x7083041780b805801fc07e037), (108,0x3e41e20e805e02d00e2034), (112,0x25011107c83c41820bc05a02400fe07102080d0060011), (121,0x25c0b405701b809e03401800a804c011), (123,0x1e20ee070837819e0ca027012408e007), (129,0x2f811808003e41d00e106a83041700b404c02000fe07d03881a40c805c02a012408a03701a0080010004), (152,0xf907883801980c905a01f40e2034), (199,0x3e41e20c905e02d00e2034), (216,0x8003c41c20de06e036019e060), (217,0x4a01c80d40660320150084034011007002a004), (218,0x7883b81c20de067832818c04e), (220,0x11107c83a01aa0c906283041680b004801f40d806102800d0060019), (223,0x5f81fc08003f81f40ec06e033019009e04201f008803800a), (226,0x10007883701b00b4030015809c034), (293,0x12807c83041720b40388124068030), (313,0x7402e01600af0548290050027), (314,0x8003041780b80580084032011), (325,0x3f81f40f60710348198084029011007803800a), (337,0x1fc0fa07b03881a4084029011007803800a), (340,0xb801fc0fa071034014006002f), (345,0x7883a01b00d70678324188048), (350,0x3e81dc0ec075836c15404b)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f700c7401c613a20001066d81b1400f2003b004080314049601590063803640ede066100588198c057e06e903b681da40e9606b30140802540446053f03b1818f4169a064d0327818ec0c860641031c8087c03a201eb00f08076c0c8a032500708209c0c8e08c30001801c401160fbd04f88030c13be02fb0609822c4117e08c1045e822d4116e0667033482b940ffe027f04568195a018b003b003c81d8c13a20001066d83d240c7e065100c98062c0ca200c700b48064c1316013104e88000419b606810062801e401b2076f0330802c40cc602bf0374800ec05020127015682b9c0cae0391009081d8c0a7e075301fa8131419ba0419070c8198c0ede066103b681da40d66064f031e818ec0c8606410217806a410f6047b060880bec06f60b55046382c94207a04fb0456819641162044503d5809fc049a08bf015281f74203a00c103234064e0262003b01118274400020cdb0362801e401b2076f0330802c40cc602bf03288031c02d20763029f81d4c07ea04c5066e82c2c0d020419070c81ba40ed206b30140830340c9a064f031e818ec0c8603bf043f80f1c10460bd306eb806b40dee01dd00f1840f419be0c1b013d806ac0342047b06348195a026309d100008336c0ca200c700b481a04083203f500628386400f200d903b78198401620663015f81ba40d66003b014081b141bb60f49031f8193c0c7a063b03218016c0c56019f060f809ec0c2e063101df821fc078e103d0411806b2018f00b10331801e401b2076f033081ba40ea2003b00e681d8c13a20001066d81b141e92063f032d8057400b60f6b0544841d40ca20657032c8123c0262041700dc825ec110a10768058c01e401b2076f033081ba40ea6003b00e6814fc0ec609d100008336c0d8a0ddb07a4818fc0c7a0b4d031d818e40162065b00ae8016c20da0f6b0544819440cae048f00988105c03720f6301f8837ac078e0649026282f4c1bae01c9011a402c601620079006c81db40ede06b3001d80a0401020223029f8274400020cdb03628376c0c7a0b4d0327818ec0c86063906d08031c03e604c1025b8123c0922047f0243819440c8a0159012583dac032601bb03238408c0c9201cb81b18434a03770369059880bec17b10193833081ba4057e021f014c81ffc04fa065702178105408f500c78058803640e7e0753001d8020400f2053f03b18274400020cdb03628031c0c8e03690258838bc066e0b85050b80fd40caa070705c98194405f6024b05984031e00f2063b031e803641b42076f033081d440e960753001d8049c02220081029f81d8c13a20001066d81b141bb60f49031f82d340c7200c702fc812c41c5e0b85083f8315c07fa03f5032a8137409be0651032c8192404960fa500c0800fc1a3a065706c78339a018f0079031d818f401b20da1001d802040a7e09d100008336c0d8a0ddb07a4818fc169a0639006383d74069a03470125819140c92065100b4826ec00c203f5020c81a04040a007d04c9838441f3900c7806c81d4c007600950040801e40a7e076304e88000419b606c506ed83d240c7e063d05a6818ec0c7200c703228064c0c9200a1081180184040a0d9f003e812bc0d3e00f3032a4064e00f2019303288386408320af480c9c01e4016200cb0184819140076008104e88000419b606c506ed83d240c7e063d05a6818ec0c72015900f583eac1ec60af5032b81064083a09b307b44031e00760111003c8274400020cdb06ed818f4169a06390063817c40bea019301b18137c15fe0f6304e481064083a0657032a81944029e01eb084d4064e01b2074b003c81d8c0c9e063d031d8190c0c92006100c98194410460a81056880ca203270f49031f8028401b20753001d8025401020079029f81d8c13a20001066d81b141bb6063d05a6818e403d60ff303498339c00060d1d07f58195419ba01388063c03640e960753001d801e40a7e076304e88000419b60f49031f818f4169a064f031d8190c0c7209fb01908209c064a065105e98230c0df600c70324827041a3a078d00c7c1954027303ed02624031e13a20001066d818e40c76063d05a68230c000601590038801e401b20da103b78198400760095011181b1406c604df006380794058e063703e983412018f00b1003c8032c13a20001066d8056401b2076f033081ba40ea20753001d8049c171e0f630234811c40cae0bf307d2402c600f200d903b781d2c0ec609d100008336c0c9e063d031d8190c0c22037d01bb818540162049102f080c94214209fb04138194402b20f6b032d8368401c2064704e08031c01df04df03e94038601b2074b03218193c0c76063d04fd81944000209d1066d805641ed6065b0248801e40ec6082705e9819b40c720b4d046181d4c0076053f07a4818fc109e0b8503248195401e200048063c03640e96007901be8190c0c9e063b0058818f40bc209fb03288000413a20cdb00ac83dac0cb6063905a6812440ec60827046180c940bb6061107a4818fc00b2003b004a8012c0d8a05f7000182e3c0116041d02078031c019f088f032c402c601b2007901be81dbc0cc202cb030883d240c7e09d100008336c00b206b3001d8033c039a06c503228211401c2021100f9807ac0ca200ef0323802c40c920f63057a8195c08320a89032d403be03d6065100f9801e401b2076f033081d4c0a7e07630258838bc1b3e03f10098403861e92063f03228029401b2007901bb81cfc0076008103b18274400020cdb03628376c1b4a0e82806cc00ec02220081003c814fc0ec609d100008336c0d8a0ddb07a4818fc0056018f03288056404960f6b032d809d401b201f3025b812440c8a00e10331803bc05960f8107418060406c6010d87928196201df0645003c81d8c13a20001066d8376c1e92063f040f8263c1fba0dba8070c03640922064500f98063c0ca2000104e88336c02b20f6b032d81b1400f2003b00408092c0056022303b18376c1e92063f015f82f0c01c2081f0086836ea01c309d100008336c0d8a0079001d8020401c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c506ed83d240c7e063d031d814fc0076022300888049c01b2075303a881dbc0ed2076d0330802c40cc602bf0063801c403e604c10247812440ca2064504d9805641ed60ca305e1819540c8e0a5d00458195c030e0fa5058383e441ed20b6b002e805c20117041504d8811ec05f608048038c031c01620663006c81d4c00f2053f03b1801c419ba) (ReplayFast.packedGroup 0 0x1630dc10056838540c92007181b08277a0077007904e88000419b6))))
def a14 : List (Nat × Nat) := [(29,0xf907882d00e2034), (56,0x4001820b805b828013e040), (69,0x4001f20e106f03541a00c105d0248114060), (88,0x100070833c19a0c105e82d014009c04902280f204c01c80d8068019), (103,0x4601ac0b404c01600700340100064022007), (119,0x7f83e41e20de05f02dc0fc06f), (134,0x2000ff077038417c0b705a01f80ac034), (156,0x8003c41dc0ec074038419e0b0), (221,0x10007f83e41cc0e407083781840c105c02bc14409c04902280fc040), (229,0x8003fc1f20ee06f030416e07e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66303b78035c17c9019b87a4818fc0076065f03288274400020cdb0419809ac0d8a014f00c88044c00b2005d003c8376c16020257032480904068a019380658198a02271065071a401ae13a20001066d800740caa014f025b807cc0076065f003c81d8c0d8a0ddb07a4818fc0c7a0b4d0327818ec0c8606390322802a402260ed7076a838d401860ce704628318c0096008100c88065403120183072781edc1f560651032b819640d2e006b0626819e40c8e0337002381f640e82073904cf82e4c11fa03b3022581cac1b590113831c818f413a20b4d0000807cc19b6003b032f83d240c7e064500548376c003a065500a783794096e04bf003c81d8c0d8a063b002c8017411d2073f03b7819840dd202c7010f807dc1e52066303238368406d2107f04ef80426066e033b01a84030e0c8a09d1066d8376c0c7e063d05a6818e41ba60e34800ec12ec096e04c100f9812fc0076065f04e88000419b606c506ed83d240c7e063d05a6818e401860651024a819140152010901098055402ba014f01068194c0226018f00cd8106c076203b706e982fe403260687023080074218e03e280cdc3d240c7e09d100008336c1bb6003b00f98030c0ca2049500848084c041a015503298063c0226014f00ae8197c0c8a00a90260812fc0d8a063d05a6818e408f601c502278060c0cc60241012b8098404c6088f07898393a031f042900c74064e0ca6065f0322802a413a20cdb06ed8104c081a03b7032c8063c17f2089d03438198c003a0241057683f52031f0657032f8191401520431021a8198419360e1300634044e0212020d04e88000419b6015d0109800ec0cbe0f49031f8030c0ca204950322802a4098201f3025f801e40ec6063d031d8016400ba08e9035981dbc0ed2076d078c8198414ba041300c7404260076065f07a4818fc01860651024a81914015204c100f9812fc00f2076304e88000419b6063d031d8042402260059002d823a40d66076f03b481db41e320661052e8104c0dd202c700c7c309408ee06570098c069c0c4501138084800ec0cbe0f49031f8030c0ca204950322802a403e604bf04e88000419b606c506ed818f4169a0639077783b5419ce0ed90088c00ec0cbe0f49031f8065403060ba1032c404260076065f07a4818fc01860651024a81914015204b70260807cc097e007903b18274400020cdb03628376c0c7a0b4d031d818e406120301017d83bbc1dae0ed506738006401020dd303db83eac032a018900c1801ac0c8e0657032c81ee408460b1e800cc01e4061209d100008336c1bb600188070c104c12d900c787338197a0187007904e88000419b6063d031d805641ed600c301dd804c40ed2076d078c8297405f600c703914030e01860657001d8197c1e92063f00c88274400020cdb00ac83dac098201f3025f801e40ec60ddb0070805c402260107831f8197c02e2076900c8805641362044f02238198c0cb202c101208095c057610b5002c809d411d2038101a280d6406ba0d5903234038601860657001d8197c1e92063f00c88274400020cdb00ac83dac096e04c100f9812fc00f20763031e818ec01c200a306e0802a4015a064507708041c1362044106e54041e13a20cdb06ed818f4169a063b031c80c24060202fb0614829740e4608050088811ec020e0109075b8194c07360d3a8070c030c0cae003b032f83d240c7e019104e88000419b6015907b58130403e604bf003c8376c0c7a063b00708297413620113818484194003100e180618195c0076065f07a4818fc032209d100008336c02b20f6b025d8130403e604bf003c81b141bb6063d05a6818ec0c72076d0180820fc136208c502278111c0cc6065901608090404ae025f01358419c020e0653038b8363a0187003b032f83d240c7e019104e88000419b6015907b5812ec098201f3025f801e40ec60ddb031e82d340c76063900708187c0c16062f00c78030c0eda0301041f826c40702037f0462823ac068200ad044b8008c0c92011304534063e0cbe063f00c88274419b6015903628376c0c7a0b4d031d818e40e36071f03b4805c4031e005d013a826c411d203450227823ac0c920663012280b0418fd00e1801d8197c1e92063f00c88274400020cdb00ac83dac097604c100f9812fc00f2076303628376c01c200c3034581c7c0ed2013100b88063c00ba004d0029809d400ea0d9300628066c00b2065f064d819840c7e017103b4806440c820639047480e04068a035b03248198c057e0bcb063b4063e13a20cdb06ed818fc0c7a0b4d031d818e416460b7d08328194c118a0f67060481c540e66064700c3c34540ead0171805183704015a016987b6819220263003b032f83d240c7e019104e88000419b6015900f9812fc00f2076303628376c0c7a0b4d031c812540c0e03bd03228026c11d2030906e980066153200190329403860076065f07a4818fc032209d100008336c02b20f6b0260807cc097e007903b181db4060200e1024a8181c077a009b0474403861bb60075021b810cc01d900758239801d408ed00d984e88336c1bb6063d05a6818ec0c720b2305be8194c118a071702198212c0dfe0bf88061c00ec0cbe0f49031f8064413a20001066d805641ed604bb0260807cc00f206c506ed818f4169a063b031c8297401860309017d81c8c018e0b2305be8194c1a7608c5037e82daa018f04b70260812fc077603b5030e82d7c08f500c3831d818f414ba003b032f83d240c7e019104e88000419b6015907b58130403e604bf003c811d408ee03bb0058803140cc202c700614031613a20cdb00ac81b141bb6063d05a6818e4086200d70329804bc024e10668061c274400020cdb00ac83dac097e04c1023a80eec08ee003b032f83d240c7e019100f9801e40ec606c506ed818f40c760c2f05b9810940e4600c306e083aca0187065f01c080dfc0682036b01b3802b40c920663032382fd41aad00b1831d818f414ba047707608197c03220ddb035981dbc0cc20c9b01638069c185e0623061a8028c0161) (ReplayFast.packedGroup 2 0x663070583c54068a02710788403160cbe065100c88274419b6014f06ed818f4169a063904d8811dc0cae00c5084d8198404d600c680cfc19440c9e0643016380b040cc2066303b78031417c9012f825d812dc097e006b0667819440906048b000e8195403e6003b032f801e413a20001066d83d240c7e064f0321820cc025e019b016380b040cc2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f3025d801ac09160483025b812fc199e0f49031f819440322019f04e88336c003a065500a783dac098207630362818f40c760113002e80164025e06590062811240812) (ReplayFast.packedGroup 0 0x3160cbe))))
def a15 : List (Nat × Nat) := [(12,0x8803c41c20b405081c40a0034), (14,0x3c41d20e106782d00e2034), (53,0x3c41d20e105a02a00e2034), (58,0x4001f00e106e03501a00c805002600c0058), (88,0x8003e01c20d006783201820bd05d02d014009c03881a00c005502480d0032011), (97,0x5a02a013009003401600a004f01c00d0060020), (98,0x1f00f107483841820b404801c4070034), (99,0x2f00f806a02d010007d03400e0068019), (108,0xec07083401900bc05a028013a09003401600aa05002480d0060020), (112,0x4001c20de06a83401920ba04f0248114060), (131,0x4001f00e106a834019e0c806082ec1680b005002600e20680300124068011), (132,0xf807b83b817c0b905a02c015e0aa054026007002e), (136,0x2000f1070833c1680a003881800b2034), (137,0x6402d013009003401600a004f01c00d0060020), (152,0x8003f01f00dd06802e81680a004e02000fa07403601a00c005501e00e0068019), (180,0x10006082ec1700b4058010006c034), (184,0x10006082ec1680b003c80e4068019), (195,0x1d80e106783341780b0057829013c09c049023011404c), (199,0x7c03841ba0cd05a02a010006c03400d0032008), (201,0xf106082e016e0b405001f8080034), (205,0x3c41900b405482000e206802b813c070034), (207,0x1d80e607203841900c105a024010207903881a00b0034)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d020980fd41362047302168057c003200f5063281984058e011102148194c02aa068102178382c0f7e0ddb01a281924032a01e700f2823c418e20dd1052281c340e120655064680c8c186e0731039e83112032b064103218274400020cdb07a4818fc0082005306088231c116208bf0330801340cc6101d001d8197c058e001d032d8017400f20545023983b040f7e005903b181b140c7a063b00ca80e040d660b25013e80a3c20210195801d8197c0cc6024303208190c13a20001066d83d240c7e0041002983044118e08b1045f80134203a02c7002e800740cb600790362818f40c7600bf04ae8191c1aea01f903e54057e1816012786d080e020223065b0209811cc0852065300aa81a04085a042f0760818ec0c7a0e0b04d88197c0c9e064301118097c024e012101ca80444025e082301a280efc0c9201e5053483c0c0cb204490331404be0cb607bf032f81b140c7a063b0322823a403ce0da10592840440cc50111832f818fc0c9e063d031d8190c0322018301df8196410460b5503b4823a200830f49031f800040076065f000e8196c0032007902a28274419b60ddb031e82d340c9e063b0321818e40082021100f38079417de01c7032280fd401ea004b041183bf40c9200c3032b8104c11e20c7101d3843a4030606588061c06241bd9004187a4818fc0002003b032f800740cb60019003c815140ec609d1066d81b140c9e063d031d8190c00820213016380b3c058201c703308198c0f4a076f00358076c07ea04c5077381954018a0301017d823bc22520d97032b811a40872065300c483bac018608230825403160a8a09f701ad80dac0a36008183e0811da00830f49031f800040076065f000e8196c0032007902a281d8c0102011100e38010403b60dc1005680dfc1262076d0097819820083007907a4818fc0002003b032f800740cb60545000c80444038e004b04e88336c1bb6063d05a6818e401ea00c500ca8104c081a004300208195c1bbe06588062c03d41e92063f0000800ec0cbe001d032d80fd400f20545000c80444038e0223004081d8c13a20cdb036283a3c1d2a066106ba803120223008107a4818fc0002003b032f800740cb60019003c815140ec609d1066d8376c0c9e063d031d8190c02aa015900a78083402be065303288195418ae011102578198c01ea028107da811cc1046018e8140c197c1bb6063f031e82744169a06390209810340cae065901208095c03c3026100f18427201eb003b032f83d240c7e064f031e818ec0c8600f48040c00ec0cbe09d100008336c1e92063f0327818f40c7606430040805640ca201e1007ac028c015200ad007a407861e92063f0000800ec0cbe001d032d8006413a20cdb00408055402b2015f032981944029e065503d3801e40ec60545062b80a5c0c76063d017d80c041c2a04ab02528376c050201e0814bc332c071a071501eb80f1c08d207f88140c274400020cdb00ac8194402aa065307a4818fc0076065f000e8196c00320ddb031e82d340c9e063b0321818e40de608c500f98195c018e024d81308078a03e7041305364078e03120e0080f0c194c0cbe063f031e82744169a064f031d8190c0c7206610218836040a1208c506b4824240cae01dd80c48073600460095869c8095201030f49031f800040076065f000e8196c00f202fb0180800640a8a076304e88336c0d8a0ddb0327818f40c76064300e38088c0102025f004a804bc0cc207a503b78073403b603f5074a8087c161606a5035583b041b02050b03798393c2252050900ee8198c1ad207b480eec19241e92063f0000800ec0cbe001d032d80fd400f202fb0180815140ec609d1066d81b140c9e063d031d8190c068a00b302f080a7407060f6d044f80d7c0e4609d7004681954218e077903bb828ba03b7063f03288064420c901cd803c819840ede07a507a4818fc0002003b032f800740cb6001902a281d8c13a20cdb0362818f4169a063b031c8028c1b8200490054802b402e20649032280e0c0f820efd076f80d7c0a1608c505e6806e60e66019f837a81d5a025f007907a4818fc0002003b032f800740cb60545000c8071c0446076304e88336c0d8a06e9010f83374025e00c5005183704015200ad077081912018b007907a4818fc0002003b032f800740cb60545000c8071c044609d1066d81b140dd2021f066e8097c018e00c500dc8198c03ee01cd00cf83c0c113d01cd87a4818fc0002003b032f800740cb6065501f680064032201830328837440cb208eb078680acc0df60bd280dcc3d240076065f031f80004003a065b003c81514003201c700628191c0ec60cdd062b8194c0c9e064301b48067c0322018303288196407ea0b8b022481314035607a303ce83bac10820395083f80acc1abd019f8323801e41e92063f0000800ec0cbe001d032d81514003201c7002581d8c13a20cdb03628376c0c7a0b4d0327818ec0c86063908328010407ea04c503a181d3c0eaa0a0d019b81c1c17a6099f07768208c1ba5012f803c83d240c7e0001001d8197c003a065b02a280064038e022304e88336c0d8a06e9010f8337404be07630327818f40c76064300fd82f0c0caa066301f68113c098a075303d181e7400d600c70062811ec0846095f028e8147c0f5a084104c08196409da08628062c18fc032a04130832401ae0076065f003c81d8c1e92063f005183704015a098f03244007613a20cdb002d83bba003304bb025b8130403e604bf001d8197c00f2076304e88000419b606c507a4818fc0c7a0b4d031d818e4003a065500a7801ac091604830667819440322019f00628028c1b8200ad00b883b8403f6000906bd8194c025e0301017d800640e460223021282784035b06e900d4c193c0c7a063b0321819840ede0d7c8097c00ec0cbe00c506e0801ac1e92063f0051801e40ec604bf025b802b41dc206490000807cc0976048b02418333c0ca2019100cf8274419b6001d032a8053c1bb6093104ef8198406be03650374830b2018b0001003c800ec0189) (ReplayFast.packedGroup 2 0xf49031f8274400020cdb00208017400b20079001d8197c003a065b02a281d8c0c9e063d031d8190c07ea00f50209826c408e60c650214819840ca602c700aa804bc104601108097c18fc0cbe001d04e88336c1bb6063d05a6818e40c8a012f00f3837920223063b031e801e40ec60f49031f800040076065f000e8196c0a8a09d1066d8010400b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b032f8007400f2065b02a28274419b60041002e826c40222065100ac82fbc00b20763031e818ec08e60e0b0632810bc085a00ad03308057c058e01950736804ba0223) (ReplayFast.packedGroup 0 0x4be0002))))
def a16 : List (Nat × Nat) := [(12,0x1e20e907082d00e2034), (14,0x2d01200790388184068019), (32,0xf105a01c4068020), (53,0x3fc1e20bc05a01c4072034), (64,0x4001fa0e106f03401740a004f0248114060), (74,0x7c026010007903a01a00b00380100064028008), (97,0x2aa046013007902a80e006e02000c8044014008), (98,0x7f83f41e20ef07083401820a004902280c0040), (122,0x1e20c905a01c4072034), (136,0x1e20d506482d00e2034), (147,0x4001fe0e106f830417c0b00500248114040), (151,0xf106c03541a00b404c01c4068019), (175,0x2000ff070837c1b00d506082c014009c04902280c0040), (207,0x3b01780b00550290112085), (212,0x4001d80e607203701820b404f02700f8034), (214,0x8003b01cc0e406e030416809e04e01c40da034), (220,0x3b01780b005502a4112085), (230,0xf804c02000f207403401600aa0380100064010005), (237,0x2220c805a02600f206802800e0068020), (238,0x7c026010007903a01a00aa0380100064010005), (240,0x5540bc82600f205802b815407002000c8044014008), (241,0x11804c01e40aa0380100064010005), (249,0x7883a01c20d5066832410e048), (294,0x17904c01e40aa0380100064010005), (320,0x1f00e106c832416809804001fc0d005801c00d0040011), (331,0x7783b01d00e1068033c19a0c90508214098048)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64701b68002c0d8a0b4d031c809940522027b03508275c114a065500018431c0427044f02578289411850211803c81d8c00760f49031f800040cbe001d032d8151413a20cdb00208016400ba004d00298041c0cae0189000880814041e020b00ef8076417de00f5000c8079c0c8a064f031e8190c0c760823077e8192400360c250088802fc001601a100d38194c08ee051b062b4066604fe08030366806641b2500bf832f819340c820639033182d1c048609ff012d81acc05760381005f80aaa0223003b032f8041c00360c2507a4818fc0002001d032d80064002201e7003c819140c9e063d0321818ec17de0823077e8192401ea01d900ef8083c040a000b032b8062413a20cdb00208014c009a005d002c815140ec6064d0320818e40f4a09f7030281314018a066305a38090c01cb0bc901554006e1e92063f0000800ec0cbe001d032d80064002201e7003c819140c9e063d0321818ec17de0823077e8192401ea01e501078081400160107032b8062413a20cdb00208017400b2054503b1819840f4a076f04fb81314018a0663005f8090c00360731005881954038202a5015d8096c1ad20b148058c1cc40f4a0b8501ef82fa407820767022c8142a00370f49031f800040076065f000e8196c0032001100f3801e40c8a064f031e8190c0c760bef041183bf40c9209d1066d8010400b206610005801740ec6054503d281314018a06630121827dc017e076f007a8076403be020b010780844040a0107032b8014c009a06c506ed819340c820639023a811dc16e6040d021c8194c0cb20681000d8253c1ad2050d084a80aac055e02b50557801ae02ca0120800dc274419b606530340819240cb60ddb031e82d340c720267012f809b41492001b0757834ca00230f49031f800ec0cbe0107032b8062413a20001066d8010400ba0059003c800740cb6054503b181b1401ca064700358198c022202c100fc800440cc210cd04fb824c40c920be700584004601ca064700358198c03f2003b032f80b0402220f49031f8041c0cae018904e88000419b60041002e8016400f2001d032d815140ec606c500088433413ee0931030281924016300ad01218355c0f9e0271022982c2c16e606528008c00ec0cbe0107061281ba400f2076307a4818fc0002001d032d800640a8a000b01098131400d6066301608044401ca065704e88336c0082005d031e818ec002206b303b481db414ba047700d38188c01ea00b10328400460cbe0c2503748191c0cc601f901608017400b2065b0362809d4070200ad01a082f9c018e0649013880aec04ca029105e182c2c1af200110329811dc114a043505b14084e01ca064700358198c03f2003b032f80b04020e0041003c83d240c7e0001000e8196c0a8a076304e88336c0d8a075303d381e9404ea06530330802b4161602710063401ae01ca064700058041c0cae0f49031f800040076065f000e8196c0032007902a281d8c13a20cdb03628376c0c7a0b4d031c8084c00d60299062b813140ca607a50340805540cc202c700638097c04da001b05a783cc20533007907a4818fc13a20001066d8010400ba003b032f800740cb6054503b18084c12de00e503238002c00b20ddb031e818ec018a04af0330819540dd202c7010fc053c1859021380058041c0cae0f49031f8274400020cdb0020801740076065f000e8196c0032007902a281d8c0d8a063d031d81d4c0d66076f06d0813140cc20c9b023b83374095e06e901638069c04f606550147807d6029e021e8072c002c1e92063f04e88000419b60041002e801640076065f000e8196c0032007902a281d8c01ca087d02588071e0ea604c48072c041c0cae09d100008336c1e92063f00208014c0076065f000e8196c0032007902a281d8c0d8a0ddb0326819040c720663016080444170a06b503a981e9c0f4a0275032981984193600ad034080554018e01a101388097c04da029100908048c043e001b05a78200c01ca06e500fa82e420223003b032f8198c0582000b07a4818fc020e065700c48274400020cdb00208017400b20079000e8196c0a8a076303628376c0caa014f00fb8044401ea01c701388031c1e0606610106c43340c9101c787a48274400020cdb06ed81b140076063f032f8007400f2065b02a28010400ba010700058198c0582065500a7807dc02220059010f83c540d6a06e90760810340cc2047703b7827dc0a16019b8398804be0eee0c8c8088c18fc0cbe065700c48196c0c7a09d105a6818e40ca20075084d83b0416e1000b87a4818fc0076065f00838195c031209d100008336c0082005d002c800740cb6007903b181b141bb603f501f980fb40ca20bef0329830bc0caa0c330583819840012000b0135843341262064707fa81924015a0d5703314041e1e92063f04e88000419b60041002e801640076065f000e8196c00f206c506ed818f4169a063b031c804440ca20bef00ac80644020e03f301f68194c0caa06eb04e7835ec045e000900058191c1fea0663016082b7a020f09d100008336c0222065100ac800ec17de0f49031f8010400ba0059032f800740cb60019003c815140ec606c506ed818f4169a0639009781ba4058e01070322802a41bca08e9010f81d4c032b0cdd0262404be1e92063f0000800ec0cbe001d032d804bc080a007902a28274419b60041002e826c400b2001903b18193c0c86066103d281dbc219a09f702848142c098a051b03988132c09aa076708494041e1e92063f0000800ec0cbe001d003c8196c0a8a09d1066d8010400ba09b100888194402b20bef002c81d8c1bb6063d031d81ba4058e01070051802b40c9209df06e580d7c06ca089f022083d0a020f003b032f80b1c1e92063f0000800740cb6012f02058196400f2054504e88336c0082005d04d8804440ca2019105f78014c009a005903b1818f40c76064303208066c0caa045102278114c020e0441060782c940cc60dcb045880e0404820345045f82fa404ae0649080e81f0c1235012f87a4804bc0c7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b061280444017e0211032c825e40522000301c081acc1b42027b00d3811da0423040d02248264a00070211003c81d8c00760f49031f800040cbe001d032d8151413a20cdb00208016400ba004d00298041c0cae0189000880814041e020b00ef8076417de00f5000c8079c0c8a064f031e8190c0c760823077e8192400360c250088802fc06d2) (ReplayFast.packedGroup 0 0x70bef00ef807640c8a00f5041183bf40c92))))
def a17 : List (Nat × Nat) := [(1,0x8003e01e20e807083501a00c206082d01600a2050024811408003c81c40dc06c03481800b005502000d005002100f0070032011), (5,0xf106882d00e2034), (8,0xf105a01c40d0034), (53,0x2980cc03a81b00b8055028013402a00c), (88,0x10007f03f41e20ef07403841be0d0067832417e0bc05b02200f8048), (95,0x2000fe07e03e01820b4058028010007d03a01b80d8066032016008003801b80d003c01c), (114,0x7f03e010007f03d01e40ec074037016007c038), (131,0xf106a82d00e2034), (151,0x1fc0fb06f835819c09e), (202,0x4001e20ec074034016006f), (204,0x17c07e02d013c08003e81e80e806c02a80d003c01c), (205,0x1fc0fb06f835819c0bf), (227,0x4001e20ee074034017a0b0), (250,0x17004001c40dc06c034013c060011), (262,0xfd07883041680b0050010006c034), (264,0x10007f83841ae0d00648084032011), (265,0x2aa03fc1e20e1068033c19208e0450138014006), (271,0x2b812008003881b00d004f01f00bc022008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x345045f82eec15a6081f0596819841e0a0357004681a6c0d3208c1045e822d4116e066703348279c101e096b06718310418e900218802818fc202e0639031e82744169a063b046280a940cae041300548193c0c8606f3061e805fc0d7e0227003d81d740d0606eb070c81fc407ee015502cd8168c05220303047882c4c0042031f060c40a960d0600230647400860002017f03758193c0c76063d032181bcc0c7209d105a6823140d0601550148839dc06061005031f802a4187a1017035f8089c00f605a302ce8166c0eba0231011181fc407ee0413047880f14063e098b062182fc40242012500108167c0daa047902d080a941fae0ffb0026838ca054b06630000839dc06061005031f802a4187a1017035f8089c00f6007f003b81d740572063d0321818ec0c9e07f101fb80bc40ea20741040f8165c053201f907f980a940c92024104b48196205330663032383f7c20d502918802818fc01520c3d00bf8405c0d7e0227003d8166c00fe007703ae808b4044a0223031e8190c0c76064f03f880fdc0002064b068c80b3c00b20661040a838cc03c60ec3079e83f5c010e06570323842a411e20a0303a181d040f32048d024282ab4121202ff017c8324a05070c3d0375840140c7e00a9035f8405c0c7a0643031d8193c0fe203f70000801ec00fe075d003b8080404d60303032580b3c043a003707f48191c04ff093507ef409ae000207d707d883fa404350201800082ba41c0e02010167800dc1fd2066308598192a04cf1005031f802a41c32017f035f8405c0e1e063d0321818ec0c9e07f101fb8000413a20b4d031c82f8c02aa0267032b8104c072603c502de8064404d6064b05898198416c202250113836f41b6d026b831f8064400020e7305304099e02aa1005031f802a40d7e10170000818f413a20b4d031d818e403120e7b002c8192c194e01ff8330803e60ede053b04744025e1fae0639031d818f413a20b4d0461840140c7e0031035f8405c0dd60bd30387800040eb2076103238192c00c60fab01678089c012e0283046883e5c17a2021d07de831e401f201ff066082bbc0ca9017f831e8190c0c76064f03f88000402fd013b837581d740c8a1005031f818f40c86063b032781fc407ee0001061e804ec0fae02db0384819541b5e017f86758079c03d60d47032f404ee0eb20647001b8318c0d06075d0322830f40de206eb03b08192c200a063f00528405c0d62063d0321818ec0c9e07f101fb8000413a20b4d031c8016400720ceb00f3807ac0cbe0a45020c8351c0cb203bf049980eb41316065500be800240cae0e3301c4816c40446013b05c483fb400cf02d50239400e61c8a021a801bc0fdc03fe01fb00fc83fa40caa0d1b0331400960c72063b031e82744169a0759032381d740c8a0063046180fdc05c6002500ff807ec1a3606548012c18e40c7a09d105a681d640c8e075d03228018c19ce068303b08192c200a063f005280c1c13161017031d8230c0de20c3d00338190c0c9e07f100308192405c60969032c805f40cae038902d8815e40ad6041302bb80e440ae6057502a580ba40a9a0555017c80bfc0aca055d03758157c1202055702b1815640e76074703a281ac40a9203f702b78154c0002058302ad8160404ce0a8b00128153c006e018100bf8060c0072056902be816240cbe05510295821dc09be0591023d815b40caa0587022b820b411220daf02bd80dbc19d607f302b0815fc14de09db01d580eb4145603ff0269816340ace058b0483815c40b0a0958801bc40140c7e075d03228405c0ec2064b0052818e40c7a09d105a681d640c8e00630673818ec118606f1061e81a0c00ce0643032781fc400c2064904b48196402fa0657035880004008600370408824e4075a065506fd837cc04c902678000818f40c7602250041808641bfe0265816a80b2c058a0c5280bec008c02fa0a82812fc083c202e09d1066d81d740c8e065500fd81bac0c86063b031e8193c020e064b036181fc407ee03c1000082d340c720fd7017181c24196609230461837e40e420719032b8018c1a8a01e7032f814ac1932047d023a810f41f360fe1082980b4c16b204df0283833da04b7063d0321818ec13a20cdb032781fc407ee03c1082a80bbc05f20fd708794082e0c7a0643031d8274419b6064f03f880fdc0415020f84e88336c200a063f0321818ec0c7a064f00838192c014a03f703f880efc0d7e0663008a807bc040a075900578255c0ca6020b80a281954206208248102c192c0cc602c504e88336c200a063f0052818f40c86063b032781fc40d7e101700008191c12ca014b010e83ee40d5e06eb07eb83f140ca6075d05d3407be03ce065f0331840cc0c7a0643031d8274419b6064f03f880fdc08321005031f81afc000201eb03f98274c020e0115032580294058a00af04b28052c043206eb037483b040ca6066104ab81c4c153e053503a282b241a0e06f301d581f8a0297064703258274419b6022d07db820541fae0117867481f5a015f0643031d818f40c9e09d1066d8041c0c9602c5008a81fc407ee000104f281d64060e02f904ab8194c0dd6098b010c808b404620945040a80324017600af035681b3c1c120124808ac18f40c86063b04e88336c0c9e07f101fb807dc03f206550323829c41fa10111838782f4a020f03f70181803d60ec210548078c05542065009184e883ae4146a0059066d401e60002075b04c4401760a7a04b10668813741232079d001d401061bb6063d04e882d340c76063905e98230c01e20e38801dc286c082a04fc800dc0454022e0d0c800cc1af403de05a900c8835ea002306510742818fc0cbe019106ed814b40002063d04e882d340c7204c304b3825c409320647032a809540d72014b012f809ac216a1021084d8016c1d2d000b83238191400c2000386d380242000309d10327818f40c76064307a4818fc00020cdb003c81d8c0076065f000e8196c0a8a001900208016400ba004d00298041c0cae0189000580044040a020f01058079c0005) (ReplayFast.packedGroup 2 0x227003d81d7400fe0231034181bac0fe203f7000082e8c0fae09e5049683f5c1fd20647032a808141f720085005b823740da206cf033083fec08560cd7043040196200a063f0054830f4202e06bf003d81d7400fe000103268193c0c7a063b03218190406060eb9045581f5c13ca095107d883f5c1fd202d703828191c1fd60c130032819241162))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x965032a802dc2012052700a283fec19ae011b023d8023608ae01368042c192c200a063f080b818e40c7a09d105a6818ec118a02a5032b8104c0c9e06430379830f40d7e) (ReplayFast.packedGroup 0 0x52303ab00104046e0cc20233011881bac1fae02d907f480b6c0c8e))))
def a18 : List (Nat × Nat) := [(0,0x7882d00e2034), (1,0x9704a015c0a803700f807003001780a404c008), (5,0x9704a01680ae05401b807c03801b80d0060008), (8,0xff07c03c41d80e106f03401900c105a02c015208003a00e0068011), (12,0xaa80f906402a4114079027813409202900c804401c00a), (13,0x2920ae03701a006e03001780a401c008), (16,0x171070832418c0b404882100f207102680d0052011), (18,0xff070832418a0b405882841220710280134068027), (27,0xe106482d012208703881bc06802f), (28,0x15501e00a803881b80d806802800e00600290100044014008), (29,0x4001f20f607503a01cc0e106a8308144078), (32,0x2220b4043013c09203701a00a4032011), (46,0x1fe0f907883a01c20d706a83181840af05302880f0070), (50,0xbc04b82500f807083601a00c606082d012208804381e40e206c03400d0052010), (51,0xe106e03601a00a004081c40c0041), (60,0x8003c41dc0eb07402d015e034), (66,0xb883841920c005a028012208404001c40d004d01c00d0052010), (70,0x29c0ff070837c19c06e028013c09400e), (72,0xa003841820b403f81f408203801b80d0060019), (75,0xe105a02c41500a004a024411e08603c81c40d005702a8134068029), (87,0x3a01c20d806483141680af03f81c40a004801c00d0060010), (120,0x1f20e8070832416807f038814409a034), (122,0xe806c03401920c206082881400920488228090010), (124,0x3f41f00e106082d01600a80500260080038), (131,0x7403841b00c906103041440920488228090010), (136,0xb4048823410c034), (138,0x3a01c20d806482d00fe0710378120068010), (139,0x34012208e0440104042010), (141,0x2e20e106e03601a00bc05a0278138091047821c0f8071026810407e034018009003800c), (157,0x3841920b40588280122087038814009a034), (165,0x17106803001680ae04402000dc03e01c00d0060010), (190,0x4c02100ae05502200e004802000c8030010005), (191,0xe1064831816809103881a4068029), (247,0x1fc0e8070832416807103480d0052010), (255,0x7c03841820b405802a014009803e0100070034), (256,0x2e00e106482d015209104381e40e206802680d0060011), (258,0x7f03401920c005a02b80e206e03400d0052010), (261,0x3a01c20d806482d015e0710288134068010), (263,0x3f81d00e106c032416807102400d0052010), (301,0x7403841b00ce06482d01600ae0460120068010), (303,0xe8070836019c0cc06482d01620ae04781c40a004d02400d0052010), (306,0x70835416809e04e024811408103c01c4082034), (307,0x1c20c906302d01600a8050024410a0790388134068029), (309,0x5c01c20d005a02c0140091044021c0e206c03400d0060010), (319,0xd005a02c015e0a6048823811007103780d005c010), (321,0x17009403841920b4048821c0f20710340134068029), (328,0x2e20e7070832416809104382100f207102680d0052011), (332,0xbf03f81820bf05a02c01540a604702000f207102f00f806802e), (338,0xb882100aa04d0148064010005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63d04e882d340cda0ce7001881c3c08260657020d8190c0c76064f03f880fdc04c2026f002180114065e004d00298009c08ee0cc1048b81f9c032e016106c9805e40d1604450391400560d8a000106ed840140c7e0639031e82744169a066d0673800c40e1e0657032f8190c0c76064f03f880b1c184a012501388098404da004300228005c002a002705b08079c0c8a0733054e8245c15ce06528092c197c04aa097900f48079c1dfa0648808dc3ae40c7a0643031d8193c0fe203f705f181c3c081a065902098195c0832065f08028119c08d6011b004e83b04024a0733009a80dfc0702034503248091403020433021b81c940876065303308245c16ca026d00a2406060e6600010387810340cb20413032b810640cbe1005031f818f40c86063b032781fc41bce0a9d048b8194c034a0b650703809b4028a06610213805fe12be095d067a40516058e0a14809ac1ccc0e1e06570802818fc0c7a0643031d8193c0fe206b303b781db40cc20c9b06f380b1c034e0a9d048b809ec0ca60131814482d92024b065f031f8191411d201e7035981dbc0ed2076d03308326c058e0130804ec3ae40c72063d04e882d340cda0ce70321818ec0c9e07f107ec81c3c07ee02f105f181bc408260657020c840140c7e065d004e823a40eda0de70092402760cba0eb90206819640832065f0802818fc07ee063d024a83a04187607ed056a81af407020cdd019880d140b2e06470324831341492009d04cb4046e0c7a0643031d8193c0fe203f705f18376c081a06590802818fc0c7209d105a6819b419ce0031038781bc408260657020c8197c08ce041b0112808ac0236011f032e8192c0136004500138049406fe0381047480d04092a0e810324831340b2e0a488092c1d2c17ba085e808dc401408360419032f810340cb2063f031c818f413a20b4d03368339c00620643031d8193c0fe203f705f180894023e064b038780bc408ce011b00aa8053c002e0653032a8223c08660425016f805c40e45011f86ed818fc1b820a04808dc3b04051e02710118810340cb20413032b810640cbe04670802818fc1d72011b03308326c058e01a7013d81acc06fe0381005680d0412f20648808dc3ae40c7a0643031d8193c0fe203f705f181c3c08260657020c8197c08ce1005031f836040ede0ad3021b810e40d0200ad06f381f9c12ea08e8803fc0fdc0606087b032f81d840c7a0643031d8193c0fe2070f0178832ac1fb2041301c98218408f20663003f8032407c203c502cd8099a0193065500e0807dc01730d21009a401fe0e5e064f031e818ec0ca60acd03d981d4c0f4203db03ba820fc0caa0723065f81a2c023e0d928010c104c04660223035f840140c7e063d0321818ec0c9e07f101fb82744169a0639037982314187a002103298298c1ffe042901c481c4c0f66066104e9801840c96030307ed827b4180609ef07eb81c241fd2067f003e811e4029e0a5502dd816dc026d007d80ae801de00b60e328030c08b4044e06bf0802818fc0c7a09d105a6818ec0c720eb9005280b2c0da20aa50732803220043064f031d818f40c8606f3061e818e413a20b4d04628104c045a0225035f8405c200a063f03f880fdc0d060021032f801840c9600a5003e801dc060e02ff017c801fc074e03ab01d080eb40e1a06590545819c4017209d301c8802ec021f02cb0510402ee0c9e063d031d8190c1ac100b9832a80514200a063f0325802940cbe06eb0209808c4045e022d011381afc202e063d0321818ec0c9e07f107278126c0eba0085050480484024a06d5004380d2c15fe023d01948198c041e1073062c81cf418aa0ae28043c192c0cbe06bf031e818ec0c920e3107138150c1d49008580c08043a00ff064f031d818f40c8606f3031c82744169a08c50341800840cbe0061003e801dc05f203070802818fc0c9600a50375830f40826023101168089c044a06bf080b81fc407ee017f072783f3c0936081104788054401b605d102f2804840b620125087781b540302065904b48398c1c61007d8802818fc0c9600a5032f830f408260229011381afc202e063d0321818ec0c9e07f101fb83f5c05b2070907f48191c02fe0d0d0727819240936034b0478828640b360204803bc40140c7e064b005281bac187a0227011181afc202e063d0321818ec0c9e07f101fb81f5c02aa0059009d83eb41c6607410004805fc1c9e049b02cd823c20013064b000080e840e1a065500048191c121610a90032c0b140cc50061832f830f408260231011381afc202e063d0321818ec0c9e07f101fb800040a820303075581d8400ca0fdb017881d540ea2074107d7821e41eba03470125801ec00fa0649067581fcc13a60ad90030824cc0756098b01c88191c066a0655074e8092200cb076101818150404520227035f8405c200a063f031e8190c0c76064f03f880fdc00020fd7016c81c241fd2064700bf834340c92034707d78277c1c16095101b18016c180a0fe48010c1bac0c9e063b031e8190c0de604130138808a4044e07f101fb8386403ce0085018180084124200648010c02140606064f031d818f40c8606f3061e8089c03ce1017035f840140c7e00a9003d801fc00ee0e190209809c407ee05a3001082c4c074e070b033081964058e018305de8095c0c9205a7012083b740cc500858327818ec0c7a06430379830f4044e01e7080b81afc200a063f0054801ec00fe007703ae818e413a20b4d046281a0c045a022303f880fdc0c9602cf005c8021402aa0021002c838cc0e120fad040a8021c0e821132805cc192c059e064f031d818f40c8606f3061e8089c03ce1017035f840140c7e00a9003d81d740c7209d105a6823140d060413011680fdc060e02ff017c82054146600c9033081acc0d9606cf02158046c0522066304b28283c017200bb03248364c176a02ab834681c8a0523066102158193c0c76063d032181bcc187a022700f38405c0d7e1005031f802a400f6075d03f880fdc103605270479820740eaa079f017780a441211) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63f00188195c0086016106b4820740ece019707c28379c008a071d0025801f408ee05170646834b417d101978330820740ece0d810387818f40c86063b032781fc407ee0cc1048b80e5c0fce019d023b841a40fb60801028b81ddc0303077d0282405860cbe0125009ac07c404b100438206819640832065f0122836040d020ddb0802818fc0c72) (ReplayFast.packedGroup 1 0x21c40141d72076f047482b4c068a0649012281ccc0e1e02f101c081cb41b02068100aa81bac0d8a011b06ed818e413a20b4d03368339c1fb2))))
def a19 : List (Nat × Nat) := [(4,0xc906383001680b0055023810e0710360140070034018008002200f), (10,0x1f00d4064830416809104281f40e205802b80e0068011), (16,0x2e20e106a832416809104201c4068029), (33,0x29810007e83e01c20d906b03501a00c906082d01600a0049024411008503e01e40e205802b80e0068011), (48,0x171070833416809104401f40e206802080d0052024), (50,0x1fc0b404081c4082034), (59,0x2200b4030814006803000c804401c00c), (62,0x2200b4038818406803000c804401c00c), (63,0x14e07083701aa0c906082d012208503881800a00340148078038007), (66,0x148034015c0a00490230110032008), (67,0x2800e106a830016c0b404f02700f007102d00d0052020), (78,0x10007083641920c105a02c014009104281c0070034), (92,0x14e06c034019c0c906202200dc05e028013c01c007), (93,0x1f20e607203841aa0b404f02700f8034), (100,0x5381be0d806803381920c405a02200fe07102800d001c007), (135,0xa003000fa07102080e0060020), (141,0x7083741b20c906082d01600a00488214070034), (143,0x11805a02600f205802080d002c011), (146,0x17807c030416808804001d00e205802b8154070034), (152,0x17d064831410a07102e015409a011), (154,0x17807c02040f207603a01c40b0038), (162,0x17807c01f40f2076038815c0aa038), (176,0x17807c030416808803b01d00e205802b8154070034), (191,0x1b40c105f82d013809204501c40de034), (192,0x3f81f60ea073836817407a), (341,0x17409e04e024811405b)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8050111808a4046602b9001a8318c0626032703a681a5c05e2084707eb80b6c1bb6067f032a801f4029e0479000f80704009a0053009b80a9c0db60ffa801ac191c0c7a09d105a6818ec0c7200428011c40140c7e034f00138197c01460649005483ae40ec20ad3033081ba40c8e0001031e8190c0c76064f03f880fdc13a20b4d031c800d4165a081f033180d9415e201f901148008c00870bd3046181c3c0e6609a30514400d61d72076105698009c0cbe0c9b033080b1c00021005031f818f40c86063b032781fc407ee0753035981d2c0eda0951065480c9c0ca60313058d82f4c1bce0a9c8013c1d841d720015031e8190c0c76064f03f880fdc0a820faf0705825440b4609b48011c40140c7e0c63001181bc41d72076101a782b4c0cc206e90000800540c7a0643031d8193c0fe203f7070c8028c0152004901638326c0c92021d076880c4c04e20327012e81d3c0e96074d034b82da406fe0b2d01788211c0e12070506ed831d417e20c8b022d82ff2002b1005031f818f40c86063b032781fc407ee04190209810340cbe0657032c800540de60027075c81d84006a00a300548026c015a064903228197415a60c23066c80c4c0cc20647067080c9c058e06bb03a58010a006b063d0321818ec0c9e07f101fb80274006a0045835d81b141d690035808d80fdc0c7a0643031d8193c0fe20419020d8104c0cae0015001381d84013a007b000083ae4200a063f031c82744169a08c50011832bc0de6040d032c8197c006a0653060181c4c1fb60a4b04f58053c13aa0709016b81c1c1bb6067f00228329c0cc2076f029d82b4c2012082101c080d141c4900458802818fc0c72063d04e882d340c7608c500118190c0c9e07f100f4807941dfa03c305038192401d60697046482aba006b011b01fb818f40c86063b032781fc40832041b02098195c002a002703b08027400f600010802818fc0c7209d105a682314004606f30206819640cbe068303758039c02c201e900f883bf40c92003500b18376c02aa004501128232404320697001b821c40c8d016383eb83bcc05d50161804e81bac023603f7031e8190c0c76064f03f88106408360413032b80054004e0761003d800040c7209d105a6823140de6065f00b081f5c11fe02eb07d882aec04d608ab016b81c1c0e9a0ca701188281c0cc20beb0246812140a7601a880b0c0fdc0c7a0643031d8193c0fe20419020d8104c0cae0015001381d84013a007b000083ae4200a063f031c82744169a08c5001181bcc081a0659032f8376c0402015501128329c155e066103248051e068a0ad2808dc0fdc0c7a0643031d8193c0fe20419020d8104c0cae0015001381d84013a007b0802818fc0c7209d105a682314004606f3032f8405c0d7e01e7008d81a0c0dd60c8f0100809aa0237065f00f381afc00020761032b818ec0ca60c0303898292c029e09d50653819840ede053b03d4810c410420c9705e681d5a00f70001031c818f413a20b4d031d823140c9e064303798197c200a063f03228405c0d7e01e7061e801ec0c06065306018292c029e0d350653803ac01a305cd033040276004e0761075c818e40c7a09d105a6818ec002a08c503278190c0de60413032b810640cbe1005031f81fc407ee065d02a2800c413aa02f104238191c05ae0ddb002c819fc010608e903a98217c1b460b2501db8025c0d720ab0804bc2fe4084a06528041c19740c7a0643031d8193c0fe203f7024a8166c0f76091f03d1843e200b3065d0327818f40c760643073e819120063076103aa81d44164e091e8013c104c0cae1005031f818e40c7a09d105a6818ec002a08c50011810640cbe041b03218193c0fe203f7032583704004e065d03b2800c413ca02eb055d8191c0d0e0653035b8039c1d36004b832e81d94200a063f01fb83a7c12ed0031832e81d940832065f0325837040c72063d04e882d340c7608c502098195c200a063f01fb8376c0cfe005903608078c01a20a330330825dc076e0e9f02e64009e0832065f0325837040c72063d04e882d340c76001504628193c0c8606f302098195c08361005031f81fc407ee06c301678009c00620ddb033f801640bd601e303298300c0096071300a783eb20063041902098106c0c9e063b031e8190c002a06f300138192c0cbe02cf0361800041b8206570802818fc0c7209d105a6823140046040d032c81fc407ee07d704f280bac1f620abb07f480b5c0c8e0687032981bac01ce021905cc808b40462014b07cc80484016e01a306c94009e0c96065f016781b0c00020dc1032b840140c7e063d0321818ec0c9e07f101fb82744169a063903a481d140eb2075d032381914006e01e7061e82a94202a026307e98087404aa00c7002c83b041ad20c9b048280812002b040d032c8104c0cae0419032f8106c200a063f031e8190c0c76064f03f880fdc13a20b4d031c819b40de20ce70018800540eca075903b081d740cba0647032581914059e006306e08405c03ce07b707bb8020c04c600590022809540fae0027064d8025c1b010015820681964200a063f031c818f413a20b4d03368339c0062070f020c8197c08360643031d8193c0fe203f705f18376c002a064b03608370400b2011f0025803441a32066106c081a04155a015500a3819740caa0537075f400560c7a0643031d8193c0fe203f705f181c3c081a065902098195c0832065f0802818fc1d7200150051802a4013600ad0324819140cba0ad3076881ccc0d8a0661067080edc064e02c7048b80c2c1bce064703b68010e161a0bce800ac00540cba0545004e4005602360eb9031e8190c0c76064f03f880fdc17c60ddb038780bc4081a06590802818fc0c7209d105a6819b419ce003102098195c0832065f020d800540cc2076f0569814ec070208e901a281cb40c9202450021804a404da017b002280cbc02c2002700b1811dc1ad20cc100bc820740f9201bd03314010e081a0659020c8197c0826041b031e8190c0c76064f03f880fdc17c600150330814ec0085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x365035181a6c0d3209df003e814c40cc600c100218201417820429021780b7c04a60237011c8194c190e0b41060a8195416920049807d8238a00870015031e8190c0c76064f03f880fdc17f2047900aa829740191001f8000818ec0c7a064f0768833841d720761056981984058e06e90323840140c7e0b2d040f8198c06c2036501ab82bc403f2) (ReplayFast.packedGroup 0 0xf7075305b683ae415a60661016381ba40c8e064d0320800d4011e))))
def a20 : List (Nat × Nat) := [(10,0x3841b20c905a0280122034), (15,0x3841b00d506803041780b805b82d015c0a9050024411007903880d0060028), (17,0x1c20c906082d015c0a905002440e206802a80e4068030), (19,0x1f20e106483041700b40548280122034), (24,0x10007c03c41920c105a028013009104681c0080038), (26,0x9703401700b705a02c015c0a9048822010c06e01f00d0060028), (33,0x5381d80e106e03241880ba05a028013809104601fc0e206001a004401c007), (34,0x6803081680a2050024812208a04401c4068031), (36,0x17107301d80dc068033813c04c007), (37,0xfd070832416809104201c00aa04d01c00d006000c), (44,0x2000c905a02c014009104381c0068028), (61,0x17c0b8853829812e08803841aa0d006483101820bd05d02e016e0b405802b81520a004e024812208f046022811008603c81c40dc06801e00e406803001400980320140088038014007), (65,0x10007083241680b0054824411e08703800d0052011), (75,0xec070836c1a00c405a0230098034), (104,0x7083401880b404881f0098034), (163,0x7e83841820b705802a4140040), (177,0x1d00d006102c01520a2050024812208a044021c050010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cd0036831340c8e007303224048e0cbe064f032c83224177a03e10168811d2023b063f063180e9c0ce20aaf032c403f6014200c9032981bac00b6064903b080fdc0c7a0643031d8193c0fe20045001180054200a063f03eb824b405d60cab032a81a1c0de607090135808c401b600a901e28262c12c500a180648194c0dd6065f002d8192407ee063d0321818ec0c9e07f100228008c000200150802818fc02a602cd00c68028413f207d706558090c048a024703798198c0cb200fb838481c14112500c9832f8016c0ec21005031f818f40c86063b032781fc4137a00c900ae802820193005b007581d840c7a0643031d8193c0fe209bd007d8376c1fb60fd703898197c0c9203f700228008c000200150802818fc13a20b4d031c82c440cc206e901638032415d2021d072983fa40caa0bd30461834b4071a002f032380f1417f6006d01d1810a411a600c68064c197c058e0023000a840140c7e063d0321818ec0c9e07f101fb82744169a06390119809c4177a00c7032c810a407120a55059f8228c074e04790331819541186014f0064403ee0cbe064901fb818f40c86063b032781fc4008a0023000080054200a063f01dc816e4032210c900ac8173401f900eb802d819240ec203f7031e8190c0c76064f03f88011400460001000a840140c7e00fb032f803ac137a0fa908268056403220b11007ec198416c202c7013883c0c1ada00c68075c03ec0cbe005b03b083ae407ee063d0321818ec0c9e07f1002280004002a065303758047421920151006d803ac043500db88648194c0dd6005b032481d84004600150802818fc0c7a0643031d8193c0fe203f70118802a401b609e5049680bac0caa00e903438305a01b70023002d80fdc0c7a0643031d8193c0fe2004503248089c009e02310329805441b6a06eb03b0840140c7e09d105a6818e40d02083100398036c01fa064706738318c1fb2002f0862404760ca606eb007d8197c00b6064903b083ae407ee063d0321818ec0c9e07f100228008c002a1005031f841541f6a03bf0340802841316011b0118802a40241011b80008381c01d70b6100758198201f7005b032481d8407ee063d0321818ec0c9e07f100228008c0002001504e882d340c72002703228405c1536022700958046c0ca606eb008e841541f6a03bf01e082ba40d02098b007d8070c0241011d8375818e407ee063d0321818ec0c9e07f1002282744169a06490013819140046005b080b82a6c044e054103b083ae4000200150864830fc02a204f507058403c04360663058783eec1fcd011b82a081d841d7203f7031e8190c0c76064f03f8801140002001504de83ea4209a082f06e3821ec09ea0fbf03df81984042e043301c080afc12be0662802dc1d8400020015031e8190c0c76064f03f88016c0ca60fdb005683ea403d601e503228378c0cbd00ad8670812740cbd005b832481d84004600150802818fc0c7a0643031d8193c0fe203f704e882d340c7206eb005681914202e01e70684807ac0fe609d3032f841541f6a0fa904c583b9401f6005b082d8413c0cae107901c9844c4099e0655009483fba01f705410321818ec0c7a064f03b081fc4002a0fa9080b819241d721005031f80fdc13a20b4d031c813d408ea07bf075180e04024200fb017883f5c1c8203e103848195411860ff100178236a01f7073103f880fdc0e1e071103798257c12660a450646402b60dd60761075c80fdc0c7a0643031d8193c0fe20045001180004002a1005031f819340c82063900138127c0cbe01e700f28077c03b201f1082a83ed4077e03c107d481a04131600ad032b8062401ce046f0118809b402de0289002d8013400a6021905cd803ac0cc20c9b00d08200c04f6016b037181b340db20b488075c18f40c76076f029d80e040f7e0473021b805fa01cf06eb009082a1c1932053b0330402b60c7a0643031d8193c0fe2039301c881bcc21f2070d077880bc200e7064900138197c0c7a064f0321818ec0fe203f704f2840140c7e00a10056801cc0ca500ad8138808cc0cbe0023000a840140c7e063d0321818ec0c9e07f101fb82744169a0639058881c4c1fb60c7d0330827541fae02c700638230c08520389059f811e4019206628039c0fdc200a063f000a8008c004e00a9015c809c404620225032f818f40c9e0643031d81fc413ca0ddb04e882d340c7201210091801cc08ea07bf005581964030602450557809640ce201650462843b40cad00ab831e818ec0892044d02258111c0cc60b25032a80b04048607c303e3401ce13160271032f840140c7e063d0321818ec0c9e07f101fb82744169a064d0320818e40a8e053b029882ef40cc20663032c831dc1e060d57011b808e403220fcb069780f140caa03a7008e82f4c11860fcd0336800bc198e08cd00398239a015302b901388197c1d460547029d814c4177a066103318196403560c77023c809e4089a08eb0051c07dc115100a1802d843aa004f034d0013401160c9e063d031d8190c00890023804e8192c01420647035d8008a0143009d0325840140c7e00a30322802a40142065f0324802960a820e3c8051c02740c9607610802818fc0c7a0643031d8193c0fe203f701a78009c0cbe00a30054819241846030b049782f4a013b1005031f83704014a065f08688191200470647000080054200a063f031e8190c0c76064f03f880fdc1d720761001181914015200a100558197c0c920ad302a083ebc00f6066107058277c0ea20951033181ba402ba05ad016480bc403f2021907eb8088c04520991003e4008e0ec20eb9032380004200a063f031e8190c0c76064f03f880d3c15a6066103748009c0cbe00a30054819241da20ce1003d8198c15e201f90011401ee0a6209f28011c0a3c0466023101148088c0c7a0643031d8193c0fe2000101a78009c0cbe1005031f802a4014606490768833840046065701fb80054003e075103a581d84064e031305e98267c0726063904e882d34118602f107eb80c5412a2076d03b481acc00f5) (ReplayFast.packedGroup 2 0xeb001781504093610250322813cc202e0a9b056983ebc1c160227033082b1c12a1002f80758016c0c920761075c80fdc0c7a0643031d8193c0fe20045001180054200a063f04e882d340c72065f00648194c0dd600a1007e8376c0d020155008d8089404620271006d802a40242098b01e281e1c023a0bd3046181c3c1fb2002f01788048c0752))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x230000840140c7e10d5055f8194c0e2609bd081c82b1c1c8e01470330400be0ec20eb901fb818f40c86063b032781fc4008a002300008005413a20b4d031c8192400b6) (ReplayFast.packedGroup 0 0xb7))))
def a21 : List (Nat × Nat) := [(17,0x7083241680a004881c4072034), (19,0xf907083241820b40548280122034), (23,0xe1064830416c0b405002440e2034), (34,0x6802d014009104401c4068031), (45,0x17007083401920c105b82d01600a004882200e20680308100068030), (61,0x3fc1c20c105c02dc140040), (78,0x1920b40488104072034), (81,0x17e07f02000fe07a038817809e037), (82,0x3e41c20c105b82bc140040), (84,0x17107c03841b00d006082d014007103401800ba04d01c00dc068019), (85,0x2fc100070837c1b40d706082d015e0a003c81c406e034), (86,0x1e00e906482d00d2034), (115,0x5301c20d806803301820b405001c40aa050026811006800c), (125,0x7f83d81c20d806b823c10e056)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2c7034b81aa40d2606470063801f419ce08c5018d819e40e1e039304cf8245c1b6e00470178834b405e6018300c88013400a60017016e819540cb203bf01e2801fc074a0423025082c940f72077b0587807f4134d004380508016c051e02710119808a4044e022308028008c1d7207610017801b40cc206e901fb818f40c86063b032781fc4008a0015031f82744169a064d0320818e400f60663015f803240cbe00c700318191416da006f01c281d4c0d66074b03a881da40eda0327017880c2c0626031507eb8191c17a608c300fc80e4c133e00350047803040d46007d0021810bc100a0bc1060a809f405be023905a380a4c009206548037c19141d72007b033181d84008a035f01b28191c003e01f903a58244c006900638802818fc00460eb903b0800bc00da0661003d8198c057e00a1002d809c4044e00c900638376c07ee063d0321818ec0c9e07f1002282744169a06390010819b419ce00eb02ca801bc103e089f01af80d9403f20063072b401be200a063f001183ae40ec2002f00368198400f60663015f8028400b60271011380324018e002101c981c3c0c7a0643031d8193c0fe200eb03998245c05e603f7000a8166c078a059901df81214133e05a3031c82744169a066d067383f6405e2065f0147808cc0dd2064d032081d4c0d6607690021810bc100a0bc1060a809f40d1202dd016f808e4168e06470610808fc00de08e28075c1d840c7a0643031d8193c0fe2063904e882d34200a063f001183ae4005e006d0330801ec0cc602bf00508016c04e2022700648031c0042066d067383f6407ee070f017880e4c1bb6023301118011400020e4f06dd840340d5203850323801f40ea6076903b680b74100a0042806dc376c0ec20eb9031e818ec1c1609df02d1836ea01930ddb075c81504004e09df06dd819120143005b01188401400460eb903b0800bc00da06610000800540c7a0643031d8193c0fe203f7005683bf403ce01eb04e98197c20aa0fa902a080d1c0ca60e0b04c58284a00b71005001183ae40ec2002f0036819840dd203f7031e8190c0c76064f03f88011400020015002d802b41dfa01e700f58197c20aa0fb502a080d1c14320e3f07058198c0c8e10d5056b4016e200a0023075c81d84005e006d033081ba407ee063d0321818ec0c9e07f100228016c1956026b03794016e00b61005001183ae40ec2002f0036819840dd203f7031e8190c0c76064f03f88011400020015031f82744169a063906ed803240c8a00a101a38197c058e0ae907298194c0caa071300c7834b410c2064708068198a014306e903b083ae4008a0001031e818ec1c16007b02a3815040cc60ae90729802840cbd00c988028008c1d7207610017801b40cc206e901fb818f40c86063b032781fc4008a0001001380d140cbe007b01638198c15d20e530050c2bc40ca606550323801ce0e260d2c8036c422c0ede053b056980d1411d1005b801781d841d7203f7031e8190c0c76064f03f88011400b5) (ReplayFast.packedGroup 3 0x64b00228008c00021005031f819141b86075d045582e8c0cbe0353049680bac1f6209e3032980b3c063a0655007481a1c0e9a06f303758281c14f201fb016b81234090a022d01188052c1f320965005b800bc0cc208fb02938142c11e60e708017c194c0c960a1d04e6801541b2500178011818f40c86063b032781fc407ee1005075c81d84005e006d03308016c0462001703eb82794125a02eb07d882aec195600e9034381d340ca606f305a781c1c0cae002103228010e068a0326800bc028400b6027101198089c044a022308028008c1d7207610017801b40cc203f7031e8190c0c76064f03f88011400020015031f82744169a063906ed8010c068e034501a08197c0c8a0e4f07ea81edc1376))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d7002280054200a063f049682aec13c600e9032981bcc0dd6070903f9809ac008f002101528195a005f063d03278190c0c7607f101fb827940c8e0951047f81f5c002e) (ReplayFast.packedGroup 0 0x12613ca))))
def a22 : List (Nat × Nat) := [(11,0x7083241820b405002440e2034), (23,0x1c20c905c82d014009103880d0050010), (33,0x6082dc1600a90530290110028), (35,0x171070832416809104201c409a0340148064010005), (36,0xe106803241840b40580288140092048822811007101a00a4020008), (54,0x3f41c20c105b82d01600a004c0100070034), (57,0x38419e0cd0578280122088), (109,0x4a02000e106c03401820b805a028012206801c00d0052011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2218 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2218 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2218 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2218 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 26, outRef (256+i.val) < 2218 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 282) : outRef (i) < 2218 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 282 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 282 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 282 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 282 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 282 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 282 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 282 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 282 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 282 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 282 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 282 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 282 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 282 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 282 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 282 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 282 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 282 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 282 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 282 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 282 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 282 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 282 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 282 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 282 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 282 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 282 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 282 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 282 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 282 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 282 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 282 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 282 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 282 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 282 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 42, newAt (2176+i.val) < 282 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2218) : newAt (i) < 282 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8052
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8052 < 282 := by omega
    have rr := routeEq (i-8052) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 8052+(i-8052) by omega]
    change Replay.Sat f (wantedMask (i-8052))
    rw [ne]
    exact good _
