import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2fc0b542d48b5907b81ea2b1cacb1a0067323588cf233063518d063326c48ba22e462d272c8bc22ec62e71b83040c183070c6430d1ed07af1e907a31e881dd07700f103b47bb03a07b71ecc7b2039c0e6039026609c445009fc3a614881bb06e851f14701b506d03ae02ac0a60678199 else 0x436d0c8081c203441c202441011e04710e2046411804590d304550cf72f5caf728dc8e71cca0e283ca33286cfbb2b0cf1d3f00fb73ee89d533f0cfb3d44cf824dcc1623b8f1f24d0c0e23b4e1424688ea2464bfe71c475e1d99c8c71c04d22cb04d4139cc7d14ccb5a722dc6f0cf4c13) else (if page < 3 then 0x502dcdf7351cc172cdc9271dc7901ca86ff1bf47131c4929f1bd11b046bc7211c812fa1c7d2f91bf11bc46ec7104a6929946b5ce67379cd371d92f843e44f313d44fa14edcdd7349cbf7241c7511f8494122121748592154851cd172f9cb07291c8f71d037642e83780dec38d0e110dc else 0x344d31230d0c325514c5047c8c4c47bd1ee47c51f073e5cf573bdce97385cd6730dca87251c792a4d3262a54aa22a6ca964c289dd4c209d84c194104bf52b44ef49ba4a8d4644ac89b74abd3b74a8896547a896325f097a47949624788971257c9704eb91cf258497550311dd25bd1ce)) else (if page < 6 then (if page < 5 then 0x420d08c53f5503583d093542161373fdcda72b1c7d3e5cfc7522cfc573f9ce47365c7c3dc146c51b955c73f5cf173adce37361c7b507cf0a3c3d4345528f2e5521656506164a38bce2e38ece2d38e8e433905cf07389cd772a5c7a3524d674d11342551956054f95755500d054c40d04 else 0x2b7d9c8651594467b1948651d9be65099fc6529949670d9c2650c889222888b22709a0267c99e671d9a920b587261c07e61f887e160847e51f9182060785e317905e71d4c74f647192d646854764b992c64ac5466195864618c3c40f083c1421107d41fd08853e508142294fb540560d) else (if page < 7 then 0x6d4da10418909c3f4cfd7680dac167f9b1e6af8f1a3cf8f356738f3d6a3d9cd3cf1a8d672da8c3780dfd3794cc83328cd3345d9366a0193864dda7d64d1a7c629cbc52f9cbc62f24c7431a4c70319da6931a0c7169ed8c331bd8c12dbd87f2dc9a7961f4ab12ac8ab42b80add2b7194b else 0x6e2dbf050f99df6761b8e7011b8d676dbed6fb1c0550013f64ff1be46fc53904e49b5c6f8132c4d419606565b876571ba96e0d34f657dbbd6e15ba76ef92e24bad2ea64f9b9d49e92744b251a64615186462920c6dc9122622d889621d12362190f443cd0f26d650f160d18336d59832))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x588961f6f4d6206f556216f596246f49c4158995686b11aca6f25ac66f19c3a6b21bc771215516a51a9b6a5da9953cd4ed53a54e85399a1f6881a235255a095259a0b6f114947021bc0706145051cdbad51d99f86ec1bf46eb1c166fc942150e543c676943f678143b6e3d43d67759d7 else 0x70a17d76d0dc297151c5571597bd5ee17b66ccdc236cd1b377091b265dd97745dcd7876cadb2e6cbdb236c95c1b6c416da5b496cf5b35b175ba56615981c097035c3d5991c0b716daf86be9bf7593164e6bdd6506be5bf65949afe6fe9c356bf1bf96bedbf87165ad057e95f257d95f4) else (if page < 11 then 0x1c286f01b9c6e51b606d31ac86a51a906a21a7c69d1a706961a546931a3868b1a2065318ec62c14c85315f29c685e11c657189c5e582dc3e709d480707142a70093a76f753346ef1ba56e011024319b3d6cc4f1b6c05ae93390beb2d1da1822e19a6660462014518af74397d05f59b42 else 0x10f9614583960c53f11fc47ed0ed422cf2c318cc5d3170c5b3168c493120c47310cc423100c3b30e8c3930d8c2c30a0c273098c23307cc1d3064c08301cc06300cbf62db4ada2ae0ab6263498c2628982254890324088ff23dc8f120807c41d147441d0873c1cec7381c8c71c1c3870d)) else (if page < 14 then (if page < 13 then 0x33b8bec558cf8912c0b2912b0d6612bcd592c84c88320cb1f3228c7c2ca81090420b195128f5a12d00bd12904a102e01f407881df06f01b70674196042c0f202b80ac02a420c04a403b74a9d293a14e8239fce7639c4e6c39ace67398ceb0396ce593634c8e3ab4b0320fce9915e4e97 else 0x69adaa86a9da6a60b1a68681193364c992f67ed93066b19ed67ad91f66398dc67dd9ef6481819647591b605588261d186b61a58666171818605980a60198045f6d7e7361962a4b092c1557d2c02db155d54c1528487c9b63870f80386cf503854d7e1af8d5d1af4bf31a34bf133bc6ae) else (if page < 15 then 0x3eb1a3a33357e217c45052a84a7621e48c32a158e25b64a8f0c858f328e55e841712936b9dbe97171be87169c586ecdc4d70c9c466e8dc496a0da866a15b7e70eda5170e5c3470c5ba06e7d9f26bc9b2767c1af16c75b1c6ab5b1f6b89a8b64499276cb192669c592269b9ab2648daae else 0x4ff93fd2eb519025085e858114bc19055c653955e20c38f7769388c649e58270c890575dd4bd0463d4bd63b16062ed4bb062d514e5db10615e099280c218ce62a8bcf2848a52411983e17a505f5b404fb5130cb55f858b32a69a4629f92fc29aca6d127160962c44863d71a59012da3e)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x6940ef14c1d7405db918c5c4d7164f296a1236caea011c04511a446d05441570558058014c04c014804f014404d01549c100901315478f4d3acd0ae749dd25748dd1f58f061e49fc0c602642b12dfc7944a75909070cbbb46451f52f0915a249cde84670a13458504a4114f8f2f495c9 else 0x13155e12a285ff3bfd7175c44a1429e4a5357d581b15a8a0221ad73a13dcd613798f9527e8a4f57cd5695ce0a703c34d8c297cfbd3ef1a9f5744a8229c5052699170d60e1a576949a4d2f055b13491a5416b089169d12aa5fa1a56570ccff698c774332da4c5dc941921e07633c158d6) else (if page < 19 then 0x9851680e940cd5fd17ac2acc23b29c806a17f8bde56c987908b950757c43a10e8c42868c87672cf47df38d505e23496c7296084f5dbc67d0a98a9963406386d20551154049e3dd47731d90e4c1801a5a56ed45257c0f46457904b2b110ee3c18dfc120446359218ed60491781634a15 else 0xe817582884a11226d77e03ec0fa615c2d40b488c20c603e12eb0664282038b5ffcfa107158a53e0ca2f1da80f6692c0df33554f00f883a2279878433586f82320aac2f602d01b54aaf12e1a3c4fe41116ca0bdc3e3905a20e503c075d75e17645c2036007c16e56d85df06a760f4c52)) else (if page < 22 then (if page < 21 then 0x5a5daf417285fc300527509bc04a09f03a44a0989938a4dce0c6d80d0b885ec61e111f5aed6c06231a472990c330c304855d708c401c55ee37a576346381211abd77915900755e0576009e00de0c2c0fc45756b8074020f0dbd8e91f18a2c172056817417375c2c1fe19b82ad036cdea else 0x49392805b0d7124791b0f516d04121b0a1f3eb4b4452c86fa63e97330b306630b395b96ad056d18244ef41246b92f454d853316a227d54df5a6164632f567c1a61a3f57714685a696cc1280df72864e0e389172040550512d142c728e05b216a850741352502818a090b6d1db628ca04) else (if page < 23 then 0xf206760dfd0c3050087661504d553c97345cf55b619b49416b09a390e1c2bf1bdc0cb2eccf740f70a9703f807a197415023007961e494d93a354da394cd470e7c4c613290d20404a0549f8a0052244c823042690a88e89399816e3d7847b0f3c40e09a02f00e3d96a10504121010139 else 0x2f91fd13fc40d29246682f9014817118fe05e15090af4cfd3590669120037e574d5cb33a80c91cc81c658409244e541c9551c3e00f918ee08419145ae52b10f4c19f4e1410511d832817c85a61400e8a2b205f5005001328d4a4e17d05fa0fc04ed097848c124d7455af8a230695842))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xba902c69040c13454785024022a5c20fab041c12055983862a1928c43a946329157053e643d646210a75cec3384a28e485fc09b03ad06311dac08f61240ee650565828e974815a4e3e1dc020b23744350528127034c0c004985ef1dbd9f95f8d73c21c412848c885602c07710b280c7 else 0x1de08530b607330b014f4527c2c908e58a4052481039f8b6e05a40613bf09eb4ce15c848ad12b45355d23918e6159e15c74560e496211b006bfd17d17485526b3086420d8c10012077b40350cc02495a345fcb1e21e977a2e7428a09b036c2e8d4a8060cb920a4460b49d868a06491e3) else (if page < 27 then 0x60acc601dd57275a2050813689e721610ef5c09721644cc6c317d7e569f8ad82b3400763fd65b3c8564956054312210d6918f520f4a6ca6829f40395af11b746fda9156ad89204ec61d69895fe4840b4343fd0fc430450d142c808060877a6b38b3552cd5215cbd5bd0a0849b5c399fa else 0x2a208860530067458d16f062171d29a45cf0a5cf663418b7a65443df349c1a24f84ef00235a962b298f6465973f2941743152c1240f3474621502a40ad854c24d80a017182ec45b424b08490bd0c7ca672910069613127301e408568c1a31562407708ac646040c3921d1d599406c4df)) else (if page < 30 then (if page < 29 then 0x29997a1231d5b40db42f54e997a016440ff09256940a859d558ed67754195ad00f44320cb15b3626c3394a102923398ab7235403c4fe96c10990c6248d94af4028611097c262177d676352171f6b3432b495416628c4f12006c06f633157d2f2cb9608648ce08b55e33e156956ad458f else 0xfadaa616c16d65bdcbb638cc3703178dbe3185acb08bd16744a116604303d1521ca6e3948e5e0c6825d0fb8c3121dca1d50255d7200424e3265c575a401c2297056601a16920f3100e026941e18dcfaa5b148cd021c03f5c61719181403e0a556b62ebc21808fc3d7098d3f01029746) else (if page < 31 then 0x81ce05b80a20a8846e128822a04f8339f097fddf847db20137e75edd7d51ffe7dd1f9c7b61ffb7f21fb67eee01a7f99eea7dfdecb7881d817771d9e77bddc07661df0787dda87775eaa7a65d7177f5d977ae9e92785dd7777ade1878d0c85010009b12d57030ced7351bb402813904e5 else (if page < 32 then 0x89f227a89f629a8c6629b870a1a889fe32e8b522818bf628f8a2229386b61ae85a23728bb62de857a22f87622878c0a23e87fe1e189aa2698c8614a85021638526264859214e85822618af62ab86b22bf89c61be891a37084de17584da1a587d23768d461f38a86267834e08280b2046 else 0x8e4220d8e32240852e26c889a13e86a63068c5e27989522dd8b6e318888a220852230f8a962908b1613a885a218877e26d8c822a6895a2fa8d9e3668dea2128ce62ac8c6a3378c1219684ae19786563318b0a1788a5e1938c3a210889e1e288a62288ace22b))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0xf11401b511c1ed12d0190c048f07d04809c0ec3363de3cd2371010d90222540bb1241d505d1a313f0e20bc09809609515a1560da02e0e80b613201a01807805402817d00b1621710e41c60561f817513783b0c70e10441430720581b910b009 else (if page < 2 then 0x2241b00860891ae0b907f1230a812015811819f0651d42041690f700e0360391ec0ed0f326620010601d02a32a21537916403222b21c24801520a20c3981100de02902d5af16c1040d101f1520bd0c207e12125604c11d0cc0a004202516a040 else 0x3008a0450080850310fd0e90270ce0f40f61731bc0991aa0b407c15d0cd18a0130c513b05b0811491d01141f71fb1b80520880111860a202102c0b50501380b800713a11f01224103406117e1c110921304e15019413d1ad0431a001603319d)) else (if page < 4 then 0x10f0e713c18f83c06010a14c15f25a0e01e911513107613401703802f1c80d214b0f01261461111760ae0d707716108b15117703b11b00401032614f15308205325516503c16b10d0e60f505716e33b0be15504f04112e04b0060dc1450b7026 else (if page < 5 then 0x12723d0920b30b100f2750590901130053ee83a06302003d0af07b0c31960df16f39700c0020000030ca31e0231b60c403a02b0010ba0660fa1cf1ce05a46409116d1c503f22a0370fb01e00d08e0490ff12807303520510304706a19548c163 else 0x2bd2c016824d1251f511907505e8390681290ef05119217011a0bf1ab19a14705c0f218317215706404610533a0d00241020d60792101b212a15e3960b20cf0cb09d0a110804a)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x895be60d26ec7cd6ee881b20e8f4097974bf76870a6998f18ca8145bb00854f910b1353127438c96fb7860721777a08b56f552453ada9d1b61b28095bc00bc4a3126adb92c9e3b26 else 0x3c9286cae975be9816713c6cf6f84012df6fb7dbedf6fb7c0edf64b7c6ce554995bd1cfab7d984f5953c5e700366836de156aa7ec29764226de4762d0216358254d7a064210d8e40) else (if page < 3 then 0xaeb28982315470f4956086930af9e51a776f97b92df6fb7dbede77b7dbedf6fb7a6e8444b7dbe8634b7dbd6222b7884416fb7cf62b37b7c32df6f702f8f89eb79f5776fb7b594d6f else 0x855bd736f87c6adf6f372d19cb5345607ee9b15bcd233b7dbd701b7f33ede0fb78900ef595956dec3b78745b6f71d36df6fb7bac9f50a2ad95845a2492df6f045bd53209692ede38)) else (if page < 6 then (if page < 5 then 0x12dbd0cfd5424ede96055bedef0b7865e56fb7b18756fb7d26c7099fba2d4293c5bc9276495bc8c3c6e57ad074b7dbde6a39b5bdcc567fdbda16f00be51741b7996a45082d385d6f else 0xb7a34276fb7dbedf6f6f394176f59d58215f95332285168904df6cb7dbda65f80045c36f7bd215b6fb787ede75aa879936f6b935be886c5bedef8755bd4b6fad39d856f02dbede3e) else (if page < 7 then 0xb7dbedeb2b7dbc04a0b7c847b6fb7d2ade7eb79ed0b6fae2c2df6fb7dbedf6f135bede8339dbd016fb7d6edf6fb7cb20487b7d82df6f7e5bedf6fb7aaedf6fb7a72df6fabdbedf6f else 0xb7dbedf6f50dbede0c515bed36fb7dbedf6fb7dbc766ab7dbde96fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbc5071b7dbedea48cc62df6fb7dbedeecb783a276fb7dbd196f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xb7dbe7d6fb7dbedf6f17dbedf6fb7dbedf6fb7dbedf6f2ec46df6fb7dbede7fb7dbedf6fb7dbede5cb7dbedf6fb7dbcc36f455bedf4bb7dbede58b7966df6fb7dbe0c70b7dbede66 else 0xb7dbedf6fb7dbedf6fb7dbe736fb7dbedf6fb7dbedf6fb7dbedf6fb799edf6fb7dbedf6fb7dbedf6fb7bdadf6fb7921a82bb7dbedf6fb7dbed76fb7dbede5bb7dbedf6fb7dbd216f) else (if page < 11 then 0xb7dbedd6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6d)) else (if page < 14 then (if page < 13 then 0xb7dbedf6f65d46df6fb78cadf6fb7dbedf6fb7dbedf6fb798adf6fb7b66df6fb7dbedf6fb7c8edf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbcc16fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f) else (if page < 15 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbede5794d1edf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7cd2df6fb7dbedf6fb7dbedf6fb7dbedf6fb78c6df6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbc616fb7dbedf6fb7dbedf6fb7dbedf6f)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf16b7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f) else (if page < 19 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f1bdbedf01b7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f)) else (if page < 22 then (if page < 21 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f) else (if page < 23 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f295bedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f) else (if page < 27 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f)) else (if page < 30 then (if page < 29 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f) else (if page < 31 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else (if page < 32 then 0xb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f else 0x5bedefb04ccecb6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6fb7dbedf6f))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x5480e4062029a903480a404f52039014809ea414e029013d380a404e007bc052027003c08184082021a1030810404342061010804708104042011a1030808403342041010806708104042019a1010806402384042019008c101080640238408202100ee101080740330404201d00cc201d00c80470810404201fc202100f80660808403e0198403e019008c642231804c00e004001900b00500111804c016004001900b00500111804c016007001900b00500111804c016007002000c80580111804c016007002000c80500116407201900ad9010806402b6403201700af201900b8056100c805c02b2e01900b801eb806402e0079501a805400b5406a015002d501a807402ba807402a0059502a806402b2a03500c8056a80d40320159500c805400b54032015002ea01900a801620050018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100600221008803c0132208f008803e3c05e00f003cf017803c00f1e04f008803e780bc02200f9e011007801ef008803c00f12049008802648064012005c804401200592029004801e48044012007,0xd570d280cf90cca0c9b0c6c0c3f0c100be10bb20b840b550b260af80ac90a9b0a6d0a3f0a1109e309b60988095a092c08ff08e90885082107bd075906f506c70699066b063e061105e205b405850557052904fc04cd049e04700441041303e60382031e02ba0256022901fa01cb019d016e0140011200e500b60088005c002e0000) else (0x6902c812408b64092047022e3813c08e007ae049023801f1c09e049023cf024811c00f5c09e049023e2815408a005c5026811400b8a0550268116a813408a005c5024811400b54092045002e281340920459a0490228016a8134092045a084d68212fa084a682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c0180082800c0040010407803801800830410204101fe0810407e021c102080fc073820bf02080fe040fe04101fdf81fc08203ffe04101f807efc08203f017ff02080fc05ffc08203f01dc101f80ec05f7207901c8066e40f2039014f901c80a40337207902080e6e408203900cf902080e40530407202900cdc81e4072035f203901a8067901a80a40330407203500cc101c80d405335088cd016803c01c00d406402400a4d016807401e00e006a02400a4bc2332f088cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0076f01f80bc057f80bc05600ffc05e02b013ca423329088ca00d003801800a404c0240045481a4072029,0xcf30cc50c970c680c3a0c0b0bdd0baf0b800b510b220af40ac50a970a680a3a0a0c09f609e009ca09b4099e093a08d60872080e07df07b007810752072306f406c606970669063b060d05de05af05810552052304f504c70498046a043d040f03e103cb0367030302ed02d70273020f01ab0147011900ec00bf00a90093002f0000)) else (if page < 3 then (0xc205f02c815eaa149aa8506aa135aa84beaa119aa8446a80d403a01700b00550220053881840a2011e2051024804708144092011e205102680470814409a011e2061028813688134092011e205102681270814409a049d1028813c023c40a204f008e881840a204fc20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781370814409e04da204f02681269e14da785269e141a784470817c0a204fa703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c08c00e9e04b023803e9a149a685069a135a684669a111a603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800cda05d026812f2c09e04d025eb02781340976c09e04d025d242834909ad2425f49094d2423349088d200d0058028012408c04400452019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c01400920440046481a4092045,0xc800c520c3c0c260c100bfa0be40bce0b6a0b3c0b0e0ae00ab20a840a560a2809fa09cc099d096f0940091208e408b60888085a082c07fe07d007a2078c07760760074a071c06b8065405f0058c055e05480532051c050604f0048c042803c4039603670339030b02f502df02c902b3029d0287022301bf015b00f70093002f0000) else (0x7f03881bc05ffc0e206f027f90348124053c40d2049014f481e40e2069f207103480a7c81c40d2049f206903280a7c81a40ca049e20690328127c81a40ce049e20690338126c2157b08556c214fb08536c2149b08506c2135b084a6c2119b08446c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b805802800837c0fe05f027ff030817c03fbe06102f813f0817c09e01ffe06102f813ff81840be057c205f02b813f740fa05d026ee81f40ba055fa05d02a8077e81740aa04ddd03e81840bbba06102e81370817409a01dfa06102e8137e81840ba055c205d02a8137640b204900cec81e40b2049f20590248067640c205900cf90308164033b206102c812708164092019f206102c8127c81640aa019b20550248067081640aa019f206102c8157081640aa049b20570248067081640ae019f206102c815f081640ae049b205702a8066c815c0aa049,0xbdf0bb10b830b550b270af80aca0a9c0a6e0a400a1209e409b609a0098a0974095e09480932091c090608f008da0876081207ae074a06e606820653062505f605c8059a056c053e050f04e004b204840455042603f803ca039c036e033f031002e202b302850256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x2040fe061020c081fc0e20418103f81c40c30207f03c8186040fe079038c081fc0fa0418103f81f40c30207f03e81c6fe161bf8506fe129bf8446fc0fe04001fc0ec06e02f00fbf81dc0de03ffe07b037817e040fe05f01fdf42c37d0a4df42837d088df01f808003e81d00d805c01e7e81f40ea05dfd04081f40bbfc0fa07b035de42c3790a7de429b790a4de428379088de01f008003c81d80e806802c5e01f007903b01d00d005801c5e01f008003c81d00d005801c7c81e40ea059f903c81d40d30207903a80e7c81dc0ea0698103f81e40efee07f03b815ff41ea07d03afa81d40aa035fa07502a80d7e81d40ca035f207502a80d7c81d40ca035fa07903a80d7c81d40e6035b8853ee2149b88506e2129b88446e008003881b80d806802800c3c4102071018f882040e2051f103881a40a3e208103881a7c4102071036f881c40da069f104081c40dfe207103781a7f81bc09e02ffe06f035813f881bc09e02f,0xb160ae70ab80a890a5a0a2b09fc09cd099e09880972095c094608e208b4088608570841082b081507ff079b076c073d070f06f906e306cd06b706a1068b062705c3055f0530050104d204a404750446041703e803ba038c035e0330030202d402be02a80292027c0266020201d301a401750146011700e800b9008a005c002e0000) else (0x384142099010f08304142099e10508264123820a104c8247841820a104ef0828413a091c10508274123820a104e82668413a099048f0830414209fe1050827c123820a104f82478414209f04ce0828413e099a104f8264123700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b20b904c80676414209900cdc8284132019d905c8284133720a104c825f5c12e08700beb826412e0879f04c825c10faa0b504a80575412a08500ada825410a015b504e825410baa09904a8056d413209500aea826412a0859d04c825410b600a004882381180880086802c012208e0460220021a00b00500244118088008688284122011a10488234023a20a1048823744142091047e8824411e08daf047821c01f9e0af048823f3c13e091047d7827c12208f91047821c01f9e091047821ebc12208f043cf824411e087c90548224013520990448026a4112087004c04102061020c081c40c20418103c8184083020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079030c081f40f2071,0xcd20ca30c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a6f0a400a1109bb0965090f08b9088a085b082c07fd07ce079f07700741071206e306b406850656062705f805c90573051d04c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d701a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x1ca0cd0648316000c105f02f01700b00504001820be05e02e0160040c105f8284083fe0bf05780fffc1820bf01fff830417e09fff06082fc15f820bf057827ffc1820bf05de082fc1760aff806002e416c0b404c00e3e41720a901cdc82a4132039f905c82a4133820b905480e7e41820b9054e082e4152099b905a82a4073f20b905a82a6e416a0a904ce082e416a0a9bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0a404a00d2f81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eaf053823c05fde0af053823fbc17e0af053f782bc15608fbf05782ac11fde0af055829ebc1560a7047df82bc1560a7e805c02c01520a60520222e01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a404400a3a41720a9014dc82a4112029e90548294053520a504480a7a41720a9052d4829c112029b9054829c053d20b9054829ee41520a7044d4829c14a029a90538294113520a7043809f9c1520a7043d782a414e027e705782a414f5e0a9053821f0014209e04e0260120020e005082781380980480083801800a104f0270120020e10608284043c20a1048808704142091010f08304142091,0xe590e2a0dd30d7c0d4d0d1e0cef0cc00c910c620c330c040bae0b7f0b500b210af20ac30a940a650a360a0709d80982092c08d60880082a07d407a507760747071806e906ba068b065c060605b0055a050404ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be0168011200bc008d005e002f0000) else (0x1f20d906a8327e41c20d906afc83641ae059f906c835c133b20d70648267e41b20d7064fc83841b20d7e106c835c193b20d706a8267e41b20d706af083641ae0d5f907b83641afec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b837c1ae0d3f907a83641abe80dc06a834818809402a7a03701b00d506202500a9b20d50698317cc1ae0d5069f0034419c0cc06402400a1e20e10688147c41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419a0c9f1068833c0a3e20d10678247c41c20d1067f8834419e0c9f1068833c19be20ef068833f781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eef067832c11fde0df067832fb01b80d0066832811804cec06e034019a0c40460133741a20cd026f403601a00c90630310091d00d006483181880880247403601920c60620220091d00d806803241880880246c8344192049d906b832418fae0c7043811f9c1ae0c7043eb833c18e087d7064831c10f9e0c9063811f3c1920c7043f2831410a045d5062821408b9a0c50428117941aa0cd062e4831410a045e5064831410baa0c90628217941aa0c9062e6832418a085,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50b7f0b290ad30aa40a750a1f09c9099a096b091508e608b708880859082a07fb07cc079d076e073f071006e106b2065c060605b00581055204fc04a60477042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x2020f106881c7c41d20d1038c041e20e9068f883b41a20718083c41da0d1f107783440e30107883bc1a3e20ef07481c7c41de0e9068c041e20ef074f883bc1da071fe07783a81cc0ce05701bbc41de0cf057ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075f883a4152069f10748324153f20f107482a7c41d20e5054f883a41ce0a98003841bc0dc06c03400c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1c20d90688287841ba0d1050f083741b20a1ff06f835c0bffe0df06b827ffc1c20df02fff83841be09fff070837c19fc20df06b817ffc1c20df06bf0837c1ae0cfff070837c1b7c00dd06d035019809c02e7e837419a05dfd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abc20dd06a8337f41c20dd06df083741b60d5e006c83581a80c804c0163e41b209902cfc8364192059f906c8324133f20e106c8167e41c20d904cf08364192059f90708364193f20d906a8167e41b20d504cec8354192099,0xd020cd20ca30c730c440c140be50bb50b860b570b270af80aa20a730a440a1509e609b709880959092a08fb08cc089d086e083f081007b90762070b06b4065d062e05ff05d005a105720543051404e504b604870458042903d303a403750346031702e802b9028a025b022c01d601a701780149011a00eb00bc008d005e002f0000) else (0x4041f20f1070c041fa0f1040c041fa0f1060c041fa0f1070c041fa0f9078c041fe0f9078c041fe0fd078c001fe0fa07b03b81bc07e8003fc1f40f606f02f80fd0007f83d81dc0de05f01fbfc1de0df05fff83dc1de0dfff07d837c17ffe0fb07782fffc1f60ef06fc001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e4041fa0bd03ec041fa0dd05ec041fa0f505ec041fa0fb05efe83ec1d60bbff07e83ec177fe0fd07d836e000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20d905cfc83dc1ea079ff07b835c0eff20f706b81dfe41ee0e706bff83e41ee0d7ff07c83dc1cff20f707981dfe41ee0f306bff83e41ee0f3fd07a835416bfa0f507282d7f41ea0e506afc83d416a075f907a83540ebf20f506a82d7e41ea0e503afc83d41ca0b5f907a83941abfa0f907a81d7f41f20f505afe83e41ea0d5fd07c83d41cbfa0f507982d7f41ea0f306afc83d41e60b5f907a83cc1abfa0f907a83ce000f107703b01d00d00584001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ec0740340160070,0xe730e430e130de30db30d830d530d230ccc0c750c1e0bef0bc00b910b620b330adc0a850a2e09d709a709770947091708e808b9088a083307dc0785072e06d706a706780649061a05eb05bc058d055e052f050004d104a204730444041503e603b703880359032a02fb02cc029d026e023f021001e101b2015b010400ae00570000)) else (if page < 11 then (0x1e20c904881c4092011f106282440e2045008fe830412207d0208047c41820910388104023e20bf04881c407e011f105c82440e2039008f882bc1220710178047e415209103c80a4023e20a904881c4052011e105482440c2029008e782a412204f01480472c15209102580a4023920a90488124052011c10548244082029008df82a412203f0148046d415209101a80a4023660a904880cc052011af054824405e029008f8829c1220710138047c413209103880640235209904880a4032011f904b82440f2017008e482a411e049014803f0415208f02080a401f008203fe0fefe81f3f60fafc83e3ea0f4f881c3d20e8f08383be05eee8373b2058eb835baa054e9834ba2050e7833b9a0cce483238e046e28113820c0df82fb72038db82db6a0b4d780bb52028d3809b420a0cc80632e096ca825322010c7803b120888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d035c1a80d306803301960ca064031c1888083e41820818083e41e20818083e41e20c1,0xc790c300be70b9e0b550b0c0ac30a7a0a3109e8099f0956090d08c4087b083207e907a00757070e06c5067c063305ea05a1058a0574055e05480532051c050604f004da04c404ae04980482046c04560440042a041403fe03e803d203bc03a60390037a0364034e03380322030c02f602e002ca02b4029e02880090006000300000) else (0x16c036005ff83f41e207f03e81c7f41f20f103e81e40e3fa0f707881f40ee071fd07883840fa071030fe83c419207d0388127e41e20c903c81c4093fa0f106281f40e2045fd07883040fa071020fe83c417207d03880e7f41f20a903e81e4053fa0f105481f40e2029f907882a40f2071014fb83c415207703880a7d41e20a903a81c4053e20e105481c40c2029f106e82a40e205d014f8836415207102c80a7c419e0a9038813c053e20cd05481c409a029f106582a40e204b014ff832415207f02480a7f41920a903e8124053f20c905481e4092029f106482a40e2049014ea832415205502480a7c418a0a90388114053fa0c105481f4082029f906082a40f2041014f8830415207102080a7441820a90288104053920c10548124082029f105f82a40e203f014fc82d415207901a80a7c416a0a903880d4053b20b5054816406a029c105a82a4082035014fc82cc15207901980a7f41e20a703e81c404ffa0f105081f40e2021f105482840e2029010e482a41420490148087f41e209903e81c4033f20f104c81e40e2019f507882640ea07100cf883841320710308067c41820990388104033fa0a904c81f4052019f905482640f202900cf882a413207101480672415209902480a4033820a904c8104052019c9054825c09202900bf882a412a0710148057f41e209103e81c4023f20f104881e40e2011f507882440ea071008fc83841220790308047c41c20910388184023e20dd04881c40ba011f106782440e204f008f883341220710268047c4196091038812c023c20cb0488184096011,0x121911f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0x4101880bf101780a7b40db7a03df401bb404b28037680c71006fa031c404bb4057e80aeb012d580afb01780ae9404ba809400b4809400ba80a404bb605bbb01dc680366803400b3402200de804401b100680163809c00f1c02e0079c02e0078e00f003dc01e0079c012007f004801e2809400b1402a0058a009002ca009002d401200587003c280178017811bbf771b6ff816c07e01b7e02d80f8036f805b01e006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b6182d806d6c04301b6002d8080036b605a00d80696c0ae01b00bad8146036b601b008ed813003600c5b024c06d6c09001b0042d8116036,0x7df07be079e078907740761074d073a07260713070006ed06d906c606b3069e067e066906490629060905f405df05ca05a905880569054a0529050804e804c704a80488046a04490428040703e703c803b3039e038e0376035e032f030002d102a202730244021501e601b7019501730144011500e600c400a20073005100220000) else (0x1560a5eb05782aeec15e0abe50548296a414a085b505482977c17e09fdf04f823efc13e08f9f04b823efc14209fa104f823e8413e097dd0508276f414209da104e82368413a095da05d02781380920456d8276ec13b9a09d046e6823410b9a091046ce824411b2208d042e3829c10f4e097043e3823c10f4e08f043cb823c10f4e089043e2823410b2a08d042e2822410b2a089042c6822410b840a2049022810c08487042f503980cfb81d40e7f40da04de206d026fd03881b7681ac09bdc0ce027eb035f3819f940cb7c0b604bfa03d00efd01e80d7e810407b0407a035fa03d01dfa03b01afb01d80cf880c4023c408203182031008f101880a710148046080c4053c406202fc405e011,0x85908440822080007de07bc079a077807560734071206f006ce06ac068a06680646062405db05c605b1058f056d054b0529050704e504c304a1047f045d043b041903f703d503b3039103480333031202f102d002af028e026d024c02370222020d01ec01cb01aa0189016801470127010600e500c400a300820062004100200000)) else (if page < 15 then (0x10006082f01700af02000ffc81e20ef072030815e0a2ee05f02bc14c08e01761029c1440920478228109a00a00488238110010a703bc18e06e02f015c0a004f0074441c008003081780b80500105801c008003e81840bc0500268083601ae0b8050026412208700c5801c008003081540a004d0100066c00e003f81e40c2058028013c041fe0fd07d82781380920454001fe0f907a03a01b00d703c5801c008003081780aa05001046013005802a80e006a02000c8023f41c20dd05d027812408aa003000fe07d02080f80600208003c41d00e106682c00e10006082f816a0a90206e034019a0ca0620133dc1e60b3f7079834fec1ee0f3f5079834fec1ea0f3f707a83cfc41da0cdfd07883b7c41da0e5f107683afbc1d60cbfb07783af9c18e0a7f7073829fbc1ce0a7ef073831fdc1de0e7f207503981c80c205175839fcc1cbd60e5df06d832f741b60cbfd05e8277f417a0b5fd06082f70417a09dc105e82d7f417a0bbc105e82efec1760abfb05f82eefc1760b3f105882a7b01780b00550290119da08ded05ede8237b414b4a08dbd052f682aeac11b7a0ab,0xcdd0c860c300be70b910b480ad70a730a02099f092e08bd08670803079f072e06d80674061d05d3058a056805460524050204e004be049c047a04580436041403f203d003ae038c036a034802ff02ea02d502c0029e027c025a0238021601f401d201b0018e016c014a0128010600bd00a80093007e00690054003f002a00150000) else (0x1fe0f907083601ae0c604b015bfc1f20de06c035c18c09602b7402bc1520a4044021c051f20f106a83341920880245801c008003081700a00490208067c41920a00488230110010ff07c83c41d00d006781c3fc1e20e106e035c14009903050018008002080f0070019008f883b81d80d006482a40e1fe0e106e03601a00a00304001f20f10668324160070a482600b00380100064028008be03e41ea0d504001f40d805c01e7f83dc1d40e406b83081456007002000fa06102a8140040019f106e035419a0c90460133841aa0bc050027410b1804c01840aa03801a8080032008f907883041780b80500103f41f40f4076038417807ce805c02a414c0880147883a01b00d506683241100488003fc1c20dc06b8280132060ff070837c17409c049022be41e20ee074038419e070e806102e015e0a905102481140880147402e01600a9052021c051920c2054828812408a044f4036019e0cd064822010a0488003f41f40e106682f00f9c20c105f02f01700b00204001fa0fa07a03700f9bc0be050027c12c08eb404c01d00b003c01c00d404802000c8050011fe0fd07d8384142092048822be41e20b50548298111820b50548298110028e006002000c205c02c014008203c01c00c004140060020008203e01c0083e41e20c105f02a4140040c6053025811c088043f8838414009104602200210007f83041780b80578103e41ec0f40788360170078b083380dc05e028013c08c00ebe03f010007d03d01d00b9dc0be05782a411c08701761028813e092048823c114084c205482881320920450226220e004001840bc0580280083c81cc0e406783341960c20515801c006102e015c0aa0500278083f81ec0e006c035c19c0c604f02580fe056027d801c008003e81840aa0500248082c00e004001fc0c205702801240412e05701b806002f013003801b0007883b81d00d00386102a414409204882281134c06581b00b805002681100197c07e02000fe07d036017c0b803f01e7e83e41ea0ea0730308145a808403a01700b0055022009002800c0040017e41ea0ea073030816a0a2,0x17f91796173316dd1687161615c0156a150714a3144d13f713a0133c12cb1275120411ae116510f4109e10480fff0f9c0f380ee20e8c0e0f0db90d630d000ca90c530c090bc00b290ac60a7d0a34099d094608f008a7085107fa07a4074006e90693063005da0576051304a2040b039a032902c5027b022501c1014300ed00560000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x1fa0fb07303901b60c20517f03e010007f03c81b80d005e02c015c07c038fe06b01840be04f8003f41de0ec07303901b80c205e02880f90007e83e81d80d505e01f3a01aa0d00648318110048ff07e83c41aa0bc04f027012408a03e7f83f41e80f105e027813809204501f3e41780b505482500fa07502ac001f20e807083541700b503c4d016807d02a80e006a02400cc5c0e406a0330190084022ea04201e80dc06c035812808802a0120050018008002c201b008803c01800a8048014006002000b1103600f006002a01200329206c01e00c005402400644410c046013005801c008003d2410c046013005801c008003d0410c046013005801c008003df41080440120050018008002d341080440120050018008002c441080440120050018008002d241080440120050018008002cd41080440120050018008002d041080440120050018008002c641080440120050018008002d841080440120050018008002dd22d3828813c02200f5540450210014004aa808a043002800dc0c1d40e607201a80cc064cc463905d00eb1c183c16c036d14661061010b6d1acf591a2f3018e707174e000f907403841aa0b803c01d7401840a9051028013a0910087283701aa0d006682300991804c016007003501000640220058c02600b003801a8080032008002e0026010005802080f007001900a0044011f00e806002d01600a905202601100380145501a807d03a01600aa04d02480539604f026fe835414009d04a02323009802c015c07002000c804400fd00b80548234110028f9074035c1a00cf06482200910007883b01a00b003c81a4093f20e8054829813208801474035c1aa0c9062022010e048bc03e010007d03c81a00b003500cfc83d01780b50548250069f20e806783341920c2051026412408a02470030010006102f01600a004101e00e0060020e806c03401920c40438122000ff06082f015e0a00207c83841820bc05482800817e08003f81f20e806c02e010007f03c01b80bc05701f7c832416a0b00548220051f20f10708334152070,0x1791173b16a4166815dd1586153014b3143613d3136f130b12b412031179112210cb106710030f9f0f3b0ed70e730e0f0dab0d470ce30c7f0c330bf40bb50b5c0b2a0af80ac60aae0a960a7e0a660a02099f094908d8086707dd075306e206bf0676060505bc055904f5049f043c03cb037502eb025401fe01a70151009f00490000) else (0x30015c080037010407c03801800bc04c0200077e83e41e20cd06482c00e16007002000c205c02c013c041a00bd0500244110010bc03e010007f03c81d00ae05501c4001fe0fd07a035417a09e04e024811407c8003f41f20ec06a82fc17809e04e024811407ce006002000c205e02e014008203c01c00c00416007002000fe06102b815409a020e006603000f206102a814009a04402080e0041fa0f907883a01a00b00387602f016a0b0055024410bd00d005c02c0152091044021c050010a0030010004101c00d4060020d706482e0132094044021c031fe0fd07a83c41de0c205a82880f94e06701b80bc04f026811801d4c06601700a004d02200c7f41e80b805a8290128034b083f810007f03b01b80bc03efe06002000fe07602f013c08203801780838018008003c81840aa050026810407c0380107f83c41d80e806802c00e1fc0fb077839819c0ae0377f83f41e20ef07303901840b505101f2c00e0030815c0aa04f0268082c20f804001e40e806802c00e3f41700b604c82140f207502a80d8069f00e004001fc0f2068030815c09a0380107f02d815c04101fff03b818e0b6043810407ff40ee07603ac1940aaff07e83c41a00b005781c2c00e004001e40c2057028013c0416007002000f206102a814009a020fd07883041700b00500103f41e80e807283101490007f83f41e80d505d027813809204501f3f41e80f1072832410bfe0fd07d83c41de0e4061028bfc1fa0fb07303901840a2f907b83a81cc0e406b8308145f20e805802a414809904400a2000f107603a019209103850018006102080f80780380187f83e41ee0ea07203081450007883a01920a004882200e0010d705c02801320940440063d81dc0e8073831814dc80d4066032018a0c202a813710148094046022010bfe0f207883bc1c80c20514001fe0f1076039c1600a90385f81fc08003f81d80bc04f02080bfd01d80e807283101493405a01d007803801a80a4029fe0b005782a814c08e0177e83d41d40e606a8308145fe0fd07a03b01b80bc03e7dc0f2057d706482e0140099048821c031f00b404001e40e806802c00f00700350120052f00f804001fc0f2068030815c071fa0fb07303901840a204f027012408a,0x197218db1885182117d8176716dc164415ad153c14a5144f13f9137c131812b5124511e1118a113410d010460faf0f590f030e860e220dbe0d410cb70c7b0c250bdc0b860b150aa40a4e0a05097a093108ce0878081507b2075b06f706a1063005da0591052e04e5048f042b03ba0371030d02b70261020b01e8018500ee007d0000)) else (if page < 19 then (0xaa814806402280d0058028013c09a0490050023a01c20c90620264122088024554045012405200a004c4012005002480c0040011002ea8310152099048822010bfe0f6078838419e0be03f7003001420980480082aa052019008a03401600a004f026812402200a0045801c007d03c81840b005002680822208402200d4048019006002000bc20cd05802801220880087c83241840bd05c02a414409204500a2000f907883b01920910386f02f814e0a004f821eaa044012008a028013c06002000880280110007e83e81d80e006602ec0f80618003c41d80e706802c00e1550114029008802801355011402900c80280135501520a704500bc04e00af207883a81d20c2054828a820b403a00f00700350120053bc16c0a7051023c10c026d506482901180880428056f00f804001e40ec06802c00d7fc1fa0c105e02e015e040b004882381180880308084033fe0f907883a01b00d705c01e3801980c003c81840aa05002681240820380107c03801a80c805c028013209404401600310007e83d01d80db05e01f2000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280083a01840b805802a414c0a4051026412408a8003841bc0d80680084032011cc60c29c03801200300109c04c81c00900180084b815c06e01f00c005e00e006df01f20f505a82000fa06c02e00f2680b403e815407803801a80a4029f80b404001f40e806c02e00f00700350120052000f907403601aa0b803e81d406be20cd0500244110010f207883b41cc0c20514001fa0fa07883b01cc0dc06a83401960c205e02c0144070fc07d83741a80cc04e0173f41e20e80708340160070c720c202d0108075e20e806c033c1920880438123fc1fa0c105782800810007f83041780b005000fc043aa0a404c8230110085022de01f008003c81d00d005701c6a82f01700b505902900694c06601b00b804f0268110019c00cc04001b00c205c02c013c09a0440100032000fd07d03e41d80bc03e01d7fc1b40c105f827012408afd07602d41600aa0460217a01aa0d0066832413208802474036019a0c906102c014409204882281100480087c030010007903a01a00b004101e00e0060020,0x194c18b2184f1803179f174916f316aa16031592152114cb144e13f713ae132112b01259120d11c11168111210ae105810020f9e0f480ee50e820deb0d610d0a0c990c420bde0b540af00ad80a9c0a5309ef097e090d0876080507bc077306b4065e060805c90566051d04b9046303ff03a9034502ae024a01f4019e013b00970000) else (0xaa808a00c8044014009fd07c83b01c20dc05e02d40f9c00c003e81840b0055028010407003001070030010006102e015c0a004101e00e0060020d505c02801320960440063fc1fa0fa07a03b018207c8c02600aa04901c00800320058c02600b0038010006402c005e805c02bc1520a4044021e20090030813406002000880222009002781340600200088022800c003e81e408203001000663009802a80e004001900b0022aa033012008a03601700aa04d02480c00400110055c02bc1520a4044021c05198090036017009e04d02200bc040011a003000fa07902080d4060020a403200d0055028012408c008d506682a4132088042fd830017e0b6057027807d10048013c09a030010004400fd00b505802a414c0990444001fa0fa076037008203da003000fa07902080e00600209a02d00e804101c00d4048014d805c026412c08802a805400bf20f507503981aa0c205152019007903401540a00490088017b817c0bd057823805dfe0fd07083781b00d00668182aa044012008a0278124060020008802aaa02280920110050026800c0040010406a0300148082820fc05a02000fa07402e00f007003500a7703b417c0af04700ba980cc03601840aa04d0248046c00e004001f40c205e02a8080033c00d506683001520a104f022010a020e806102a414c0a4051024812208a01444012004d02480c0040011004500180080030810407c03c008f0030014209c04c023c0414105702400dc05001f00c005e020008803bd41d40e606a830816a0a2f606f035c1aa0c604b015a680b403a015407803801a8017e81dc0eb06502f7c41920c205c02a41480a204902280517e07f02000fe076038818409e03efd078830417c0a00207e83e01c00c805e02e016a0a004c822010a05801a0063f41f20c105802801320408c02600b003801000640280078003f41d80e106a82d40f9a00c205782881400920488228110010d0058028012208804280433019006c03401700b00500268124022005a68254088035006002000b0007e83d01b80a0048823811007c0087f83f41f20f607403601aa078fd07c83d01d80dc06081f25c0ae038813c07c03001780a8023a00af0500244118088043ec03401920c404401c40d2029,0x1990194418e1185717c0176a171416b0164c15f61592152e14ca146613bf136912ec1288122411db1185112110cb107410100fac0f490ef30e820e390dd60d560d0a0ca60c1b0bd20b6e0afd0a800a03099f093b08e5085a080407ae074a070e0691062005d7052604d0046c04150398034202b8026101e30180012a00b900630000))) else (if page < 22 then (if page < 21 then (0x4001f20f406c032416a0a903c7e83d01d00e506a832416ba00af04882301100870086683241600a0048822002140060018408203e01a80a7f41c20d0066831011804c880184092041018004401c00c0046401a00b00500248110048014006002000b1006802c014008c0440140060020008803001155011404900c8028013d80e106a83341880910266803341820a004882381117c07e01f40e206102a80d7e41aa0bc05c02d410a0348c02600f205501c00d40320160046683241840a9051025012408a042c401200710268080022008e1064830412208c0440043681820bf057827010fae0a604b0238110087023c001f20f407883541920b803c7e83e41e20e806c0354170078f207883bc1c80cf043f903c41de0e406783081456007001f40c205502801240820208003e41e80f107403601ae0d006102c014407803481240531804c015c07002000c80500114c06601f40e2055028013408800cfd07c838419a0b503e5801c0080030815c0a004f0100066220c50420154048019006002000b0007883b01d00cf05801c3f41f20bc05a82a41280348003f41f40f907602d40f9f20f1070832418c08802453019807d030813c09a049002d3819c06e02f014009e0460178047f41f20ec06e035418207ce806c03401920b0054824411008702400a002111042011006a019006002000b0007e83e81f20e106a81f3f41f20ec070837016a07cae038814009e03e01800bc04c02000880300114806401a00c205502801240220058c02600c204901c008003201400450410804d02480d4048019002f403841b00cf064822010e048fd07c83a01b00d506082e00f1100480134092030017804400f550220090045013c0600200088030014008f806402000f207403401600a004902200e0011c20df06782e81380920457a03541780b805a8290068015a003000fa06102080e0060020b0050027c12208c044021c021d00af054828012208804380a00215e0a004c82441180870087f83f41f20ec07303901840b505101f2000fd07c83b017e0bc05a827813809204501f2900c803401600a0049022001ec00e004001e40c2057027808002310070830414205000880380114806401a00b004d024804400be80c105a82a4128034,0x19a7194318ed1897184117ea179417231699160115b5155f150914b2145c13eb137b132412ce1285122f11cb1168111f10c910580f990f350ec40e7b0e0a0d990d420cec0c950c3f0bdb0b6a0b140a7d0a1909c2096c08d5086407f3078f072c06c9066505d8054104eb0488042403c1035102fb027e01e60182011100ad00490000) else (0x1d80dc068033411208502676037019e0cd06202440990007c83d81d00d906a82e00f10007e83d01d80bf05e027813809204501f2000f907a03a017009903081640930007f83e41e80e806b83541710007e83d01d80bc03e01840bbfa0f106082f81600990206b835417009904a022010e018e006002000fa06102c014009a04101c00c0041fe0f106082f01700b002000ffbc16c0a7051023c04df20f1070837013209103053019807d02a8134092011ff07e83841be0bd049022a000ff07e83b01cc0dc06102f016a0a203e6402400d005802a81340920300100044011fc0c005702000fe07602f013c08202f01000473012007d02a813409203001000440110007903c41d00e607203081600af05101c2000f107603a01c20cf05802bfa01840b805482881400920488228050010f107083081520a2050024812208c04500429c0ce03f81dc0bc050027811807e00eff07083041780af0500102e008003881b80d004d0180047a01820b505802a4110028fd07883841b00cd0500183fc1e20e106f03601920a00307e83e41d00e106c02e016a078a0030010007f02080f006002f0107f83c41c20d806782800c1fe0fd07c83601920b505481e3f41ea07903af7033c17c0af053021c05d0007c83a01aa0b504c81e2900c803401840b004902200a4023fa0f507503981840b50517f83f41e20e805781c3f41ba06102efe83e41ec0f407882e0152078ff07c83d01d00d805c01e2800c004001040700190088037f41aa0b505482640694006082fc10004101e00e0060020bc03e00fa07903401840b003801adf01f807d03c818409a0358003f41de0ec07303901c20c205e02e814409e04902280f9e20e807083241820b805802800e0040fd07083041700b005001031c16c0ae053828804d9809003601700a004d02200c004001100450018007d030810407c0300107c83c41c20c2054828814009204882280e0010f907883841520a004882200e0010ce05f829c11e08a043003a000f906082d41600a00207603841aa0cd04882140994006001e40c204101a80c00414006002000f204101a80c0041f00c004802000f207403401600a004101c0080022008e906a032018a0c20420154093f20e805802a414c0a404c8223e018008003c81a00b005502080d4060020,0x1a2919d3197d1919188e181d17b9175516ff169c160515a21559150314ac145613cb134112aa122d11a2113e10b4102a0fac0f560ef20e9c0e460de30d800d0f0cb90c560c270bd10b7a0b090ab30a6a0a3b09d80982091e08d5086407f3079c06dd0660060a05c1053704d3043c03cc0376031f02c902650201015000ed008a0000)) else (if page < 23 then (0xa603300e406c03301900a004f026811008403a011007803800c0054001c20dc06c03401320410108046900c802b81540a004f0248110011c80d40640314108044aa80c804802280d0055028013c0920300100044014008003ec03081700a70510280132092045021c0319e0c6053027c132088043d2415c06e01800bc0540260077f83c41c20dc06c035c1a0060ff07e83981c20cd06102d414407cff07e83981c80e106683081780a203e4001e20ee0760384122070e006602000fa06102a8134092020008c441c008003081700a00490208066000f107603a01c20cf057c001e40f107603a01c80d006102bc1454806401600aa050026812408c008d406602d812007d026812406c03001000440114c06601c40b805502681240239009003401600aa05002480c0040011002fc83c416a0a904380a2820f907a82d410007d036017007955019009004501600a0049023011006002f01000440157d07002000c205c02c014004141042013409203500c80175010807902e01600aa04401a8030010005ae04802000e206c034013c06002f01300800239008603401600a0049023009802c00e004001fe018007d03c81d00d004902080c0040019aa04001fa0fa07603841a80bc03c815409a04900a5501fa0e106e83500e805802a81100290007e83c41c20d806682800c15501cc0b605702a414e08a04300da000fd07883841bc0cd050018307830816c05a02100e806d4904001c40dc06c03401400611004802200a004802100c005002701100800300110070028013800ae04001fc0e204101c00c005e026010003b0015c08003701b408203e01800bc04000eb504a0244110085026812408bc00cc06001e40c205502801340820380100017e018008003e81e40d006102c010406a0300107a83b01b20d5068033411804cf806002000f2074034016008203801a80c0041fe0df030817ec20c0057020008203e01800bc04c0200077c030010007d03c81a00aa04101800800336102800c004001100700300119006802c015409a049018008002200e0045b0218108036ec06e03401880b6046013006d41043015c08c02f0130064022008003df01f808003f81f40e806c02f80fc079f80cc03e81e40aa050026812408200cbe03f010007f03e81b00cc06402a810807802f011007002200f0056501a80b404e025810807401e00e002a92050018008002200e0060022200e1050826409a04901800440117906401a00b005002481180115f8aaa09293816807401e00e002a2e05a01d007803800ae406a03301900b404201d008803c01c00545812c05601b007802e006,0x1dcc1cf31c821c111bc81b071a7d1a2719c3196018f01873181c179f172e16d7165915e8155114ed1463141a13a912f51291123a11b0111910820ff80f530ed50e710dfe0d9a0d410cdd0c110b7a0af00a8d09f6095f08fc0865083607ab072106bd0633060405a1052304a50428034f02d2026e01fd01990174012a00e000570000) else (0x9004201540a004901800900400140088017f41c80d406403081780a4050027413208804281269c0ce03f81c40c2050027811801d7c07e02d010007e03a01b007803800afc07002000fa07903601840b805802800d4041f80e004001f40e206102c015406a020008da8264051f00c804802000f207403401600a004901c00c002200c004001fc41c20a0048822010a010fb05702ac1159009002c014009e0490220080022008003f883041780b805002040fa061e004802000fe06102c014009e02f01000440110006082f01700b003f80fc05f7c07e02000fa07402e00c78019807d030815409a0490208080023c00cc04001f40c205e02c013c09a04400670032010006102e01600ae055028013c0920440047f83c41d80e806082bc0e1e20e806783341600af0385c010007f03e81c40d005001800bf2012006802c0134092030010004400bf20e005482640e2051008f0024010007903081540a004d0180080022007e106082f01700b005002040f2071bc03e0100079034015406a019f406c03541a40cd04a01529011006402400d00580280124040011003f482a40e2069aa811004802280a004902380c0040011005554070033012008a04001b00c205c02c014009a0300100044015fe0fd07d830417e09c049022aaa0534114084022009002800c0050023ac19a0bc05802bc14808cff07c83a01b00d706082e00f10007e83d01d80bc030817409b55012208f045013c01e00aab03580ec05e02c015c08c009003fa03701b60d706a8264128054e006601f40f20610268124040005a4833018006102e014009a04402080f807000ca403200f2068028012408801900478838414009104702200210007e83d01c00d406602f014009c048823811007c03080429c0ce03701840ae050027812401dac0c205b028813c09c04b824811408601b5c026412c09404882200c2041010f8833416009104702200216106402200d0058028012408804201400880300100050012900c804401a00b00500248110084028011006002000a00270030010007d03081540a004902080f8060020e0066030010006c03081700b0050027813408804101e00e00419a0c9058024411c0880087083341520a004882200215502820c804802280b004f026812408c030008802b3818008003701780a004f023010407c03c01c00c001d5501f00c804502000f207603401600a004f026812407000a00453019807d030814009a04400653019807d02a814009a0490067f83f41e80f107303901840bc05101f3f41f20f407883601920b803c7003000fa07903081540a004101c00c00414106401a00b005002480c0040011006001f5c19e0a604c8238110087,0x1ea01e161d721d011c841bed1b631b411a761a2019f119671904186d180917b2173516ab160715b1155b14ea146d14171380131012ac125611cb119c110f10410fde0f5e0f080ea50e410de80d770d140ca40c0c0b9b0b450a860a15098b091b08c50806074706b005e5058f0539049203e1031302af024b01ce016b00e100560000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x57024010007103601a00a004f01f00bc0220088003fc1b40c105802841320920450102000fd07d03b01d40e606e03541840bc0514d41080490220090028011002c001e20ec07402c015c07f03780bf501980b403a01700b0055028013c09a04401c00d402990068030816009a0490120050010005aa811004802280a002f0100044014008fd07883981c80d5061030414409e04e024811407c80030417e0bc05c027808003ff805a02000f206802c01540820350120016900c803401600a00490230017f81de0e6067032c15c06eb083200d00580280124088008b003800fe07d03081600a004f0106a834019a0ca0528133a01b00d50648318110059022ea03300fa06102efe038010007d03c81840b005002680d40410007e83b01cc0e406a83081780a204f027012408a03e5f81fc0d605b02000fe079037017807d55012008a0420140088035018008003201100574036019e0c906202200918d41b40c205d01fc0fa07b0330190085fe0fd07603981c80d506103041780a203e7003200fa06102b814009e0490220080011c20d506783341880a50264001fa0ec06e02f00f207501af2835413208c0440216d302700398d016c036aa811004802280a00300178080032011f805a01f40f206803081600700350120053200d0058028013409202400a002000b8c0af0548258122088043eb8354170099044021c06a015002fe835414009d04c82475816c07f03c81debf04401200870280124060020ff07e83d01d80e607203081820a203e5e82e01600a905002441100870140042f80fc07c83d41dc0ec07303901aa0ca06102a814408003f81f40d8035f805a02000f206802c01540820350120053fc1cc0c206082fc1520a7051027012408a043001e680b403e81540820350120066aa033817e0a7048823c114086027802a9a0c804801a00aa05002480c002200c004001e980dd06601b00aa0500268017200d005802a8140092035012004400b9006802c01400920440120050022005a603300d806102a814009a005b0050027412208e0440042680b403c81d008203c01a8090029fc0bf05d02d815c09ee7054829c1440920450213fc1fa0ec07303901b80c206082f014407cd706482e0140099044021c031a80b404e025412408402a8017f01d80e006a033c19a0c404e024411806102a8132fc1700a705002641280880420062aa0240114084028011006a030010006402200a002fc02d010007903a01a00b004101a8090029c009004001840aa0500268124060020008802240108055028012406a0300120080022005,0x1d571cc01c421bb71b531ae21a3119b419341890182c17a2173e16e81684161315ca1567152b14a113ef137112d712811201117710ed109710330fea0fc50fa00f200e960e190dc30d530d0a0cce0c680beb0b6e0a8809fe095a08f6087607de077a06fd0680061c05c60555050c04b6042c03c9036602c2025201ab0121008a0000) else (0x4d016807902a810406a02900a6c03501700b404f02701320960450220108018aa8110067033012008a03880c00400110046703300e2051008fe033016c09002a812406c03001000440110007f83dc1de0e106e03601a00608003fc1fa0f907303841b80d8061028814009204501f00c1fa0e106e833012006c0280134088030010004401155028208a04201540920350088028011f20f105482981480990446402400d0055028013c0920300088030010007d806b82e0140099044006002ff20f107403601ae0b805b01f80f0036c6054825811c088043809e22086027812404c016008802000f6808403e81e40880350148050018008002de01f007f03c81d80d006102480e2800c003f810406a0290104001e20e106f03701b0060028fe83c41c20c905481c3c41c20d10270133c41c20d10260123c41c20d806a83241520880428122000f107603ac1d00b005781c2000fd076037c1b809e04902280f207501af883841b00c605b02a411004801b7c83d01e20e106c02a4132078ff07883b01c20c905481c3c41c20d806b83241520880438122000fd07d03700f207501ac001fe0f907883bc1d00e406c0354170087fe07b83c81de0d605b7f03dc1e40e606b02dbc41c20d806483101520880247c83a01520a004c825c1220870087403541700b00548280132097049024411008700c0042000f107703a01c20cd0587083681aa0ba05c027c132092045022010e018d8054829c14009904380a40316c0b402080e40536808403a011007803801a809002800c0040016680b403e81e406a02900a7f83841b00d506082e01600a004902280c0040f906c03541920c60548220090045b8821009a04901200500100058003c41d80e805f82f01600a40510230114070f107083601920c60548220091680870148097a01aa0b805802a41480a004c824810e018fd07c83b01c20d506081f3e01820a904c82000f20288802400a004f0178044018008ae04801b80a003e017809802200e0060023e019008003c81a00aa05002681240700350046082a413208804000a2000e106c034019a0bf05d02801380920450182900c8034016009e049008802000f820a904c818405110048018409204100880300115f81e20e106102881320920460228021e20ec070835419a0c40460133801820a904c82000c2028008f0032010007f03401840b8058028013c092008003fc03081700a2050026412408a04401840b2049,0x1bdb1b771ae01a531a17198d191c185d17b9173916e3164c15e9156c151614a5141b13aa135312ef12a6126a122e11be115a10cf105f0ffc0fa60f360edf0e540e0b0dc20d5f0cef0c3e0be70b500aed0ab10a1a09c3092c08bc085807c0075d072e06a4064e05f80594050a0473042a0392032102e502810201019e013b00970000)) else (if page < 27 then (0x7603341780b0055029010bfa0f106082e01520a003880a7f016807d03881840aa03801a80a4029fe0fd07a03c41d80e807303101840a405102340f9fe0f907883a01ae0b804c81e3f41d80ce058029c14809d047823010c00ec005702000fe07102080f0070030017809801d49060020008203501800a4041f20d505c02a41400990430214031aa0a904c8244110085022c001fa0f407602f01600ae052023011407c8003f41e80e607203341840a204f024811407cfd07602ec1600af052023384152099014f082a4132071014e6027012008d0427502fc1560a7a10488184043420910208086aa002800c004ef05f82ac115fc0f703c81dfe417204101cfc83d40fa075f107781bf6413206102ceb83541840b805102801320920450220031f20bc05d02e016c0b50520250124034019600260100055024810406a019008f603a81b80cd062030813a04c0255801c0080030816c0b004f026d801c0080030815409a0490105801c007d03881840bc04d0106a833415209404402140090007c839c1ae0c905c01e3901980c8062821009a049ce064031c14e0860278126000f107703b01c20c9054f883b01d00cf05782440e1e20e1050024411c08c04449814c06601b00b804e006d005482741320910087c83c41ca0d50620293f41e20e806803040e1d40da066032c18404ae605b02b814e08601373035819c0c7043011b9819c0c8063821808da80cc0640314108044ce057027811e0860076702b812008f043003ad813c09804b821802d98090036017009e04d02200c0022008003fc02d010007d03c81a00b00350148052000f107603ac1d00e106782c2820cc06402b80dc06802c014009e04d024811007c030017809bfc1fa0e106c033c1400910307f83f41e20ef074039816a0b0055029010a07c0327f83f41e80f107303081520a505101f2000f707903c41d00d006102c01440708803c41c20d1018008002200c0044b81980ae03700f80600110070037fc1fa0f407082e813c09c04902280f9fc0df06d035819c09e,0x174b16f5169216151571150e148413ed1389131912c3123811a0114a111b10df10a31074104510160fe40fb50f860f570f280f060ed70e4d0dc30d530ce30c7f0c1b0bb70b610b0a0ab40a5e0a0709b1095b090408bb0872082907e00797074e070506bc0673062a05e1055704da047603aa034702a3022601a8013700c600490000) else (0x2c00e003f81f40c205c028013c041f20d8060826412809104400626010c05802300e004c02000c805801c008003c6419805c0278134088014006002000bf20f106a83341920870247c83a01aa0cd06482441100488c02600b00380138080032008003c001fa0f407602fc1780a104e024811407cb003800fa0790308134092020d0054824411c08c0438042bf044019e08f04381c40a000c0045f01f808003e81e80c204d01e4001e20ec07082440de04f017cc80d00510007883b81d80c90548246aa044012008a030812405e020008802ac20cc06001840b804f026811008203e01c00c2aa0300114080030813409204101f00e005e011005001ffc1fa0f106c035c1aa0c604f027012c09204501f00ad800a104c824410006102f01600a004101f00e2bf044012004f02480bc022008002ff83e41e20ee0760340153e20cd04882200c2041010ff83f41c20dd05f82bc12408ae806b83341920c205102641240910450123fc1fa0f907603981c80d506102f014407ce006002000c205e02c014008203e01c0083fc1fa0f907303701840bc05101f3541700a9050026412208804380a0030010a403a418e06802c014009e049002d54064024011406802c013c09a049018004401c00af107702f815e0a9048821c0e2011e106c03501700b40508278132096045022010801888014009a030010004401c0088802a4132061028013406002900c8044011a00a904c82440e004801c0060021d00b0054829010e07901c8066bf044012005002780bc010005afc0f106782bc1100850086402400ae055028013c09a0490178044011f20e8070832418c0910440122aa0464114084026811006a02400c802801155029a08a042011006a01900600280114c06601840b605002781340896809803e81600aa03801a80900400190047e038019808003e81d00c20580280134088020fc07002000fa06c03081540a004901a80835416a09804a82100b004401c0090040019006002000be20cd0578280122088043fe83541a00cd06202300991106c02e01320960440210088035012003001000598042016008803801a80800320110040017e41e40f107703a01cc0e106803081520a28003c81e20ee07403981a00c2054828a000f907883a01b00d006102e01600a203c01c22208402a811006a024006002000b550282090045014005e02000880280114006001f40f204100c80478019808003601840b80580280134092020002f0032010006102c015c0aa04f0268124011fa0f106082e01400910388046000fd07883a41b80d006102f01600a203e01c2000fd07c83341820b8058029c14809e04e02140f8040b804b815c08003881b80d005001800bc04c00e,0x1eca1e591df61d5f1ce11c8b1c281bb71b2c1ac81a7219ff199b1937191518be183e17a616f2164115aa153714e1148b1428139e1314128a121a1190111f107810080f640f000e750e050da20d3c0ce30c590bf60b690ae90a8509fb096408da082907d3077d06d8064e05c4054604ae043d03bd036602cf024501e2014a00980000))) else (if page < 30 then (if page < 29 then (0x2c00e003f81840b005002781040410007f83d81e20de06082bc0fd6007001fc0fa06102b81400400198003c41d00cd04881c2bf0300120080030813408203c01c002300120080030813408203c01c0044011f20f306e036c1b00d50620152000ff07c83c41bc0d706082bc0fdd00d806803241840b0051028012409104501200216809c04c0254108019002d5408c02600ae05501c008003200a0047f83e41e80ea07403901c20d806102880f11002800f406002000880380110007e83e41ec0e806a82e01330007c83d81d00b803e81e00ebfe0f907883a01b00d705482640f10007f83f41f40f407603801aa0cc04f027012408a03e0187fc1e20ec0740334160091038554066022810807d030813c09a0490120050014008002d54064831c11404f023802a920c004001a008203801800a404c0200047883b81d00cd04881c3c419a0a00488238111c00c8030815c0aa05002781340920200047e83541a00cd06482440991006802c014009104602200a0030010003001140060020008203b01c00c005fb00c105a02a414009904402140e20500148087e41e20c105e02e01220610108066aa03801980c804501840aa0500278134092024010006401800a0040017e41e60d706a831812c0568003e41e60e806c0354170078aa814806401a00c205802b81540a00490050023fc1f20f106c035c1700a903880a7f01d80e006a034019a09c04a823010a05c0267883841b00cf06082f41400920450182000f107083601920c105c02c014009204501800815f81e20cd061028814009904902280215501c00c804502000d006102f01540a004f0268124014008aa816106402280d0058028013c09a0490050022bf03c41d00cf06102e015e0a905102481140880087e83e41e20d505482640f14d04001c40dc06c0340140061fe0fd07a03c41d80bc050827812408a03e7f83f41e20e8068033c16140094030010006802080e00600290130080011d80dc06a834019a08502646013005801c008003200f004001e800fd05e82000820380180082f00fd07a8354100079034016007155008e017005001222055024809003200c0040017681740af04e024812208f0454001fa0f1074034016006ff907883041520a404400a2000f106483081600a90510280124091045021c0e0028aa80c804c01a00aa04d02480e006002000c8044014008e106682a412208802080840335501c009004502000c205e02a814009e0300100044014008f907883b01d00e106482c00e14c08003f41e80ec06602f00c204f026811007b0007e83e41ec0ea07403981b00c205101e3fc1f20f107603a01a00b0057d7e07883a01b00c906102881400920450220090010,0x1eb21e411ddd1d6c1d221ca21c251bc21b511aad1a5719d7194d18e91885182117b116f2168f15db158214f714ae146513db138512ed128911f21182109a10440fe00f460ed60e3f0dc20d1d0c9d0bdc0b420a9b0a4509e1095709010869081307a2073e06cd068e062a05c70570051a046803b403510290022d0195010a00a70000) else (0xaa80c00480228100061026810406a029008802bbc1740ae055d7e07c83c41d00e106082441100700084001f20f607a03c41aa0c903c4001fe0fd07b03b81d80c105f827813809204501f80f9d00e705c02c01520a20490228110028d405a027013009502a80d7e019008003c81d00d0057028012408c0380044001e20e706a03081780b805b02d415e0a9051026012408a03880a6000f907983a01780b805a82900f0034f207882e816c0b305481c40530007883b81d00cf06682c2aa050412008a028013c0600200088028011d00d706a83401920c205102481140880247783b01d00d006783341920880428130091e20e806c033c19a0c9061028812408a04401226404a005aa808f045004401e00ae006f833c0c205fb003f41a00cd062023010006102c01540a004c0107003501980c005b02600e206102480e006dd00d006482a414e0880438150090036a482600b0038010006402c008aa80f8064022810007903a01a00b005002781340920380050022aa032012008a034016009e04d02480c005e0110054001f20f106c03401840b805802880e006902480a7e41c20c205c029c1440a004c824811408700c5000fe07d02080f80700300107c83cc1bc0d806b835418c056f907883a01c20cf05781c2ac0f706b01fc0bc05802b811802d5502900c803401540a004f0248064014008da067032c1840b0057829811c04a0177bc1e3fe0f907503a01cc0e407083601aa0c205101e23009802b812407002000c804400f4006001f40e204101c0083a01a00c205802a41440a0049024411408804380a00213008402b8154088038012008003200c0040016000f907b03a81d00e607083541840a203c55407c832015208a03c813c09a049014806402200e0057f83f41e20ef07083401820a004902280c00408c02600f205501c0080032008002c001f00e106e03501a00c805002600c00588003041780b805800840320118003841820bc05c02c013c04001ffe83e41d00e106a82e00f15f81e20e106102a4144092045021408202100ce0026010005802a813408203800c8044010005aa80cc04502100fa06c02a814009a02400c8028010005ff07e83d01c20bd04f027012408a03e7f83f41d80dc060827813809204501f2000f1074033c15e0910440042aa033011408403601700aa050026809003200a0040017300d806802e01600a004f026812408c0440060023f41f20e806a83241820b803c7402e015208f04380a2aa0240114086028013c092030013008002c0110050022bf03a01840b805802a4144092048022810805502801240600280100064014008aa811804c01600ae05502480e0040019008802aaa052019006802c01540a004f0248028011fe0f606b835418c09f04b015bf81f60f2075036817407f033019008402200f0070015fe0fd07c83c41de0c206082fc14407c,0x20841fea1fbb1f3b1ed71e251da81d521cbb1be21b641b011aaa1a1d1993190918721850180417c817231699161c15b814ea1443139e130712a3124011ea117910ec106f10590fc20f510efa0e490db20d270c730bdc0b6b0ae00a7c0a0b09b5091b088407d0075306d6067205be051a04b7046e03ba02b8021e0191012e007d0000)) else (if page < 31 then (0x7f83381820bf057023c10c00eafc110048018409a0300100022bf044012005001800a404000c002c441320610208066000ff07903c41d00e40680308144070ef05982b81576007001f40f206102c0134040011e004801f40f206102c01340600200088022000ff07883a017c0b005782980e002eb005381c00ce030816c0b0050027811804000e8003c41d80e805801c00df6007f83f41e20e806102f016a0b005102000f807003081600a0020b003fc1fa0f106103001780b5054828813208003e01c00c205802800a4041fe0fd07883b81cc0e406f030817c0a203f7883bc1a20b005782a414808f04400a2900c802c014009e049022002000f3204101c8066000ff07883ac1d00b003850018007103081040780380107c83c41840a904c824811408601455404c8240114055028012406a03001000440140068003fc1f20f107403601aa0c205c02c01440780387883a01600af054829c10807c038010407ff20d506082d414809901a7f83e41e20c105b02640f005602400da000f907883b01ce0d006782c3f41f20f107403801980c805802400e0050cc06401c40c205502681240520110045801c007f03881840ae0500248082a412206802c01400920440148090028011002e803241600a9048823811808802480a6900c803401840ae050027812400b5f819e0cd05482441100870086602400fa061028013408803001000440114906a01d00c205502681240295501c00cc06402000d806803081540a004d02480800155c090038814009e03e017809802200c0045501a8074030815409a04900a5c00fe07d038813c092029a403200e2061024811005201900478833418e0910438043d01d80e8072835410b0007883b01d00e104881c2c204d0248090028008002ea028413009504201540335502900c803401840aa04f02480280110007f83f41e20d006482bc153fe0fd07083541a00a004c8183e41e20e105c02a4140091044021c051b00a004c825811003500a8016680b403e81e40700350120053e41840a905302901440920488228110028b803f41f20d5054826410007103701b00a00490185f01f808003e81d00b802baa80cc04501c40c2055026809003200a0040016d00fa05502680e006a02400c802000b4007f83e41e20ea07303381840ae0548290122088038818009802f00c804401d0007f83f41e80e106e028412409104501f38019008003401840ae05002781240400088003f41de0ec07303701840b505101f2980cc038817009a044008d54048823411400a0024b815c06e01f00bc04c00e9702b80fe06e02080bc04c00e,0x1da31d401cda1c671c2a1bac1b7d1b0c1a821a04196c1915183c174916bf164215d115a2154b14e7147713d0132b12a1124b11ce116a10e010630ff20f5b0ede0e6d0e070d7d0d190c650bdb0b770b200aaf0a660a1d09c6096f09190899083507d2075506f2068e0604055f0508046e03f102f1026601dc015e010700bb00640000) else (if page < 32 then (0x3e01e20d5068832416c0a9048010406c0280105001f00a904c82000f204101800a0041f20f106a830016c0a904802000900360140083c41c00d506002d8152091040018409a04801b0083f41e20d505b02a413207801b7403541a00c005b02c015209104282000900360104401e20e806682d816009003801840920360180080011800800340104070029013008001a008f907883801980b604001f40c205802480e006c0290105f02000f9074035c1aa0b804001f40f006c02e00f3e41aa0c105c02d410a034e006002d810007d03081600a004d01c00d8052020f107703a016c0910308144092036a0030016c07d03080e006c0300105001fc0c005b02b80f20360148082800fe06002d815c07901c00d80411008003c41d80e805b02c012005001b00c00400110044402000f107603a016c0b0048018406c03001000440111108003e41e20e806a03041700b605a027813809003c014006c0300120080030011004001a000fd07c83b017e0bc05a828412408a03e7e83e41700b60580280080036d405b02d0138095049021006c035f905c02d814009901b00d4042015002db028406c021008d201fa0d0066832016c08c03401840b004f02480d80114007e82f416c07103080d8052020ff07e83a016c06102c812406d6007002d80fa0580280134082036008e4831416c03600880370416c08804000d8022009c905b02c011004101c80d8033920b6057822008203901b0066bf82d806d4806402d80f2071028013406c0190040017f41c20d8064831016c09803c80d80420110040017c41d00d8064831816c08802280d800b1807c83a01c20c705b02c0152098048821c09003801b0064010005f9074038416c0a9048821c09003601080672418a0b602280d800b5502000f907883a01c20b6054826012208703c01c009003801b00d4048008002c001e60f1070834016c0b0054827012208703801a4092036014808000b6007002d80fe05002781240820360100066f815e0aa053024410e02ef907882d813208601b00a2aa04401f20f106782d815e08f02480d80600200088022800fe06002d810004101f80f007002ff105a82a413207100cc441e206102a810407003501000640113407402e01680b005482200e803c01c00d4029fa0f907b03c41de0e606783081700a905101e22205502480a403200c0040016900c802c013c092044008802000f610628154048019006002000b10028013c05e02000880300115501d00e106c03541a00cf06482281100480054001fa0ec06f836c17807cfd076038419e0cd0620230099550148094046022811005502681140156006e835419a08003e81840b0050010520190079028012408802900cf902fc16c0b301950018007f03e8104070019008f0032010007903401840ae04f024808000b550220090045018409e0300100044014008,0x20721fdb1f5d1ec61e221dbf1d1b1c691bec1b3b1a961a40199c192c18bb184a17d917271675154e14c3146013f0137313371285121411b1113310ea109410310fce0fa90f1e0e7a0dfd0d240c9a0c510b4f0a6909de09880932087e080007b7073906a1060a05a6053504d1046d03d3037c03190299021b01b7017b0117008d0000) else (0xfd07d03e01e20e407083501900c005b02c013809804882200f2070027810406c020fd07d03c41c20d506002e016c0a903c81c006c0200084001fa0fa07603701aa0b5fd078838416c0a905081e40e0036008c001fa0ec06e02f016c0b404c01e40b003c01c00d80480200040016000fd07883701aa0c105b02a413c09c03c80e406c0198804001fa0c805b02a413009003c815409e04001b00800231108003f41d80e106a82d815209803c816008203601000440100058803b01c20d505b021409e04901b00c00400110070023b01c20d505b024410a04c01b7e83c41c20b605482640e0036fd07882d815209904801e00a004901b00c0050020e806c03081700a90510280132092045022010e02800c7e83c41c20de064030016c0b4050026411008003c813c06c035ff07e83c41c20dd06402d81680a004c82200f204f02080d806bfa0f106782d815207001b7e83841ba0c805b01e40d004d01b00d4032011fd07883bc1d20c806082d81520a0048813406c02100c8047200d0058028013409203500c802000bfc0b6030817c09e036f106782d811006102080d80434006002d815209904001f00f205402080d8060020b605482640f805401b00d2820d8050026412c088042011006a024006002000be20cf05b028011003600870833c16c0b0054828006c010aa80b604c02280920360050026d81520a503c80e406c019b6054829410c036c105b02840c2036010fe83c41820b605802a414004001b0063f41a00cd05b02440a804c02280dbf41f20f106802a40e1fa0f907883401600a90387602f01600aa054827410b60078838016c0a004c82000fe06102a812406c010fd07883041700a002070030416c09901b00a3841b20b604c81e406dfa0e106082a41400990207e838416c09103c81a4092036aa814106402600d0058028012407002000c80280116c07902080e406d5502c20c804c01a00b005002480e00400190050022aa05202300c804c01a00b005002480e00400190050023f81dc0b6054824410e07f02080ff4016c091046022010e04101b00c72013006802c015c0a004901c0080032008003ec832016c09003c813409204101b0082aa05202300c804c01600aa050026812407002000c8028011fe0fd07883a01a00b6058013806d41078835416c0a904c013409004101b0042820f106a82d815204d024010406c020008d540a0822810804401a8090032011006002a820f8078835016c0a9040018409004101b00800234107882d815209004001e40c205802a81200820360100046680cd06482d815209904281e40aa04101b00a6300cd06482d81600a904c01e40b005502080d8040011,0x1e541d481c971c401bc31aea1a38197918a017ee178b1728168415d31508143d13e713501292121511cc116910c4106e0fc90f730f100eaa0e540e180dcf0d520ce20c990c430bed0b480aff0ab60a6d0a1709b4090d08d1082a07760706069605ff058204c1045103c6033b02ae0209014a00b20000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2106 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (9105+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9105 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9105 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9105 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9105 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9105 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9105 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9105 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9105 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9105 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9105 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9105 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9105 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9105 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9105 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9105 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9105 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9105 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9105 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9105 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9105 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9105 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9105 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9105 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9105 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9105 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9105 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9105 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9105 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9105 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9105 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9105 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9105 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 58, refAt (2048+i.val) < 9105 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2106) : refAt (i) < 9105 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_16 : i < 1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
      · by_cases hp28_30 : i < 1920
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9105, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2106) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9105, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2106
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbd0313839740c3100ad811a801bc0d1606050305818540c02079d00288188400b205ff07df82c241ab21055030d8003413820847037b803d40c62014f038a81d241276032f003b80504090e0293027b813cc0c46062700cb807ec015a0e7f07f882c82028300510310841540c36060507df82c240c020d4f039d82cfc08ca062700df809fc026a01e300a081d9419ba061d01c8c2aa40c1d02358037817fc0c02060507df82c24108e06f706ac818c420aa061b002881884029e071503a48182c0c2a0725027d80d741a52102902e08121c1276056501ea81cec167e033d06bf401be0bfe0601030283efc16120847037b835640c62071503a48182c0c2a06110578813ec06ba04870120824ea00b307150037801b400c6103703084014620aa061b038a81d240c0a0fbf0584817fc0c020cd9027c8185c20be06070536841c403420235022781be4123e0f2b03ae80f4c0c0606190327801441ab20847000680b1c17d60f9900308043c00b2036b83438007a058f00e101c88187404a704a904494016600a202350227841b409f207490308826740e4a03248028c13e40e920235022783cac0c06071503ae818640c9e091f01e981be40e6206a103978417c0c0e0cd9030b841c40342106d02ff818040c0a0fbf0584829b420aa061b0309818240c16062d03178038c108a0db701298183c0046065d08278366418f20855078d807ac00c20051002c8375c0c22099d030681c94194a091901b780dac1ac2062703b081b6c1d0604dc8129c181c089e06f9038a818141f7e0b0902ff818040c5a084506db818640c2e00e303178193c07a601a10536813e40e9204ab045b8347c132a02c70129807ec0f9203550308801840d16106506834094e0d5e097104c78092404aa0253011f40b1e0bd60b56811ac417c0c0e0cd9030b841c40342106d02ff818040c0a0fbf0584829b409f21055030d81c540e92060b030a808d40c06078b081180f4416d20bef015a823e41062092705d58257c0d6e08470329818640536014704bf8220402fa013108278183c058e0025030e80fae083a106e8163c18640c2e00e3030581854187a067500918108c10f204e10837808c4104a061c811ac417c0c0e0cd9030b841c40342106d027c841540c36071503a4818141f7e0b0902ff81804058e061104ce81c941172036101aa808d41e56048703ae8186407d60d5901928003403f6068706e140fae0c9e060f0392817fc0c02060507df82c2414da04f903a48182c0c2a062f00118197401c60c79042a83c6c1bae060d023080dbc06d60aa08192c1c54090e060507df82c240bfe060b030083564108e0631037b832940d7203310120c1cec06860b3e811ac0b1c0c2207150836822e406aa060f01b081c9420f2099d082f8181c19b206170838806840bfe0601030283efc16120a6d027c841540c360749022a81134064a006301f583564108e0c8f00888092402fa010f011a810ac16d210510830408d60c0e01a102ff818040c0a0fbf0584829b409f207490305818540c3a0a6305e6800a40452003701208187c046a06270457810bc168a04ea8215c18440e4a099d027c81d240c0a0601020e81f741892023f0120808d40c4e0acf04848183408560681050f813ae167a061881f5c186c0c2e015302ff818040c0a0fbf0584829b409f20749001181974183a0c3d060f803a40c32061d01e48107c16820b3d024181d6407d604eb02c0c1cb40af706f3068040c960e2a106d0308822e4064a045501aa8183c06c2072504ce841540c360cd9030b8054c20be06070838806840bfe0601030283efc16120a6d027c81d2407b6057b04b18419c127e066b033681874001a041d0835835620af7061700a9817fc0c02060507df82c240c0e0a6d027c81d2407a20b6902488355c02220713041683c12058f1055030d833640c2e0153082f8181c20e201a10836817fc0c02060507df82c2414da04f9038a81d240c16061500308407c0d1602c7022a81144204203db04e181e2c07a20b6906a7812440286058103278383c1c9a061d0386810741b0a057b06c6416060c02060507df82c240bfe0617030d8270c07a201530303829b409f20749030c8107c0da60e5301d7839341dba064b06ac8211c01ea1063009b816041d510491830b818141f7e0b0902ff8180412fe01030743840d40c3103db80278043c203502c78345841c4203e105f03038018420aa061b066c8185c02a601a10836817fc0c02060507df82c2414da04f9038a81d240c16061507958121c0eba0fdf06a781864009e010f009f8404c008a1011030e8107420ca0d590423803d4001a0beb040f80b1c026a00e5030f80f6c08620491022482264209910718836817fc0c02060507df82c2419b20617082f8181c14da04f9082a8186c0e2a074903118200408a208eb030c83cac090e03d30301841e40d16006104b18043c20fa062f06ac803d420e2061d05afc064c16bd1071831180ff420e1107d83018193c0c0a0fbf0584817fc0c02084700718301e0bfe0601030283efc161208470305818540d6e060303118114414da096306038183c16ae035907cd841ee1d46061c883cc184420eb07250403441b60bfe0601030283efc16120cd9030b8417c0c0e0a6d027c841540c36071503a4841b40c4608010228823ac0c320f2b02438110407a606030032841c40c3a0193007082fac1ab2062f068f841cc20ea04c301ac80d9c20ef0d990307441d60c5e0603030283efc161205ff0305818040c2a048b024c81df40c1e060d03408301a20e706f9024a8224a20e306030311811440bfe0601030283efc161206070536813e40e92060b030a82954092e035901b380d7c0992060f030881a5c0d160963006b81fbc01a600c503138115c096e0e69030f81be411260f2d00c5803941b3208468836c417c09f20cd9082a8186c0e2a07490305818140c02061508368180c0f1603d1079580c0405d602f50182840cc12be044f030882204203e1073020e841c420de03688839c41cc0c21) (ReplayFast.packedGroup 2 0x97006b8011c0c8a0091040f8199c0c3e00cf01478188c0f0a0359025b8183c09920fa101f681872046b068b0305818541b1a0a8905708183a0283093f06de839e40c3100ad80288188400b205ff030283efc16120d59082a8186c001a060104e08053c0e2a0749003781a2c046a00ad01b180d5c0c46060f00cb80a3c151201dd006b839fc127e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xaf01498189c04fe0fad00ea8077415560a728149c181c015e068b00288188400b21055030d800340e2a074903058185409e60ab307ae8121c112e060d06a780504009e) (ReplayFast.packedGroup 0 0x149c2704029e))))
def a0 : List (Nat × Nat) := [(40,0x3f41e20e105b02a40e0036), (44,0x7e83c416c0a903080d8042011), (55,0x1fa0f107402d8152099038010006c004), (86,0x3f41e20e805b02a413207002480d8022004), (160,0x11008003c41d00b6038014006c030010004401c008), (282,0x14008003fc1fa0ec07303701800bc05b02000f204101b0080032011), (288,0x55407782fc16c0a9053822810c036), (297,0x3f41d80e807283541880a4), (329,0x55407e83c41d00e006002e416c0a904c02280e006102c013c09204101b00c00400190088038014007), (355,0x3f41d80e807282d8148085026812408a036), (402,0x8003c41d80e805f82f016c0a903800d8050004), (437,0x8802400a00290088038018008), (456,0x3f41aa0b6054826406c034), (493,0x554088832013006802c01400920380100064014008), (501,0x4001fa0fa07603841aa0b5), (584,0xa403f41a00c805b02440d0058028013c06c008), (701,0x1fc0df06d035819c0bf), (704,0x1fc0df06b03381960bf), (1455,0x14806401540a004d0248118032008), (1539,0xfd078838416c0a904802100f00500278124088036018008003200c), (2105,0x3f41f20ec07403941880a9), (2106,0x3f41f20e106082a4140040), (2107,0xb605a026010805802200e006c02000c8044010005), (2108,0x7e83e41c20b60548280080036), (2109,0xfd07c83a01c20b805b01e00a8036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63100a78000c022a006703428181c123e060d059f801d419da062300cb807ec203e010500898020c0cca065901928183c065a072704cd4247e015e005103108045400ce06070039817fc0c0a0fbf058483564000600ad0301818040c2a060b03c583574124e0619038a8211c0d9e02b903fa818c420aa061b00a782acc05460455022880cb40c460c81080f83b441192061d061b8352c174a09f68464c08a4119106f180568180c0c020605030a8182c0f1600510310802bc1aba0927030c817fc20aa061b07df82c240e2a0847036780ae4176e099103fa81d2409e60897037b835640c62014f033681154089e04510237822bc0c460197037883474063e064d0033809240c0e0a0906b68246601c2061c8378c1bc40dde0f648326c188c1aba060503008359c0546031f0033801cc203e0607011f83794157a022501148137c0c3a03358394822d2063f09190308402be0e9204f3038a8225c0bfe0601030283efc1612084700568180c0d9e0615030581e2c0dee1055030d8356401ea0631002881884029e00af030881c940c9a071303118065c022a102903368181c08aa04530227829b4020a0111012480cd4063e0b3f03eec0ce406f5033583038188c0e4a060b030a80cd40f6a0361030781f6c154a0c4f030e4045600a2062102ff818141f7e0b0906ac818c40c020847037b818540c1600ad030181e2c0c22064d03118065c0e9206cf038a81c940e260663082a8186c01ea014f0001807ec064a042b01968045415d6094d03068004c0f7b067d03cdc01d4012903258001813cc01ea074905598121c1152060d06a7804140026067d003a82dc2015f0749027981c54112e06010302818540c1600ad030181e2c0bfe0fbf05848211c0dee1055030d8356401ea0631002881884029e032503118114412ce0ab307ae83f2c1cf2066d030682cfc0f0a061900018004c00ea0ced019b81edc0c0e00af0307837ec006e061f025b8132407da061d03ed803840de70111008440c96064a0749027981c54112e06010302818540c1600ad030181e2c0bfe0fbf05848211c0dee0d590318841540c36005103108053c032e028f03798114412ce0ab3073c819b4167e061903428000c03f607b704bf835c40c1d06f3802881884051e101f00cb80c940e9204f3038a8225c015a060302ff818040c0a0fbf05848211c0dee1055030d8356401ea063100a78182c0c2a06f3039882acc1cf208a90336818340c32068500fd801d41cae097e8398c065c09e604550227810ac115e01df0124807240e5f023f0396c2ac4157a0255812a81efa0de70051031080a3c203e0197019281d2409e60715044b818040c0a06150305802b40c06078b02ff83efc16120847037b835640c621055030d8053c0c2606090536825ec0c0e0de503368115408a6044f0457819dc0cde0671033f81834117e03cb030c83ce40c3a0d6d05ce8243404920ab10350c3314047d0677834b80a3c0f660b2d048082ac40ceb0abd03df419b60e9204f3038a8225c0c0a0fbf05848182c0c020615055982cfc136503258300818140c2a060b00568180c0f1605ff07df82c24108e06f706ac818c400a2062103268188c032e0325032ac29b412f610290303419360e9204f3038a8225c0c0a0fbf05848180408a2035f05598174e167e03368192c1d2409e60715044b818040c0a06150305802b40c06078b02ff83efc16120847037b841540c360d59007a818c400a2062100a78407c051e032500ef810ac156608a9059f8041409d701fb0198410ae08aa0453008240c960e9205ff0300818141f7e0b090423802b40c0606cf037b81c540e4a071302798225c20aa061b06ac803d400a2062100a78182c0c2a01c90558810ac08aa0453022882c2c0649042b8279818840e9206010559839e417da061904b781372064b072503a481154089e023f012a83042015b05ff0300818141f7e0b09042381bdc20aa061b06ac803d400a2062100a781c540e92060b030a82704001a005900568115408a6044d0227811440c46019706478077c04920115008c8043c0286093f07b681b3c0ed60627045780c940d16101f0147829cc047e01c9033b82af404aa09f5006740c960c4e093f030d81d240bfe0601030881c9409f60713033180a4c0c1a068107ca836f40c9a061901e58120c1a9e0d57077e804d4011e065500e082fe2052704fb039282024056608be8056c01440c42005902ff818141f7e0b0906ac841540c36000d030082704029e071503a4802b40c0e01990149818440e4a04fb06948121c08560687034080c940c1a099d01bd811940566035f0313824fc0c4604ab80df809e40f35042b83a481c5405260611027d8121c1a9e0d290392801440c4200ad03038066400b205ff030283efc16120d59082a8186c001a060104e0803d40c62084700a780504009e0097009f804a4026a01bf031382acc1eba0897030682cfc0856008f004882bac0c8a03610023410ae0e4a06f7030d81884029e060b030a819a40cc60713036781b540d72061901ea826e4066205d3030e822341e5a0c4e8149c01440c4200ad03038066400b205ff030283efc16120d59082a8186c001a060104e08211c0dee00f503188053c0e2a07490345810ac0c4e04f305598234c090e089700a0818341a9e0b3f00278025c0526072502548198c0e2606cf036a81ae407aa05c10198412a6011e00910064837ca052700510310841540c3605ff030283efc16120d59007a8003400b200ad0303810ac0c4e0749038a813cc090e0d4f00a7818041382068b00a0804fc026a0b2700878035c012e063105598225c167e060d046983d7403320847037b8182c0c2a0293019b80ccc0f1607c7035e802ac00ea097307468346c07aa0c8f050a83c0c007201fb005f8188c0f7a07850839835a20857068b02ff818141f7e0b090300827040c36062100a7806fc1f5a01d500f1824fc1b7a0135030c8353c1ca902938345801440c42060700cc8016420aa061b0006817fc0c0a0fbf0584818040525) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd59064d8184400ce101f0192808fc049e024908168247e14120d6d030e40c961bca062100cb818040c0a061503058180c0f1605ff07df82c24108e0613030483314045201af030e807441ada0b9e808ac02b40c0606010302818540c16078b02ff83efc161208470367801440c4200af06ae81fd40e9204f3038a8225c0dee1055030d8356401ea) (ReplayFast.packedGroup 1 0x263e037e08af04b98181c00ce061104ce80c7c1efd097383108188c04f201970301818040c0a0615030581e2c1aba0927030c817fc1f7e0b09042381b3c0fea))))
def a1 : List (Nat × Nat) := [(86,0xfd07882d815207002480d8022004), (87,0x1fe0fd07882d815207002480d8040004), (138,0x1fe0fd07882d815207002480d8052004), (298,0x4001fa0fa07a03700ea05d), (329,0x1fe0fd07883041600af04881c0080011), (399,0x3fc1fa0b60578280080036), (402,0x10007e83e81c00c805b02a413208003c81d40d005e02801340920360140060020004), (410,0x4001fe0fd07a035417a0ba04f024811407c), (533,0x14807883a4152058028012408c008), (596,0x9704601820ae04c01b80b004101800bc05402000c8038010007), (597,0x11107001fc0f206102c014009e020), (629,0xe805802a414c0a404401e40d2049), (745,0x55407403981700b605802b81520a4045022010c036), (806,0xbc04001fe0fd07d03e01d80b605802bc14809104782300d006102c00d8050021), (810,0x554070030416c08a02480d8014009), (822,0x7f83f41e20e805b02a414809104301c006c028), (826,0x4001fa0fa06e01f00f2075), (827,0x8003f41f40f807003000f206803081600a004101c00d4060020), (848,0xbc04001fa0fa07c03701000790340160070035), (888,0x3fc1fa0f105b02a40fc07002480d8050004), (889,0x8c83200b00500248118088008), (918,0x4001fa0fa03c81d40c205d), (919,0xbc04001fa0fa07c02000f206803081740b0038), (920,0x3fc1fa0f807883a41cc0e006102a414408003c81840a004902300e0040008), (973,0x12e05700f806002f01500a401c007), (990,0x9702b807c02f01500a401c007), (1006,0x10006082f01700b005782ac14e040), (1124,0xfd05c02d813208503c81d40aa036), (1164,0x1a80b6026812408a036), (1167,0x5201900b6054826412208804281a00b0054028012406c007), (1209,0x4001fa0fa07c03c41c00b605482640fe06802f01400920360140084020004), (1223,0x8003fc1fa0f807883981c80e0067030816c0a9051028011e08603f81a00c2050027812406c028010804001c004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3032d818040bfe060507df82c2412f60615030581e2c0c5a0845082a8186c029e071503a48115403f600810311813dc090e0e79030c8194401c60e45030e8125c03c6060f039380d640e26035104f783dd203c7062f0011836b4008900af80288188403320003032d818040bfe060507df82c2412f60615030581e2c20aa061b00a781c540b36055702d082e840c320651072281874208e104f00fd83fda015b00510310806640c0205ff030283efc1612097b0001818b4108a1055030d8053c0c160615015680a742066060d0311819f403f600b300188166c0b4202f902488184403be01190147826fc1c3e0fe307b38183a006310330311802cc03f600510310806640c0205ff030283efc1612097b0001841540c36014f038a81d240c16061500188189c09e6089704698120c08a6032d022b8124402220eab0022818740046002704468236c0c1d003188198188c016601fb0028818840332060102ff818141f7e0b0904bd841540c36014f03b580774203a045302ea834a41fc50003882a8186c00a2062100a781c540e92060507df82c240bfe060b0300818541ab208470318803d40dee00ad030181e2c0d9e00af0313806fc0006060700cc800c40c4601e300fd80454079e07f502d681fb4056e076b06a78154c0f4901e380018181c057605ff0300818141f7e0b090423802b40c0606cf030a8182c0f1606f706ac818c400a20621082a8186c0e2a09b300f18357400ce094b030883094133901e380018181c006206230300818140c2a060b00568180c0f160715015d817fc1f7e0b09042381bdc065e00b700288188403320a6d082a8186c015e062700df8356401ea014f03a481dac03ae01df00f180114008e0641009a8353c090e0485072a813ec079e0619041380424058a0b308018c01440c4200030303806640bfe0601030283efc16120a6d015d841540c3600af0313806fc0c2a060b00568180c0f160847037b8356401ea014f038a81d2409ee09670243839e41a9e06190085800c4065e0e1301b3818441cfe020380eb8078c008e01398320804d202170d5d0033818440183035f07eb400c60c42060700cc817fc0c02060507df82c2414da061b00df8053c00620fad049e8073c0c22007785588069c146a061c8018c03d403ae01df00f180414026a008107104000e057600510310841540c3600af0313806fc0bfe0601030283efc1612084700568180c0d9e0615030581e2c0dee0d5903188053c0e2a07490037809fc000604f707d482a0c06c604870342801dc0e760d2504a98116c067a02b903c281c4c120e0d5d017c82bdc0cf20cb104064000e015e06270028818840576006f013f8150420aa061b00df815340bfe0601030283efc1612084700568180c0d9e0615030581e2c0dee0d59007a818c4029e0543038a81d240c26060902a38188c032e101f02908000c0a3209b3064d8379417e60525034b81474006207f5015c82644124e0bb70548835d40c32033f02918359c0546031301a380c441ec6033b036e8145c0a36048703898195c09aa04d7026c8134c0a9600c100338017c00ae0c450424820d4107e0837048e820f401760839041d818a40c56010b030e840b4034e00e100f0823741bbd010b8289815240a760545030d8180c0c020605030a8182c0f160927030c8208c0bfe0fbf058481c540d9e02b905db8142c0a5a07f50295814540c420197029c8153c037e053d0284814340a52014f0298814fc0a5e0ebd028f8311c057a097706b68143c0a4e010b0816814d417660537030f82e9411120511016f8141c07b205328085c077c03c6010b009a804e403de01eb01018047c035b09a30421403060c32101f03108065c04fe061b00df818040c0a0615030581e2c01ea014f00e58251c03ba01df00f18079c0c3a07b1009a80af41ada026505d980424176a061e8018c1a5c203e06270310809fc037e06cf037b81854126e0609030580b8c1aba02ef06ec8072c118a00c1005d8076c03ba0d6704208033c107e066b0337819c4106a08490622806b40c3a022900188026a035b062106ae80b8c0c020605030a8182c0f1609b506b681864035a090c8001c0aec00de0623080f801440c42019700578189c04fe1055030d806fc0c020605030a8182c015a060303c5817fc1f7e0b09042381bdc1ab2014f038a8000c0d0a01fb03368357405f201cb00ec807741c4a0a89003b827540c1d066d8311807ec0006062100cb8186c037e06030367803d4029e0749030283efc161205ff030081fd40572092700828320c176e061900a182ac4026a0e33076882e3c040a061d055e830d40c1a0c37015e82ecc064b0d67070b40aee015e062702ff818040c0a0fbf05848211c015a06030367818540c16078b037b841540c360d59007a818c400a2062100a781c5408aa04530227811440c460197013c804540c0e0325000180cb4020a01df03b583574057202bb08168187413ee0d4b031ec1bb417490325838a8415400a205ff030283efc16120d5903188186c01ea0601042381bdc015a0603030a8182c0f1606cf00578189c08aa045302288188c022a06070310809e4032e01bf00a78326c1bca0611080f80c941aba0dd900e58077c03c6024f02158253c0c7a0ad08192c11440c4600510310802bc0c4e0279038a841540bfe060507df82c241ab20631030d803d40c020847037b802b40c060615030581e2c0d9e04550229804540c0e0c9b03088407c1bca069700cb8113c089a01bf00a780ae41322092705db811ec0c3202bb019f80a8c1102097301928232c0395033f83088189c0c36060d0462808140cfe0b90815dc1ca417fa02bb0410404560c420197030d8053c0e92060507df82c240bfe060105368041403be076b06ae8019c1296061104ce82edc0e4a06ef038980cfc1a3900af82ff818040c0a0fbf05848211c015a06030367818540c16078b037b835640c621055030d801440c42014f038a81d2409e6089700578357405720bb7008a819b40de20455022781144131d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a3030c802d6209e00b48151c18040bfe060507df82c2412f6014f05d080f2c1f9e064b034382c3a016b060f0393801440c42019900018196c0c0205ff030283efc1612097b082a8186c029e071503058185412fe0c7300ef80464004e0025030e812b41402081101a7818440c46032d005a81a1413a20fad014783da40c4d02658028818840332) (ReplayFast.packedGroup 0 0x2a383c58000c20aa061b00a781c5404ca))))
def a2 : List (Nat × Nat) := [(1,0x7e83c416c0a9038012406c004), (24,0x3f41e20d005b02b81520a404c02440e004901b00a4040019), (59,0x1fa0f9076030416c07c030817409a036), (86,0x1fa0f105b02a41480a1048823c0e004901b00a4040019), (87,0xfd07882d815209904882380e004901b00a4040019), (90,0x1fa0f106402d81520a403801a00b0050026812406c0290100064010005), (96,0xfd07c830416c0b00548280080036), (133,0x1fa0f905b02c015209103080d8042019), (138,0x3f41e20e0067032016c0b0052024411808804301fc0f2068024811806c019), (156,0x14e06701b80bc050027811802e007), (214,0xe060fa07703981c80ca05e81a80cc064), (241,0xaa8098045016009a04401c00d404802000c8028010005), (257,0x2c20ce04c01b80bc058028013c08c0380100064010007), (306,0x7e83c41900b6054829013009104601c00d204901b00a4040019), (337,0x7e83c41900c205b02a41480a204c024812208e04602280e006102c012406c029010006401c008), (402,0x7e83b01b40b00578290138092048823c11808a), (415,0xfe067030016c0ae04001780a004601e00e006c00e), (798,0x3581840b6051027012e092047822810c036), (822,0x7e83e01e20e006702d81600a4050026411008504001fc09203801b00a4020007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabd051c82e8c114206c5061a80ae40c4e070d05c4402260c0e02bf01628407c03f6005103108065c00620057002f801cc0d0a000306ae818040c0a0615030581e2c00b20927030c8038c0ca2065b02ff83efc1612097b0316841540c36014f038a81d240c260609016580b6c0642035d01ab8183c0d2e0c6b030e80b7c171e0103076881ac403be0113008c8089c1a860083053b81a9c073a0ab30306802240172086101ecc1aa41605039d82ff8189c1f4a00bb805d80d1e160e0d2e819dc182c0c0a0601030a8234c06530993046240b7e0d2e0927030c819440c0a0fbf0584817fc0c02062d0422818bc0c16061501e78100411a6099303bb823140d8a1045045340b6e203e062100cb801cc0c0e0d5d0300818140c2a060b03c58249c0c3200e3032883efc161205ff031682114029e0715016d80f3c0fda0c0f04698264c1a9e061f0313821ec118a087c816dc181c0c420d5d0300818140c2a060b03c583efc161205ff03168211414e2003505d1832e4128902cb8162807ec00a2062100cb8181c057e00030018835740c020605030a8182c0f16005904938186401c60651032d817fc1f7e0b0904bd818b4108a1055030d8053c0e9204f704b380d8c19760a71001a82e8a058b00510310800c40c0e02bf0039835740c020605030a8182c0f1600590493818640bfe0fbf0584825ec0006062d0422841540c3607490311838b409ee045104b380d8c197602c1830e80b6c016b018d06c480fe40c3d00318300817fc0c0a0fbf0584825ec0e2a0031005a8188c015a1030805ac00c40c0e02bf03428000c0cb606010302818540c16078b07df82c240bfe062d0422818bc20aa061b002881884029e0197014780b14016a02cb017180bbc05be02c1019481dac1a820627030c813cc079606d3073c83b6408a60a848194c407c03f606850300817fc0c0a0fbf0584825ec0e2a01d900ee8077c01060a89074380c5c0c1e02e182298275205830003032d81a1405be00e700fd801440c4201970300817fc0c0a0fbf0584825ec0c5a0845082a8186c029e05cd063280b0205bf0051031080a3c203e01970303818141f7e0b0902ff818040006062d0422841540c36014f030e80b0403ba02dd84e8841220583062101478407c0c0e07490302818040ed608bd00e48189c0c3e0ab1027981da415de09d3083780b04019e060f006f83314182d00b5882a8186c00a2000300188181c057e02c5031080a3c203e01fb00cb81a14029e071503a480d8c065a0357030782a041512061d00ee8091c1c3a076b005a8234c0c4d02cb80fd81884032e0607032d818040bfe060507df82c2412f60615030581e2c0c5a084500a781c54059602dd030f8221c1a960c73030e8186401ce0f45049340b7603f6065b0300817fc0c0a0fbf0584825ec0c2a060b03c581884029e08bd07c183ca40ace0a79030c40b2e0c42019703038053c0c72003504508187c01e608bd0164c077c021902c5831080a3c03f6019703038196c0c0205ff030283efc1612097b030a8182c0f16014f02b280d7405f205c1049383c2c0c32061f061e800d4114102bf838a8184406ba02f9045c4073e203e028f011f402d600060031030380f3c00a206210300817fc0c0a0fbf0584825ec015a019701e58186420aa061b00a78196c03f60c3d001a8038c020601df03b58189c09e60131008c82ec40c5a084503a480a8c015e01cf005a400d6057e003503074073e0c42014f00cb81dac0c4e0605030080b340596061f0728822f40376061d01478073c186e0611015ec2ac41d3102a3830c81a1411ba06110127c1c94177100b58303818040c0a0615030581e2c015e02e101ae80d5c0c220a8b0307402be0e920605030080b8c05f20e2903088407c051e0e1e8056c0f2c0c3203cf0303818040c0a0615030581e2c1f7e0b0902ff8000c0c5a08450317841540c36005103108053c0c460e2d027b8114406c6061d07288187c059a03f903b780b74098602ef024c8303200630003032d818040bfe060507df82c2412f6062d0422841540c36005103108053c0e920199015e802b4054200af001880f2c079e02a3030c8183c0ca200e3005a81c9c1c8a01fb0040818740c4604ad027b82044177202c906fc801120063060507df82c240bfe06010001818b4108a02bd005680a84015e005103108066412f60615030581e2c20aa061b00a781c5420660031031180c3c117e01fb00598189c0ed601d700ef8093c203a004504f88337c0c720597061a82964021902bd80288188403321055030d8053c0e2a0749037a80ca40c1e02a308198234c1a5206230313818440ed602ab80ee83372054700a500018008c00a2062100cc8196c0c0205ff030283efc1612097b082a8186c029e03cb01e781864187a065100718078c03f60e450132c188c1c5a061c8056c18040c0a0615030581e2c1f7e0b0902ff8000c0c5a0845005680aac0546029d036380af4079603cf030c802d403f6026506768188a057b06010302818540c16078b038a80ad40aae00308155c18141f7e0b0902ff818040006062d042281b4c0c3202bd015580a742066003103118166c03f600b4815ec000c0da6061900718194c0e1a00ad0028818840332065b0300817fc0c0a0fbf0584825ec0c5e1055030d8053c015e02bd01e7839140c3a00b500fd802040c4601e3024b8183c1b420810805ac01440c4201990300817fc0c0a0fbf0584825ec00061055030d8053c016902bd8057801440c4201990300817fc0c0a0fbf0584825ec0c2a060b03c5841540c36014f081981ddc0c46068702b3807ec016603db06de402b600a2062100cc818040bfe060507df82c2412f60615030581e2c0006062d0422841540c36014f038a802b4015e02a3015781b4c20660031030c8188c117e00e300fd802cc0c4e027903b58231c03ae01df030f827c4021a039d015dc0b3c187502a38300818140c2a060b03c581c54054603cf07a140a8e015e00510310806640c0205ff030283efc1612097b030a8182c0545) (ReplayFast.packedGroup 2 0x5906ae8249c0c32008900cc8019c0216061108158188c09f6032d01aa807ec1146104f030740226000600510310800c41aba06010302818540c16078b002c8249c0c3200e303288196c0bfe0fbf0584825ec0c5a0845082a8186c029e0715030380afc00e602c500cb807ec203e0089022981134089e0451019682e3c02060a710768804c4006a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2cf058082c140cc20693004e8026c0d660691043481a940d52011d0433400c60c020605030a8182c0f160003082a8186c00a2062100a781c541f7e0b0902ff825ec0062) (ReplayFast.packedGroup 0 0x226090e00f303068353c0c3e))))
def a3 : List (Nat × Nat) := [(24,0xfd07882d8152091038012406c029), (26,0x16c09904a80d802a005), (68,0x4d02000f107603a016c0b405802b810e08403801980c805a0278134092047022010807003601a809004401e00e005c02800c005002000c005), (86,0xfd078834416c0a904881e00e004901b0080030008), (87,0x5001fe0fd07a03c416c0a104c82440f807903080d8060020), (90,0x1f20e006c832016c09904001840aa04f026812406c008), (93,0xa603f81980b404101f80d805c02700f0070014006), (231,0x2f00f805b01e40e80680308160082036), (295,0x8003f41e80ec06081840ba04d), (306,0x7e83c416c0a904c81e00a8036), (337,0x14c08003f41e80ec06602d80c205002200d8062029), (341,0x58418007f02080d4052020), (349,0x6b831815e0a9048822010e017), (350,0x3fc1fa0ec060827813809204501f00c205d), (351,0x7e83c416c0a904c8244080036), (352,0x1f20e006a03201700b6050026412c088040018409e04d02480d8030008), (356,0xb081a00b00500248118088008), (366,0x14006002d815209904001e40a804101c00d8060020), (368,0x78832416a0b00548298132088), (404,0xfe068030816c0a2050024812208a044010407e010), (413,0x1e20ec074034016c0b0050024411007002080fc06c010), (419,0x2980cc05a01d00d805c02700f0070014006), (492,0x3901b40cc06402d013408403a011007803800a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62300cb8015c20aa061b00a781c5403a2060f002e80afc2052002e802ec197401c6060507df82c240bfe06010303829b403c5002f838a8014420aa061b03108053c0c020605030a8182c0f16003100248249c00ae0003030c82b540242062300e88183c0d2e028f07df82c240bfe062d0422828440c1a067f032e82af4032e0369005c82a241202063300178077403de01eb045e8072c0c3e01c1002e407460c3206210565812b40c220947030e4015e000606010302818540c16078b04938186401c60fbf0584817fc0c5a084500188044c00921055030d801440c42014f038a8015c0c4e005f050882b540242062300cb81dac011601d7030880afc1596036103038183c14da082a8090c038c0c0a0fbf0584817fc0c02036301ac80d9c0c0e060f0536806640163065d00f14022e0c1a067f04628189c0c42027f030c8053c0e92019703b58407c03ba01e107f0803541c3e04fb07034017e0c4e00490018818040c0a0615030581e2c1f7e0b0902ff8000c0c5a0845082a8186c00a2062100a78115408a2062300cb809e40ed60f8300ee8077c0c3e0dc50081829b40c0e02bf081480b34203e0c3b07f04015e000606010302818540c16078b04938186401c60049001883efc161205ff03168211420aa061b002881884029e071503a4813cc112e0057022781144115e062300cb82ec418620b8903df818440cf20c2f00d7802c4051e07b3033882e6200af00030300818140c2a060b03c58249c0c3200e303288012400620fbf0584817fc0c5a084500288188420aa061b056a83f2c00be0bb10357806ac0c46090d01af80a240c2100498018818040c0a0615030581e2c1f7e0b0902ff8000c0c5a084500288188420aa061b002c83574124e061900248019c00e60607076f840a41bca0bf30045818cc021a0623080f8015c08aa0a11005c8048400be0f1b00bcc04b4147101218306819fc203e0697031382314037e08a701368037c112a0237060b402e60c1a067f080f81a5c00a20621038a81d240c160615055e8026c01be017904538231409e6089707ae822341e6a061c802fc1e2c124e071503a4813cc112e04870685826cc0d8e02b9060c81c34175204df04398138c09ca0964802bc01240c2a060103028182c006200510310801641aba00670303804340c46101f00018022c0c66011d07df82c240bfe062d04228044c1bca069705f983b7c00e6078b082a8186c029e07490615822140c3a0c3f055e830dc00ae061f00dd83d0403be024900e88220c01710057830a818040c0a060b0018801440c42005906ae8012400ce060700868188c17e6101f06f281a5c023a00030045818cc00e60edf044282af4187e102903c58249c0c3200e3032883efc161205ff03168211420aa061b00a781d24059a012102268113c00ae0a0f04c9830ec0e1a047b02378371417720b89046182eba00af012102278113400a2062100248017c1aba00670303800c417e600030045818cc00e606150300818140c16005900868188c1bca011d076f830ac0c3a0c3706228407c0d2e0885055e830fc20aa061b00a781e2c124e061900718089c2052005707df82c240bfe062d042281c540c2606090306819fc04460e4b045382474118a083f05c4820d40e1a0a1304244088e0c2a060103028182c1f7e0b0902ff8000c0c5a08450018801440c42005906ae8044c20aa061b00a78088a0243005103108012400be0d5d00338181c00620bf300018022c0c660073030a818040c0a060b002c804340c460de5008e83b7c1856061d061b83114203e0697044282af4187e1055030d8053c0f160927030c8038c044e0fbf0584817fc0c5a08450089840a400ae0a1100908088e02320f4101114089e1a8601e106d44088e00a2062100248019c0c0e003105f98000c011606330039818540c0206050305801641aba010d031183794023a0edf06158187407de0fbf0584817fc0c5a08450166818340cfe0c37080f830fc0226078b04938186401c61055030d8053c048e011904a7831a401ee0143031383554118a0795014d8081419ca0d1080a1c12f402770e8506ed404860c1a067f0028818840e2a07490309818240c1606050300818541c9608a7048e802fc118a083f02798225c106a0d0b0424826cc087209648086c114406c60ad48045c01440c42004900338181c023a008b008640476032e018d01324022e00a2062106ae801640062060b0302818040c2a0455004582b52021b06150300818140c160fbf0584817fc0006062d0422800c400a20621002c835740226004900338181c1bca0edf003981e2c124e061900718194420aa061b00a7830f40066061d061b8371c06c6036500868187c059a03ef078e4044e0f16071501e78114c1d69010d83108188c032e0927030c8053c0e9206050300803cc0376010d05ef8077c049201d104418387401730ab103138222c09e6071f004ec262c053608b48045c01440c42004900338181c06c6062300cb80d9400620de5034b82fcc20520003076f8015c00be007306ae818040c0a0615030581e2c00b20927030c8038c0ca20fbf0584817fc0c5a0845082a8186c029e071503a48115403de01eb050883ad40c1a03cf033f801740c3e00f300dd8042403be011900e88229c118a008b027983daa0117014300dd803cc029e0ba7009d8022c02420860802ec1a5c1dbe06190071819440c0a0fbf0584817fc0c02062d042280b3400ba0089001983c7407de061c8044c18bc195d005d830283efc161205ff0300818b4108a02cd033f81884032e0edf030c8038c0ca2062f00a78184c0c12022301148187407de0f1d07948213c10ae0d4307258015607b20b7e8024c000c00a2062106ae818040c0a0615030581e2c00b20927030c8038c0ca2003107df82c240bfe062d0422818bc20aa061b00a781c540e920613030481844057e102b027d8181c06be036101aa8384414da0199002a801740c46060f001181974209e0dab06d68214410a6045500f7807ac1b5200490084828440111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60e80f1c186401c606510310818141f7e0b0902ff8182c0c0206150392840a4189e0c11030381874035e0a6d0012837e413e501c1880f8184406c2102a8017c18040c0a0615030581e2c124e06190024800c400060051031082b540242062300178407c06c206108017c01440c4200030024818040c0a0615030581e2c124e0619001882b540242) (ReplayFast.packedGroup 1 0x17c015c005e045502268113c08a2005f03118065c17620abd00e08078c0c2209470147818741da204ad0319818d4180a))))
def a4 : List (Nat × Nat) := [(23,0x55407e83c41d80e0066032016c0a90500244114070030814009e04d024811006c0280100040014005), (36,0xfd07882d8152091038012406c021), (42,0x14c06601c80cc06402d014009e04d022010807402200f007001800a), (46,0x16c09802c013409203801b00d4040005), (47,0x7f03f41e20e906402d81520910380124088036), (68,0x2d00e804401e00e006a02400a0030010005), (69,0x3f81fa0f407883801980b605701e409e049022010406c020), (78,0x8003fc1fa0f406e03541740a004e024812208a044021c0f8010), (88,0x55404c02280b004d02200e006a02000c8028010005), (92,0x1fa0f507883a01800b605a02b8152079038013409204101b00d4048014), (134,0x7c83c41840a905102801320920488228050010), (137,0x7883241840a90510280124091045021c050010), (142,0xfd07882d81520990308164092036), (144,0x1f20b905b02a40c204d02480d8040005), (157,0x1fe0fd07b03c41b00d706a831813809604902280f8056), (161,0x1fe0fd07883601ae0d5063027012c09204501f00ee056), (188,0x9a83300fa0610278134092005), (224,0x7e83c416c0a905001e4072036), (232,0xfd07a83a01c00cc05b02d41600a904401e40a004901c00d8050020), (241,0xff07e83b01cc0e407003301820b603e013c09203801b00a0040005), (275,0x1c00cc04001840b6058028013c09a044)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8b018780aa40266061101a583afc09f60743043f831ea009307490279822bc1245003183108065c0bfe060507df82c240c02060304e08053c03be010f03b58375c0c4e08bf0306400be00061055030d801440c42014f038a81d240c0a0fbf0584817fc0c160601030a800c40092002f002b8065c0152008b030c80f2c0da60e7908198120c12be081902298113c00be0457045780ab40c2202bf03928181c14da049100ef8044402fa02af0213810940392061d00738009413e6023900b840abe0c5e060b030a82c6c09c200e9044682de2055b0619036981884032e06010302818540c16078b07df82c240bfe062d0422818bc029e101f01478405c1f06061f03f180ab40ed608fb00e582ac403860b1b0277803a416f203790837819dc0c1d02ad81478065c0c0a0fbf0584817fc0c0201dd00ef83ff4207e0fce802fc02a401160619073c8114c00ae0749038a80f2c1032005103108065c00920003082a8186c029e0627002f81dac0c6e01df0248402a600a20621002b8065c009200310300818140c2a060b03c583efc161205ff0001818b4108a1055030d8053c09fa04fb0279818440c4e101f03b5807741fc207b101878030c017a101907d5811b40dfe07fa8045c000c01c6005103108015c032e00490018818040c0a0615030581e2c1f7e0b0902ff818b4108a1055030d8053c0e2a0749004580f2c0da60e7908198120c12be081902298113c00be08af00548183c015a0607015f840a4203e1017033b402b614da104e8054c1884032e014f030283efc161205ff0305818040c2a0bf304678181c12de0a6d07184022e000600e300288188400ae019700178012400621055030d8053c0e92060507df82c240bfe060b0300818541762008b00548115408a6044d02278017c12fe08af0124805f412c200ad0307837940e4e060705c4821dc157a061d00e8c00941e6900ad80cb818140c02065d0827830f40c0e0033015f80b8c05de061d080f80a3c1c3a08b48054c015c00920003002881884176200e300cb800bc006206010302818540c16078b07df82c240bfe062d0422841540c36014f038a81d24090202af0056826cc0ff607c9036581b340c1a01d10307802a400ba02bf081480b8c05de02d30147823b40d2e067f030e8033c03ba076b045e8189c1bb6061e80e8c18040e4e035b00e8835aa015b0749082a8186c00a200030300818140c2a060b03c5800c40092002f002b8022c0e2a0481015680b14090e062105d88038c0ca20197031781c1c0cbe06f5037c821e40c1e01af00568189c1eba0d0b044682d340c3900ad80288188400ae01970024800c400061055030d8053c04f2076b06c5807741e52067100118181c057e00ad07fe40b160e2a048703108065c0c0a0fbf0584817fc0c02062d04228053c0c160897018a83bd40e720627019881eb40ed6065f037a80b441e52026583078008c0c0d008b838a81d2404ca044d0243811840115026582ff818040c0a0fbf0584829b40c0e00ad0028800c42052005700248000c01c61055030d81884029e02bf080f823b40c3a0de5034b80a3c005e02ef017182fcc0c6a063305d88065c0e92060b030a802e404ca045502298113c00be0885044082af41cbd02658018818040c0a0615030581e2c1f7e0b0902ff8000c0c5a084503fd8022a01730707037c83162011700510018817fc0c02060507df82c2414da060708148015c009200030071841540c36062100a780afc203e08ed030e800bc05de02e305f9837940c6a063305d881d240172008b00f2c23d41c5100ad8028800c42052005700248000c01c61055030d81884029e02bf080f823b40c3a0bb10300818140c2a060b03c583efc161205ff0316821140e2a045100908125c0f9207cb077a8342c01150057801780124006206010302818540c16078b07df82c240bfe00030316821140c5e00510310841540c36071503a48188c09ee045105ab839e40c32012103e481f541dea0707037c81b2c00ae0a6d03198181c1c5a02e301778187411020cfd01fc8187c119a01e100f2828e412160f34802bc00c40c0a0fbf0584817fc0c0200030316821140e2a06230228801440c420049027b839e40c32012103e481be40e0e060b030a81e2c1dea07cb00718194416ae060f032e81d24090e0d4f04b3823ac0c5e1055030d8053c015a0e4506d5818741472087706e682342005f00490018818040c0a0615030581e2c1f7e0b0902ff8000c0c5a08450317841540c36005103108053c0e2a002f04e08192c00ae0623027b8114411d60b57073c802b40c1e0619032e8008c01c60121042a81f2c03c70f9503064015e0006002f032580124006206010302818540c16078b07df82c240bfe062d0422841540c36005103108053c0e2a074900cb8070400ae04fb08148384403de061905d88038c00ba060f056581134089e01e3002f407be0c0e05ff030283efc1612060104e080f2c1b3e0819030680f6c1f29005780e0801440c4201970001800bc0c9605ff030283efc1612060104e0801240c2a060b03c5818b4108a1055030d8053c0e2a0749030880a3c0d160057030c80f2c0da60d9f07268075401ae01c9050a83f841c3e0ab102798361411a50057830881a2c00a2062101478065c0006064b02ff818141f7e0b0903008270400920031030a8182c0f16062d0422841540c36014f007182bb400ae01ef031381dac03aa01dd07ca81ec41fc200c3011bc0c3c0ff60223837f83eaa03df05ff030283efc1612060104e0818440d1600030071801440c420197082a8186c029e0049014782bb400ae064b038a81d240c16061502798225c1eba0ab3073c81834128e0f95030e8075401ae088d00e4807ae1c3e0bb8802bc01440c42028f00cb8012420aa061b00a781d240c160615022a8114c089a044f02288017c143601030279822bc157a0119070f8137a005f00490018818040c0a0615030581e2c1f7e0b0902ff8000c0c5a0845082a8186c00a2062100a781d24124e0113030c8038c005d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62102288188c032e0453022a800bc0c0600590001841540c36071500188280c0006045302ff818141f7e0b090300800bc0c0609c1082a8186c00a2062100a7811440c460197022a81c5400b200310081803a41452061d06348113c089a064b0316821140e92060b030a818641f9e070d0381810940eb200490313809e40ed60be700ea81834127e) (ReplayFast.packedGroup 0 0x5f830a82f5412e203ab03458077c0c22076b04b781c9400af0c110313400c600a2))))
def a5 : List (Nat × Nat) := [(23,0x7e83c416c0a904881c0092036), (24,0xfd07883a41a00b605481c0092036), (36,0x1fe0fd07883981c80dc06a83401960c205e02c0144070), (43,0xfd07603981c80dc06103041780b605101f80f8036), (47,0x15501fa0ec07303901c00d1066832016c0a204802280f206803081600a004f026812406c0200088028010005), (86,0x2aa032011406802c014009a04901a8064014005), (92,0x2000fd07603981aa0c2054829414409e04e024811407c), (232,0x15406a01d00c20550268124032005), (241,0x2200b6057014009e0360100044018008), (242,0x10007f83f41e80f1076035414209e04e024811407c), (245,0x14008003f41e80ec04001840ba04d02080e0060020), (247,0x2000f107603341900b60580280130091044021c0f2058028013c09203801b008002200c), (273,0x2f815e0a6052824410e02e), (283,0xe805f02bc152091044021c05c028), (306,0x16c0b404c00d802a005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19103ed801140c1e03158016800ba05df0d4f0311813dc0c2e061b030283efc161205ff030080e14092e03ff077c80e940e6e0e590691804d403e304b708264011e0c06060702ff818040c0a0fbf0584827fc00a20621002c841540c360157016f83564001a093f004b80214009e01d5042381bdc0c620003030b8114c0c16061503e381c540e92019d03b580114008e06270322813cc112e0ab3046983d74090e060d059f80f1c1a9e06810198818641ee20091033181994010601f106868183c0052061d01c282544111a0d78816fc181c0bfe0601030283efc1612060304ff801440c420059082a8186c02ae0003030b8114c0c16061503e3818b4108a02df06da83e040c1a0687034580c3c156607cb030881ed40c4e036101af8183c0c46019d0171c1dac03ae082c816fc18141f7e0b0902ff818040c5a084503018192c0c5e060704ff801440c42005900018185c08a6060b030a81f1c0e2a074901658022c1f8606230308813dc11fa0367039281f6406f60487030c8355c0dd6030b037081c4c0cbe06f50307825b401d602db874881872059701290027807540c96060702ff818040c0a0fbf0584827fc00a20621002c841540c36015700018185c08a6071503a48182c0c2a02cb00ce83aac0ed6082d0022818740c4e060f031c812b409e608970469829f4090e03c7046780b4e171a06188165c013c0c0a0fbf0584817fc0c02062d04228192c0c5e060704ff801440c4200590305818540006061703e38188c09ee00a900c88067c0312061d030f8125c072e0a7f065480aa61462060e8054c181c0bfe0601030283efc161209ff0416801140c1e00318013800be0e4e0a3e8001c01440c42060507df82c240bfe06010001800bc0c0609c1002c8192c015206230154800c406be036301ac818440c0e060f064580664058b004f0416400c605520749001881c5401520623027b8121c0006002f03018192c00a20621002c817fc0c0a0fbf05848180413821055030d8053c058a061d07168125c14aa0a5701578131c03360f4b030f81cdc084a01bb01658375c1916060d030882acc0e4a0cbf0168c1d4c09c102cb8303818840c16061500ea8013c127a082d07848183a058b02a903a4800c40e2a00a90311813dc090e00510310800bc0c06005902ff818141f7e0b0903008270400061055030d8053c0c160615007380ab40f3a02c5030f80b2c03aa010f046682dec11fa06188165c17fc0c0a0fbf0584818040c0609c10305818541bae0f81030681a1c0f9502c5876f8039c0c4604f703018192c0bfe060507df82c240c0209c10316821140c5e060b030a80fe4059a04c50261827340e6e0785042a8116c1bae060c8156c039c0c06064b02ff818141f7e0b090300827040c5e060704f980094009e084d033583e0205530749001881c5401520623027b8121c1a9e000300178180c0c9600510310801640bfe060507df82c240c0209c10317841540c36014f03058185406ce02a9030380ab40c1a0dd703408003c027e0ba7030f80abc0c3a0f9b074540abe07da0a548156c01440c4202a90303806640152062301b381d2400620715027b8121c11d6002f030283efc161205ff03008000c0c5a0845082a8186c029e060b030a80c3c15660461022d81e14098604c701d080fa41e960415065f810940ea6106f02708183c0e0e00a5019940aa60152062301b3800c400a2062100178180c00b2060507df82c240bfe06010001818b4108a1055030d8053c0e2a060b030a81e741c5a061d015481834061e07cb04ea81a1c1eae060e8154c000c0152062307168187401ce00510310804741dbe06050305818540c02079d01b381d2400620715027b8121c1a9e002f03018192c00b205ff07df82c241382062d0422818bc20aa061b00a78375c0d02000f0087804fc1c320855082e82e9c006a0081055b804ce11c6061e8054c00c40006002f03018192c0bfe060507df82c240c0209c103168211420aa061b002881884029e071503a4802a40c4e04f305598121c0c1a0d4f0007804cc203e008b03088181c0e4a102901ae801ec04730aeb064b404ce20aa061b02ff818141f7e0b090300800bc0c0609c10001800c4015206270559818341bae013f03a481c5409e6048706a7801440c42014f000782e9c0c3e00d70042807540d020f5d044b8065c00b2060b030a804cc0472061104e880a3c1c3e0a8907b48183a04730edf03028182c0c2a060103ce81884032e05ff07df82c240c0609c10316821140c5e0725081480d7403f60083018b827541276060f037c83004115e07e3030e821dc1cca0c3901418345202671055030d817fc0c0a0fbf058481804005e060304e08000c006200a9031382acc0c1a0dd7006b8013c03aa0681038a813cc1eba0749044b801440c420197002c8053c0c1606150303820b413e60045030781874004e072704d4828040c2209d1014783da20153005103108065c0062000300178180c0c96005902ff818141f7e0b090300827040c5a0845082a8186c029e071503a48182c0c2a027903b582f9c03aa01d7030683e04191606870308840a409f6060702438118408b6008b041683aac008a060f030e8009c13520a008045c40f41b6d005f837a8183a0063000300178180c0c9600510310801640bfe060507df82c240c0209c103168211420aa061b00a781c540e920615022a8114c089a044f02288188c032e003101ea811ec08de005f0045828a402060c69030e818e40c7600e90212802a40c4e027903b582f9c03aa060d049f83e041916030f0154804cc0d0e061101a581dec205206fd01b78181c203a0d450834402a60c460621030581854115e106f030783314015206110147830120153060f0311818840c16061503928304405060d15061f83214014e06068045c1884032e06030325817fc0c0a0fbf0584818041382062d04228053c03be010f03b58375c127e0c8b0313818340552061101b881e8200bf062100cb817fc0c0a0fbf0584818040c0609c100a78182c00bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6170229818040c0a060b030a81f1c0e2a074907df82c240bfe02df06ac8211c0c6206f7002383f0c0c220725027d80d8406f60487012080cda008f06030303817fc0c02060507df82c2413fe005103108016420aa061b00ab80b7c1ab2000d049f804fc009e063104238000c0c2e04530305818540f8e071503a48011c0c4604f7024380bbc0c3a) (ReplayFast.packedGroup 0 0x2418584817fc0c02015704ff81a2c001a1007073f8033c03aa0e668023c181c0006))))
def a6 : List (Nat × Nat) := [(1,0x3f41e20b605481c0092036), (23,0x1fa0f905a82a4128034), (24,0x7e83e416a0a901a006402a005), (35,0x7e83c416c0a904c02400e0036), (47,0xb6054829406c034), (69,0xe805b02c015208703c80e406c019), (84,0x8c03f41f20b605482600b003801b0080022005), (153,0x1920b805b0264128088043815806c018), (248,0x7c83dc1ae0b6030817c09e036), (284,0xff07883041780b805802b812006e028010005e0260088038018008), (288,0xafc0f807883801a80c005b02a412408003f81840b004f02401040700360100064022007), (340,0x2220b605a021008803600c8030010005), (342,0x2d8130090030815409e04901c00d8040005), (343,0x7e83e41e20e806b8354170078), (354,0x11104c01600700350100064022005), (357,0x4441fa0f105b02a413007001c00d8022005), (360,0x8003f41ee0f407983b01b80bc), (361,0x14c06602d80fa061028011006c00c), (365,0x1fa0f907403241820b805b01e00a8036), (369,0x1c009803f81e40c2058028013c0700350100064022005), (394,0x7e83e416a0a902a80d0032015)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60b030081854030206230228841e406be0ea3018080bb405ee030703e083a940c3a060304ff83f7c009e0097004f8043c0346062701388282c1be2060f024d8125409160029013b80f341a6a07c705b0829440c1a0c15030d81c64001e098503e183414192e0665033382564013600a503ea409de0c0e05ff0300818141f7e0b090301827fc0c2e09dd00c982d641c36004a80d1c1c94008e060700018083c09fa021303a4818141f7e0b0902ff8182c0c02061505e082424083204e1024a8122c11320dd5069a80f040c2e0ec1030d406060c22072500238181c0006020f027e8084c0e2a0749030283efc161205ff030080a0405160277031380604179e099d040480d5406da0373030781d8409ba0e9902728139c17da0d35022482cf4205e061700d18186403b700ad04234060600060277031380a040e4a0047030380834042a04fd010981d240c0a0fbf0584817fc0c160601030a80c0405da02f701838180c0ed20e990439827fc0f86043d0211818740c3209e5054c8185c01da006f83e3832f2008f000300238188400de028d03088031e05fa10248037c000c008e062106b1818140c160615030081e74042a020f027e81c540e920fbf0584817fc0c460ff7022880d8c0816061d019781f2c103a0ef5066581c1c0df2060d064481e141a26061b002880a1c04fa0627022b82dac12920489069a818640c3e03d1030b806041d9d0051830880bf420f1004783028182c0c2a060103ce8000c042a04fd010981c540e920fbf0584817fc051602850148809ec0c460ff7030880afc15e20627022880d8c0e4a0c8d04cc8180c1d02037307ec838a41282095d02ce80bc418fa0769074c8183c092a0fdd077b81cac0cb204b5045283f6c11820631061481bfc19d90003838a81d240c1606150028818840006061702298011c018e04fd003780a3c04fe062303138103c06c6089707ae81e141559006f80ed8180c00060617038a81d2408a600c7027e81204078e06190327801440c420059082a8186c02ae0047030283efc161205ff0305818040c22006f057881c942052035d031783b7c12ba068708158258c05ca02f106b0832940dea060f00c7818741fee02790141821cc0c4d00c780288188403b60603002c841540c36015700238000c0c2e04530300818140c16061503e381c540e920fbf0584817fc018e0611003782bc40e4a04fb0694840a406ba0fc50316818bc1dbe064b024380f1c0d0e102b04b1821141a9e0619017280bc403aa0c6d06b0832940dea060f00c7818740802034107d983ee4102a0739030f802e40376077081a0c3b7c0c32018f030e804a404d2060507df82c240bfe06010316821140c5e074905c68215410e608f3061c8189c0c46032d843d8315a031f062f007583642018f005103108076c0c060059082a8186c02ae004700018185c08a6060103028182c0c2a07c707df82c240bfe068b00c7834a41f8a03c704b18186403aa00c7045d81d94119a062300df803561e9e06268063c076c0c0a0fbf0584818040c06068b082a8186c00a2062100ab817fc00b2060b030a8000c0c2e07c700c783f1412c600d700ea8114c1a5203c7030c8011c205205c903a481c5409f6048701ae81c940c3a1047043b81a5c01420741006a8031c06fa02e5017881da40c4e08c500df81184039a088d05dc4063e03b606030345801440c42005900238000c0c2e0453082a8186c0e2a0749030283efc161205ff03008063c078e06190196813dc081e0363024380d0405ba061d07fd83bfc0bd6104681a0c13dc0c160615026181314092a048b039b822640efa0627065f81834037e04bb056e40b760c32062103018055c0c0a0fbf0584817fc05b9032d830b80f1c0c32060303458188402ae060507df82c240bfe0623016b80b76056a0bd106ac40b5e0c46101f030b80f1c0c3206030345818141f7e0b0902ff818040c3a0fff080583bfc13a2104680c7c076c0c06068b00288188400b2004700018185c08a6060103028182c0c2a07c7082a8186c0e2a074908198234c0c460627080f806fc031e061d048281864201602dc80c7c188c0c06068b03108055c0c0a0fbf0584817fc0c02018f03b28401403aa0ffd04ae83e0203b7004700018185c08a600510310841540e2a074901e7822a4057e103306948121411a604fd00ed8016400ce02418696824ca03b70621030d8189c037e0623080f8185c079e04530300818140c16061503e381c54011e061d01208373c0c3e0c35046b818340542015703458401c140e0b85054483ff40f6201db03078400c1ea609d48150c0f3c08a607c7038a8249c12060d2d016b824ca0483101f030b818840c36060507df82c240bfe0601030c80ad4029208d506ac8211c11da08c5031880e2408c203a701d18396407ee0d228047c185c079e04530300818140c16061503e381884120a0ff9030c4011e000606170229801440c42074903038011c079e08a90694813f40c2200670047818741ff20e4f030c4023e0bfe060507df82c240e92105500288000c008e061701e7840cc08a60d29038a81214115204fd04698189c0482063106ac8181c0c42061100338188c033a06010305818540f8e061b015a81b4c011e02a1015b8055c200202cb80eb839fa011f0003030b8011c079e060103028182c0c2a07c703a48415400a210330229834a40e2a04850454813f411a606270120818440c36062303038188400ce05ff07df82c240c620d59015a81b4c202e0025080f8353c011e015704ff8192c05960020815ac1844203e0621030c80524165d008f831181844203e060703108019c033a060507df82c240bfe0601080b80ad414f602b7030683f84118a09ad006c80374011e06e300228198c12b607130177c3a3c05bf06f501b4409060c0e062103088019c0c2e03cf0229818040c0a060b030a81f1c0c36071507df82c240bfe0845058e81b3c1fea024104c880adc0dd20bb704d6834740dc603410817409060c460611080f8188400ce019d030283efc0481) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x28b0311818040c0a07490142818440e4a04fd038a80d7c06f6102b0375809ec0c4e0e29024b818740c160615074083754207207a903068011c0c0e0215010983efc161203bf06f180f1c0c360603018581864188206e500d3807541b920797069d8187a0303061103928011c0c0e0003010a8083c041204fd010981c540e92060507df82c240bfe) (ReplayFast.packedGroup 1 0x9e60796061b030c83cec1d810209830b818141f7e0b0902ff8180405660de100278043c04ed01a38001806040c42))))
def a7 : List (Nat × Nat) := [(1,0x1fa0f105b02a40e0036), (35,0x3f41e20b60548264102036), (40,0x7e83e41c20b60548264080036), (55,0x3c41c20d806483101840a90510248114048), (71,0x7883801aa0c005b02a4132091040012006c020), (99,0x1fa0e106082a4132040), (106,0x1f20f106082d813207e03c0158090036), (192,0x7e83c41c20b60548204080036), (199,0x88815409a0350120030010005), (209,0x7e83c41920b60548204080036), (237,0x2aa032011408403401600a004d02480d403200a), (260,0x3441900b605082600d006102a814006c0300178080028011), (288,0x6802a41320910380120030010), (315,0x14808c032016c09804801a00aa05001b00c0040014), (316,0x15501e20d406883381900b604881d00d006102a814009203600c8050014008), (336,0xf106683241840a9051026412409104501c0090010), (346,0x1c00cc06002d80f205502780d8040005), (357,0x11907001fc0c2058028013c082020), (363,0x3e01e20d106002d815209904802000c2054024010406c020), (366,0x7003301800b604802000f205502780d8060020), (367,0x7c03001720b60548294130038), (375,0x3e01d00c005b02a414a098047821c070028), (406,0x5f81fc0d605b02000fe079037018409e03e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37103478114409f2071503a48182c0c2a038302f3838f4098604c505628187c092a048b04528183c11320d130052832dc19f6004f073540e0e02f6036f0028817fc0c02060507df82c240006037f04ff8187406e2001103478114409f2071503a48182c0c2a038303e38185c02da019307ef83a2c009e062f035d835640742002f030740e860052099700258029c006e039d84a48187a0707060507df82c240bfe060b030081854065e0ef503838197c0dee06f5037c8211c0c1e0b6b032581864031e0a5e8028c000c06fe061d02288011c0e2a060b0302818040c2a079d06b18014406c605a907af83e8c0b460de501978332c0d2e0029032f8169c12aa07ee81bfc11440c1606050300818540c0e079d06b180d8c08160bf307d481f540d6a0b7501bcc1b2c05cf02e706df40dc608a200030305818140c02061507e8841e400c2060703ce8358c06c6040b082d83ea206df00110001805ec0d1e0451027c8011c0e2a0749030283efc161205ff030081074132a0c9d051780ff4092e04db030781844099e04cd033c81ca41a0607cf01b7827fc014607ef006b801841fba0cdb07ef40dbe0c1606050300818540c0e079d06b180d8c196a0fa88106c27fc01460ee703f7400460006017b0347811440c0a0fbf0584817fc0c0205fb02c980834079a03c901e08185c0c32061b0008818741d4603fd07fb826240bda035f0303812dc0c22061f00308062c01e60b93075b4004602f6020d01e4818640c9e05ff030283efc1612060101e68185c138203c1030d8000c08ea03d303558164c0bee068f027c82b6c03660ae50070816c41a2e01310094841e4108a0b7b000f8326400c2061f0008818340c0e07d1018780a361ba2077a8106c000c0d56017b02c9817dc0bf6068f0228813e40e2a0749030283efc161205ff0305818040c2a048907018389c08ae045d01b2818340c360785030e8056c041a0ccb0734813240c0e10730274827fc0be209c50225824e419e206188106c000c02b605930347818141f7e0b0902ff81804081603f302068101c0c0e061f030b827fc01e60db1030c8083416a6006102d8841e2041b05f10073829d40daa084680bdc114409f20003038a81d240c0a0fbf05848182c0c020615030181e2c07a2048907018115c08ba07850106817a406c207b900bd810f409c207070386826cc056e06c7059f405ee09f20451030180f440e2a074902448000c041a05fb02fb80d940c3a06150300818140c16028d0303808540bd203610034817bc0d320e03030681a0c08ba045703c28011c09860e690264817b406b21073025b813a4019e060f02f88187c0896017b0116800a403060b4281b2c107407fa0cf504c440d8607a2078b038a82fbc06bb0eb5035b408360c2a060103028182c0006060301468181c042a071503a48114409f203d102448117408ae078503c583efc1a160213030c80834080e030705f7838040d6e05cf075a40c1e0f7202eb017a80a3e1d3607d68146c358c05f6010c8106c185c0c2a071503a4811440912045d03058115c0f0a0e27030d8380c1c2a020d00d08062c034a0767030f408560c220301083c4084e083e0f0d05ca408360bfe0601030283efc1612061705368000c0c1a0683030a8182c0c06078b02288011c0e2a06ad00c0807e41c26032f04d98354c06b20b3f0307818c40d6a0eb5034b8356400d20b4f0067406060c2e0151059c81242008f0003038a81d240c0a0fbf0584817fc0c160601030a8084c09fa020f01068011c0c0e0181014680a1c0522027d0311818840c4e0451014780bf40c2e0a6d018380ff40c3a02150301841040f1603d104b58186c17de0489047c818641d820847022e8372404ff01310610408560006018101468188c05220621018380ff40c3a00470303818540c1604fd013e8189c051e02fd030b806940bfe0601030283efc16120a6d022880a1c042a020f010981c540e920061013f81e2c07a2048907018389c08ae045d03068186c0f0a0ec100078342c02320b1f078740d6e0e2a060b0302818040c2a060303c582eac17de035783bc80cda060f05ff0300818141f7e0b0900238181c0c2a060b027e8000c0302028d01488188c0c42027d031380a3c05fa0617053680a1c041a020f010982b041592061b030c80c1c096a04b706798187c083a042300c5803cc0c3a0e870070804c41d260f07032980d0615a606028183c000c0302029101478188415920619013e8189c1582061b030a8182c09fa028d031180bf40c2e045100238181c042a020f010981d240c0a0fbf0584817fc0c0204c904c48125409160499030e822640c1e019306ea802b407a20d590301800341b8502fd822881d24080e0d3505638115c08ba04e9070240a3e0006018101468188c08a2027d031380a440c42004703038083409fa0213038a81d240c0a0fbf0584817fc0c160601030a801a4051e03cd0203834d40f8e0fc3055f8115c08ba060f03c2839a4099208b30839812dc09d206b7042380e0c06fe061f0225819740c3a061900c18108c1d2a005d04ff8256c146606028147c011c0c0e018100348000c051a06230228809f40c4e0291031080a1c042a020f027e8084c0e2a0749030283efc161205ff03008185c14da0279030183f7c04fe061d075180ff413120d53025b80f6c0517018b030f409fe0bfe0601030283efc1612004703038185c14da00030109808540e9204fd00c080a340c460451038a8180c1fbe010f002780a440c42020f00c982b7c16b2027707608040c0c32084700168335c071a041f037b81b5415fe089a813cc17fc0c02060507df82c240c0e06170536801a40e9203d103dc8389c145e0a3d030d818740c1e0ec100c980826014601a3801481f9a0303004703038000c042a020f027e8084c0e2a0749030283efc161205ff0305818040c2a06110392806040c42028b0142809ec0c46062701af81ea42056037b030681bac20720e2907ec83a04092e049b0307837540c3a002900d18185c14da0209030180f0c04f1) (ReplayFast.packedGroup 2 0x3ef821182d6c0c31004b8584800a4014a004b0745800dc0757062f06ac40e0e02f605ff0300818141f7e0b09000180dbc06fe09ff030e80dc40d1e0451027c8011c0e2a0749002880e0c06be035901b3818440c1e069706a381fbc0c2e00d701e683f7c1c4e03a180ad8186a0707017b01b7801440bfe0601030283efc1612000301bf827fc0c3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x71503a4818141f7e0b0902ff8182c0c02061501b78187406fe09ff01c18102c07e6040d02038187c0c2e016d07ef8013c02520e8901b38012c0c1e072701fbc27f4148e) (ReplayFast.packedGroup 0 0x12e09f2))))
def a8 : List (Nat × Nat) := [(8,0xff07e83e41e20e105b02a40fa036), (35,0x1fa0f105b02a4102036), (37,0x3fc1fa0f907883a01c20b605482400f807101b00c0040011), (40,0x3f41f20f107083601a80b6054826406c011), (189,0xff07e83e41e20e105b02a406c010), (192,0x3f41a00c805b024410007103701b00d005802780d8060008), (209,0x14904c01600aa03801a8080032008), (260,0x14904c01600aa04101a8080032008), (262,0x155018009004502000a004f02080f006a030010006402200a), (265,0x10007f83f41e80e106682a412409104502200f8010), (266,0x7e83e41c20b60548244080036), (316,0x2000ff07e83e41e20e8070832016c0b0050826012207c0340140082036), (319,0xa4837419806c02a814009a005), (325,0x1ac0b602c812406c019), (326,0x3fc1fa0ee070837415e0a6049023811402e), (327,0x3fc1fa0fa07a03b01c209e04e024811407c), (371,0x7083601a80b805a02841320960450220108018), (382,0x10007f83f41f20f107083241840a905102800f0060), (387,0x1fe0fd07a03b01c20a1049024411407c), (416,0x7883841840b60548288140092046022806c010), (427,0x7403081700b005482901440920478228110084), (429,0x1e20e807082e016c0a9052028006c010), (430,0x1d00d006102c01520a2050024812208a0440210050010), (432,0x7883a01c20c205482881400920488228050010), (434,0x4001fe0fd07c83bc1d00e106a83400f0060), (440,0xfd07c83c41c20b605480d8042011), (444,0xe106c03501700b4053828413208a044021c108018), (447,0xf907883841a80b605481c406c018), (462,0x1fe0f907883a01b00b805b01e00ac036), (464,0x19c0b6038814406c011), (469,0x2aa0214014006), (503,0x5301fa0e106e833016c07102a812406c011), (507,0x2980fd07c83b01c20bc05b02d40f807102a812406c011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x301018280c1c0c220abd034682ca202a306010302818540c16060303c5817fc1f7e0b09030b829b40e2a104104b582fbc0c360619042380544209d024783118029c0c020605030a8182c0c06078b02ff83efc1612061705368068410260247012480f4c2082096b030d8186402a2097e81e9c0c04060a0235875b81842009700110311813e4008e0003038a81d240c16060503008185400960235030181e2c07a20489022b8117408ca060d034180f4c06b6042102f480cbc11ce103a81adc18040c0a061503058180c0f1607ab038480d6a0843060f0053818040c0a0615030581e2c06020305018381844111a0abd034b82a240c3a00df001483e7a07a7071503a4813e40c0603d10244818040c0a0615030581e2c000606f501ad80cbc05ea05e90213408d600060715011a8056c07a6100e811ac000c002206230025811d40dea01f5030a8182c0e2a0235021c8120c0bfe0601030283efc161209ff0347813e40e920fdf010c8043c08420d4f070a834d4196e0617030c8068412e203c1030d410860e4e00030347813e4008e071503a48182c0c2a0acd010b818640d560421065b411d60e2a004b0241808d40bfe0601030283efc161209ff00088188c09f20047000181d240c16061503078029c08ea0707032f81bdc0df20c49042380b640c96002302318117408ca0879030d818341e36015b004f83e5208eb071500258120c046a05ff0300818141f7e0b0904ff8000c0d1e00110311813e4008e0749030581854016e01f5023a8186407920cb7070a8389c08ca061b03068056c001e0fdf010c8025c1b020959019b81f1c047e06168241c3f4400c20a9d0308408fe0c4601a1030c8029c0bfe0601030283efc161209ff01228043c179a023f06478040c0c3a0c4906ac803a408f7070d06ce411d60006001103118012c03ea06150300818140c1600b70053808d40bfe0fbf0584827fc0d1e04f9002381d2402d2064f02368185c034200ad06ac82fc41892067903928184408df07ef003082e0a08db064f000181ab402d2068f027c8011c0e2a03cd0791838541c4e060d010b8186c05ab0219064c407d60c16060503008185403e601f504d08185a046b05ff0300818141f7e0b0904ff8012c00220623027c8011c0006071503a48182c0c2a041f020e8108c0c32061d00b480654046a060f0053808a400520419016c8389c08ba0465030d831d401d600e106ac8211c0c2e0631037b81f1c0ba50235820e818740846041f02ff818040c0a0fbf0584827fc0006068f027c81c540c160615037a83e8c0e4e00b7011a802cc08da0061075381842046b06150300818140c1600b7030c8193c02d2068f038a83efc161205ff04d081f240c2e084500f98308c16b500b7838a81e2c0ade032e8025c00440c4604f900238000c0e2a0749030283efc161205ff0305818040c2a00b7002581bd41f46072701aa818440d1a02d504ff80184046a041f020e8108c0c32061d00ca83a7c1ab208470318811b407a2056f0474812241366033d022e82cfa08db06190356805a40bfe0601030283efc161209ff03058185414be09e5054c8013c0c2e00ed073580f340f8e03a301d380e7e073e061e811ac012c06aa0611016a801840bfe0601030283efc161209ff000181a340e4e0fa300088188c016e04f9038a81d240c160615021c808d41a6a0489065b8185c07a603c1067d807cc034203da811ac184400c205ff0300818141f7e0b0904ff8011c0006074902318117408ca061b011a8183402b60d8e821cc1c9c09f2074901e88164c0912042184708136a05ab004b0393813e40006071503a48182c0c0a0601030a8180c07a20489022b81174084202d5055a813820843071503a4813e40c0603d10244811940c020605030a8182c0f160003002580d540c22068d037a800440c460047020e810840c3a042702f480d8413660305021e816cc16460a9b00f983332084f072703a482384060e087101c1c2eac17de079e8025c00440c4600b7000181c540c1606050300818540096060303c580f441c4e061b01c181124084e041f021c81156029606188224c3efc0c1606050300818540e1a0725064480da20873060303078188c016e060507df82c240bfe0601020f8107408460619030e808a4032a0029063a803ac01da00e104238185c12fa06cf052e80da2084f04f903a480b5409b9038383018188c016e00030305818140c02061502f4816ac06c2030101b440b560e2a0749027c80f44091207b9027180d840bc204468025c183c00220623005b813e4008e0003038a81d240c0a0fbf0584817fc0c160601030a81a3c13fe0383030e8107405aa036903928012c189202d9023a8118c08ae045d030d8223402b6088b0270817dc0bde08b1075681be4116e0f2d0032817c418a902d9831181c540c0a0fbf0584817fc0c020d350244832dc0c2e03d301e08186403e601a107688186a05ab000303478011c0c0a0fbf0584817fc0c160601030a81e740b4a0d63016c8324c0ab202d505648184415820cf9003081a5c041a061a81c1c17fc0c02060507df82c2413fe000303478183c00220623005b8011c0e2a060b030a810641c4e061b00ad80e0c0f3a0d63064981564084b06110030810060d2e020c81c1c000c0e2a004700088188c016e060f02ff818040c0a0fbf0584827fc08320e27030d8056c00520195034780da400960401003080e0a0833062301e680f2407a60617030c8105603e60c948200c13e40c020605038a8000c009602fd02ff83efc161209ff034781d2409120e2707568186c00ca015b01c1c011406df004f04b140bf60bfe0601030283efc161209ff000181a3c0e2a0749002c83f7402f7004f00224012e09f2074901e88162c0af20301075681222002304f900238000c0e2a07490305818140c0206150228805ec0022004b03c580f440b16059102b78085409120579022b8117406ca0785030e80dfc060e0d0b02ac80bf4065e061701ac8351c0c1d004b80bd80dc4002200030347811440095) (ReplayFast.packedGroup 3 0x3030fbf05848012c08a606170536800440c4601a10001811f4178e04f9002381c540e92060b030a8180c0f1604210820825ac1326061b030c818340d5a068306f38060208430421030781c9c0c0606150025811340c16044f04578114c0c2e000305e3800440c4604f9002381d2406020305030881a34203e047505a382c8c157a061d024dc107409c104758393817fc0c02060507df82c2400960453030b829b40022062300d08113c089a000305e3813e4008e0749030581854132a0b6d05c4818740c320457855e810e601c20161050d410860c06001103118012c08a6061700d08000c178e0047038a81d240c0a060100538091c02a2))
def a9 : List (Nat × Nat) := [(8,0x7f83f41f20f107082d8152036), (37,0xff07e83c41d00e105b02a406c019), (91,0x7883a01840b8054829014409204882280e2011), (168,0xf1070832016c0a905001c40d005801b00d4032010), (189,0x8882600b00380100064028008), (192,0x7f83f41e20e105b02a412408a01b006402000a), (250,0xf105c02d81520a403c81c40d2036), (282,0xa0030016c07d03880e006c020), (287,0x4442000fd07c03b01b80d006402d8100068028013c09804901b00d4032011), (291,0x1f00e106402d81600a904001f40e206801b00d4032010), (362,0xb882400a004f0178044018008), (364,0x8003e01e20ee07603a01c20b605482000e807101c00d8032008), (382,0x4001fa0f107402d815209804801840b003801b0064028011), (429,0xf107403841700b6054828006c010), (439,0x1550232090045014009e0300100044014008), (449,0x3c41c20c2051028013e0920488228110010), (463,0x1b20c906382d80ac036), (489,0x14007082d814209103e81c4070036), (512,0xaa80c00480228100050027810406a030010006402200a), (522,0x7c032010007903881540a004d02480e006a008), (524,0x7c03c41c20d105b02000e205501c00d806a008), (530,0xaa80c005b0240114080028013c06c035018006402200a), (531,0x3fc1fa0f107783841840b5051027012409104502200f8010), (540,0xf806402000f207403881a00b00550268124070008), (548,0x3f41f00f107082f41720b605a00e006c010), (554,0x1980b6038814409e036), (555,0x1fa0f807a832010007903881a00b00550268124070008), (566,0x1fe0fd07883a01c20c905b02a412006802680d8022008), (567,0x32018008003401600a004902080f007003000c8044018007), (570,0x3fc1fa0f107082d816a0a903e00e006c019), (573,0x3f41aa0d0066831017a04c), (577,0xfd07082e016c0b001b0084032011), (589,0x8003f41f40f407603841aa0bc)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b811482692002f056f01e8818040c0a0615030581e2c0c96068f038a83efc161205ff04ff81564032a0eab0027803640222002107f080bac002e0301053482b2c0c32060f0075802c201e3061d030283efc161205ff0300818b4108a00030347800640c4e0047038a804ac025e0131009480bac01e2012d03068012c0c0e09ff06208092c0c46008b07554092e0006056f0023800640c4e068f03068012c0c0e021505ab815e4118a060f005181ec2025b061d00788000c026202eb030283efc161205ff0300818b4108a04f9002381d2416c6036d014c8186a01e3012d000c8189c008e0003038a8182c0c0a0601030a83f4406e2062300e0803c40f3a0d63064982fcc1bca0edf0308800cc045209ce8078c188c0496064b0317818141f7e0b0902ff818040c0e09ff00308120c0c220355030782f3404520dab00f9823dc01e20617030f80fc41f75036d8187813e40006071503a48182c0c0a0601030a81e2c07a2056f02c980a74136607cb024481c1c0e1206ff037a81be40aea098303be80bec0602036902b980d3405ea048b06f840a660c3a01310175804a4025e064b034781c540c0a0fbf0584817fc0c0209c307ef83dec0c2e09ff014c83f140c0e037f030883ff40c4502eb85e38114c08a2061704e48188a0563001700018164c0ade058b01e8813e40e2a07490305818140c02061502218112c056202eb017a80db4001e061b050c81c7c09b604dd026881d3c0e3609570389812240df20a5281b6c000c0e2a07490305818140c020615030680c3c05da06dd07c881c040e0e034b0238826ca05db071f037d81374049b071901a640926021e021902ff818141f7e0b0906ac8192c0c020845030b82704028a001903138000c03fa015b0347813e4008e071503a48181c04920bc7022882b34042e0ec1011f81aac0c3a099503074092601ae06170303808840c46024901ac80d7c06ce060f04728184204930623075182b140c3a060f032e83862048b0601030283efc161205ff000181a3c0c2e09c300878270402b6062f0325803a4180e01f305d6408860c0e0617030283efc161205ff00f980684011603da8108c06fc038e044a807dc03d401f603a9030b407de0c3206d5058d40606148608468025c182c0c0a0601030a81e7400950145827c801641fa204428025c358c19260de5030881a5c15850019827c8011c0006071503a48182c0c0a0601030a800440c46004b030381e741ac60c930813818440d1a0181000c807cc040e01f701088082c0c2e0ca3065e80f341a6a0f2307e38389c0c1a061b000780884028a0b7d07fe8007601ae001c80a2c000c0096060700088188c204e0181000c8081c0422020b03028182c0c2a060103ce807cc0c2e0ca3065e80f340e9204f9069a83f1c03ee071507138186c1e46060d0007808840bfe0fbf058483964083e041d0211818640c3a00ed04f08048c00b20fd100a28111404630437046f4088609f2058b017d815f40fd6044505648108c085e0437030c8048c0c3e014503ba406060006004b03038358c0c0a060b030a818040f3a00470649818441bca001103118409c17e604f9038a81d241f7e0603064480f4405f6070d082080d840c36045302268113c20ae08af03f5803ce0bee04dc800cc00440c46000300258181c1ac606050305818540c02079d00238324c0c22101f06f28409c17e604f903a48006407a2058b017d83c841a1e0ac903f5811140c3a061b067c8415c085e04370114834d41e46057f030f8353c0c1a0ca304898003c049a0774800cc000c0096060706b1818140c160615030081e74008e0c93030881a340022062303a483efc161205ff000c83ff401ae011900798185c02da09c104e182f1413620979000d8186c020e061904238194c071a0f8e8079c012c0c0e000306b1818140c160615030081e74008e0c93030881a3400220623000c83ff401ae00dd010e813e40e2a0fbf0584817fc0c26060901e68114c1e460e150713818340c36000f00ad8270c127e0b3706c0400660006004b03038358c0c0a060b030a818040f3a00470649818440d1a0de500088188c204e0bf3027c81c540e920fbf0584817fc00b20fd1056482b040c320cf9030d81ab401e603cd069a8114c08da0ac7070a827040032042f021b8085c1946061f011081dd201e70623081382b040c360611080f813e40e92060507df82c240bfe0601030b8415c20b209c103f8810d4199e061f0032c03cc1de1004b827c8011c0006071503a4818141f7e0b0902ff8182c0c020615002582f1c08a6044d0227811f40c2e08af05368060402da04750032808c400b20061030880c7c0e4a099d048b8183406e6036d03b081374088e06ab02198090e18fe061a8118c00440c46006500e0811d40006004b02298185c0302016d0347806840c2a044d03058113c115e0bc7027c8011c0e92060507df82c240bfe0601025e816ac09990065823a8000c00960453030b8060402da068f02ff818040c0a0fbf0584829b40022062300d081854089a060b0227822bc08e20bc7027c8011c0e2a07490032812f40bfa05ab01248183c0e4e04cd02f68407c0c22037b04a680bb405ee036d030681d840f9e0c710270813c4048a023102fc8090a099b0a6d022980f6c12f20bc5049f835640856064107694092614da01a102298029c102603db012482f14085504bd830b805b40d1e05ff0300818141f7e0b0905368188c034204bd03078029c099a0619020f81f0c198a0725054381842099b06230053817fc0c02060507df82c240c2e0a6d00d08297c20a602450350412f60c2e060b030a8265416da061d0256c2b7c0c3104758001806040d1e001103118012c08a6061700d082f1c008e07490302818040b2604ad018080c14060e061102c78407c12020475025ac1a5c0c1d04ad80c08000c0b26058b030a8012c089a060b0227822bc08fa045305e3800440c4604f903a4818140c0201c1023a8183c0842041f082981862084304dd05718111a030305ff0300818140301) (ReplayFast.packedGroup 3 0x114c08a412aa0a88817dc192c0c0a0fbf0584817fc0c02060704ff8006c05d7004f0755406560c0a0fbf0584817fc0c02062d0422813e40006071503a48182c0c2a078b01e8815bc0b260195018780db4053a05730228811c41b82034b038081c0c0dfe06fd04c18278c12ae02fb018080bd41be20575024980da2032b000302b7818040c0a0615030581e2c0c3a0fbf0584817fc0c5a0845031781c54032a0623022880dfc042a0b570125827fc0ab2060f006c833bc0146061707db836ba032b0195080f80704053303010308406560c1a000302b781a3c0032062700238005c0c0e0bf3002583794057e0131806f804b60d2e))
def a10 : List (Nat × Nat) := [(11,0xfe078838416c0ae05482440f207102a81400700360100064022005), (12,0x3fc1fa0f107082d8152036), (14,0xa082400a0030010004401c00c), (37,0xa0038416c0a904c82000fe07101b00c005e020), (50,0x7c032010007903a01a00ae0500278124070008), (120,0x5341fa0f1070835016c0a902800d8022005), (121,0x2000fd07d03c41d80e106e02f00e2061), (125,0xe806c03401880b6027811c06c007), (149,0x9a02d00f205501e00e006a005), (150,0x9a02d00f205502080e006a005), (152,0xa082d00f205502080e006a005), (162,0x3f41e20e106e03601a00b605480d8042011), (192,0x15502220c504502100aa02400c8030014008), (202,0x7e83c41c20d405b02a412205001b0080022005), (251,0x7603701a00c405b0214098036), (264,0x8003841b80d806801fc0be04f), (272,0x2220e806402d81600a904c021c0f207102800d8040008), (276,0xc005a02000f205502080f00700350180090040014), (280,0x29c0ff070837c19c06e027813408c00e), (289,0x19c0b6057024010007103601a00a003e01b00bc022008), (290,0x1fa0f1070832018a0b6054824009e0360100064022005), (292,0x4441fa0f107083701b00d006402d815209802780d8022006), (293,0x14007e83e41e20e105b02b815209104380d8040011), (294,0x7d82ec1600af055029811c02e), (332,0x1c20b60508244080036), (344,0x7e83c41c20dc06c02d815209104380d802200f), (373,0x11104c01e40aa0380100064010005), (374,0x4001fa0ec06e02ec1600af05302380f802e), (381,0x5b026012007902a81400700360180080022005), (528,0x10007f83f41f40ec07083701a00a004902280f8060), (598,0xcc06402d812006802c01540920360180080022008), (602,0xb605a010407a036), (614,0x55407883a415209804802280d00580280124070030010006402200a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3501b380cda054b061101158188405220165004a8179c0d5a06010302818540c16060303c58410c1aba0fbf02ff82c240086084706d9818340cfa0d59003a80f0c0e2a06cf015b800540c620451034c806ac054a0cb107f482cd4024609f902ee8189c0c0e0e61030f40a960bce06210228818141f7e0b09030081edc06b20b3f039e8131c098a092f02ee82d42045705ff030283efc1612004306ac818040c2a060b030181e2c108e0db303068025400ea03c3038a81b3c056e001503188410c08a20d65018280c040c0e06110055808ac0d5a05e7000881edc06b20953059f821b40912073d030e81d24098e0625014383adc0d3201b305aa408ae012a06010302818540c16060303c58410c0602061106b28181c0156030507df817fc161200430423836cc0c1a067d06ac801d407860715036780adc002a0451082a81f340fe6062506a78189c118a0275047f400460c22001100238087e050e06248008c18440c1e0697032c835940c0e00ab02ff818040c0a0fbf05848256c0c1a067d022881c54137e0d73006d8037c0c4e00830008807e40c4a0ff500b0c309c0c390095830180f0c0e2a06010302818540c16078b02ff83efc16120043042381b3c056e02a506ac836cc0c1a0015037b818c42086045104d980cbc1c260f5901b98256412a6035901b3818440c0e06a3039e8183c1ab6067f034b802540912078d077481d240c3206250143835cc0c4e012304ba810cc017e015f84ec813c202470611075b80774050e062100b2806ac13f207f7030f803ae10360616804ac18440d2e060d033f8356c0c260c43030a813fc0a0604f7027a81884135a00cf03128189c118a06db036c8037404b60b35004a839540c3201ab06f483c5404560c508021c18040c0a061503058180c0f16104301e1811440e2a0fbf0584817fc0c5a0845014f83cfc056e0619038881c24008609b305ab8239c1c2607fb030780d8c06ce061103038356c01d604ff0260818840242091b030b403ae0cba0611030283efc161205ff0300818b4108a06cd031780f0c0c2a060b03c5811440e2a0a4102448118c0c4e08c5013e81ec403ba0a25030b8206c1daa0daf030f823bc0c410043830180f0c0e2a06010302818540c16078b07df82c240bfe062d042280a7c056e0711007583d34008500eb832d8180c078607150300818140c2a060b03c583efc161205ff031682114053e02b703688194c1e7e061903178114409fe0503027b8140409ea06210312818442096068500918185c1236081b020483fe4081e061f049a8187412b600ab007583aca02470fbf0300818140c2a060b030181e2c161205ff0316821141e7e06190357806ac0c22104b031380f0c0e2a029f015b8194c08a200e300908057c02460e2f0097823140ebd0043832d8180c078607150300818140c2a060b03c583efc161205ff031682114053e02b703688194c0e1a0711079f818640c5e10430228829041d2e04890344818341a9e0463022c8189c0752062501388102401c6016104bd807e40b9e038d05eb8177c0356021d010f8329c0c420ae7008180f4c008606068204c196c0c32060507df82c240bfe06010316821140c2e091b020780ffc080e0607030e8188407e3095b078940ea60e2a04510520818640c0a0fbf0584817fc0c02062d04228182c0c2a004702f481e1409b6094302ef80e340c2e091b01ff8101c0851038d834481ab401c6016100fc838ac0245031781ac8183c06be0611034b8000c0d1a0363030380d9c08a204f7002381c540e92060507df82c240bfe0601018b8180c208603c3074b8356c1e9a00cf01b9818b40c5e0b4f042283cfc0c310373830283efc161205ff030080dca062f0359030780d7c0c220697000181a340bfe0601030283efc161203630303829b406ce0451027b8011c0e2a074900b6801840fde00d707ef80f0c09120f4d023380c5c06e70d590423818c40dee0b3f019840c5e0006016d01b18181c06be06110030817fc0c02060507df82c2414da068d03a4813dc08a2071501ac8183c0d2e0367002381fbc01ae0fdf006c818bc0c96065d005482d3c20120199030c815f40c42041f057e404060bfe060507df82c240c0209c10001805b408a2068f002381c540c16061502bf817cc0bea05cf04018183c0202061b01aa818b40c5e084501c980c5c06c6035f01b38181c0c220d470011801840d2e061d04148315407fe0c5e818bc13dc0e2a074901df83d3408a20489022c81e14065e0f9d04b48082e0df204df03a9829420203071500018173c1006060f02bf817fc0c0a0fbf0584818041382016d022881a3c008e060b030a80dc4065e0ef503e581f540cbe06f7030682cfc062e084706eb8003c0402064b010c8025c1b02020b00808215412da0033030383c5c0c390371830283efc161205ff030080d8c06be0425030340da60006045102ff818040c0a0fbf05848211c04520d5903478011c0c2e0355030d8003403e2036701b4407c606aa061b0001811440bfe0601030283efc16120847011481bdc1ab20631027b81a3c008e071503a48182c0c2a00b7019780cdc12ba05e7052a82e1c098a061d0245812540e7a0735059f8116c16c20d3501e3818840c32005907ee8069c03aa079700e6807c40c3d036d825b8189a06d306170228818141f7e0b0902ff8180406b2036301af8183c0c0e0611034b827fc00c200cf01068035c079e002107e380e8a06ab05ff0300818141f7e0b09042381bdc1ab206310228813dc0006068f002381c540e9203bf02448389c1e9a0467031382cfc0c1a033703db80cc40016035f01b38183c00ea0611034b835ca0453060b0302818040c2a016d00b48056c0c2e0619030d81f1c0f89005180ca818740c0a0fbf0584817fc0c02062d04228192c0006068f00238182c0c2a0229031180dfc13fe0025000d8013c00a209f30735801140c2e061f020481f1c198d00518205801420453068f0305818140c020615017d81e741ac60c9305f9837941dbe0611001981a5c0451) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60d004a819f41ab2007501e181c540d9e02b7000a811440c2202a5082a81fcc0f1a06250313823141a9e0409854b80ea601ba0f008152c18440c020605030a8182c0c06078b0821808ac0c420d5d07df817fc161200430423836cc0c1a0095033e8356400ea03c3038a81b3c056e0015037b818c408a202910152818940e920e2707a68189c167e) (ReplayFast.packedGroup 1 0x107601c2040b81d38185a054b06010302818540c16060303c58410c0456062106ae83efc0bfe0b0900218211c1b66))))
def a11 : List (Nat × Nat) := [(8,0xf907883841a00c005b02d015c0a904882140e2036014809804000e), (33,0x7c83c419e0b605480d8020005), (40,0x7e83c41c20d405b02a40a003801b0080022005), (74,0x7c83c419e0b605480d8050010), (117,0xf9074035c1a00cf05b0220090036), (128,0x1fa0f9078832416c0a9044012406c011), (145,0xf907403801a00cf06002d811007d038813407803801b00c0040019), (175,0x8003fc1ec0ee06f030017e0b605702780fc03e), (176,0x2680d405b02d00fa04101b00d4048019), (248,0x7e83e41e20d806482e016c0a904400d8022004), (261,0x2000fd07b83d01e20ef076033c1840bc054829414407c), (271,0x1f80b604081c4082036), (276,0xe806c02d8152085038814406c011), (277,0x2000f9078838419e0b6054813406c010), (338,0x2000f9078833c1800b6054813406c010), (395,0x3f41f20f106782e416c0a9044012406c028), (426,0x3f41f20f1067832416c0a904400d8022004), (436,0x3f41f20f106c02d815208802400d8022004), (438,0x1f20f706b82d80fc036), (440,0x7c82e416c0a904802000a004f01b00d4060011), (441,0x1d00e605b02c015c0a904400d8050004), (454,0x19808003881b80b804d02480a4018005), (468,0xa082b80fe06e02080bc04c00e), (504,0x2aa0330114071030815409a0290120064014005), (516,0xc005701fc0fa06e030810407c030017809804000e), (517,0x74034018c0c405b0220090036), (526,0x1d00d0063031016c08802a813408a036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60507df82c240bfe060b0300818540c1a06810002829040cf6070b038881d2c0e8a0747030c8002c078203c501df80f0c0c42061706f0806ac138201d504f282a641bde061d00718211c0242060700cc807241f92027303088189c06be0f55045282bea0243079d048a4002e0e2a04510002829040e16060b0302818040c2a000b009081e7411550121838a81144002a10550002829040cf6070f03a581d140fe6078d06a78117c0c16061503a382944054a032b030f80fcc0e160121021681114089606e50258807fc0c4e060d03408189407720163030e8272c07ae0ec7026580f9c0732035f0373834640aaa030c80b1c186402c605ff030283efc1612060104e08193c0c4a0adb058a80a6207730607022881c540c16061506c983ac406b2035f030e8183c0c220275813a8351a0373060b030a8107a001707150228800141482074b030c841540c4a0015033d81c3c0e8a07f303c68353c08be060b030a81d1c14a202a501958187c07e6070b0090810b4089601b900ff8058c088a04b103138193c0c1a068106b28074c0c0e03b900058107e0342019301c540ee608a2071501b3802cc1b25000b83038058c0bfe060507df82c240c0209c101f9810b40c9e068101ca831c41f2a0dbd01808002c0c22012f07c240e560c0e060507df82c240bfe060b030a8013c021e03db0808807ec07170eb1030e40cae0e2a0451000a84154000a0a41033d81c3c0e96074503f981e341a9e045f0305818540e8e0a5101528189c0c32064f038881c2c0c1a06810312818141f7e0b0902ff8180402d609c100b180e2c0f1607c703ce8006c15b60607002781874031603fd01dc80cac072903b9822881c540c0a0fbf0584818040762036701d9c1f24167e033281d8c181c0c0a0fbf0584817fc0c02081f052583564108a002305ab8183a07170619022881c540716032f01b980d6406c6036703078181c0316005c81c5c186402c605ff030283efc1612060104e08193c0c1a068101d88101c07fa038b030e81844100e0301056d40ec61aca060700c5817fc0c0a0fbf05848180413820627030681a0408a2071503058185403a6038b03088201c0602035f000d80e561b260ecd005980f6a07170d6503038062c0bfe060507df82c240c0209c10313818340d0207150462802ac1d9200d9006b84084103e0c71053783564108a02f507d74074e0bfe060507df82c240c0209c1022881c540c16061502e88159c1b26001b01ac80d7c01ae060f066e8184202d7060d000a811440e2a060507df82c240bfe060b0300818540c2e07c702038328c12360395042282cfc066e0ced03db80cc406be060703078257400ea0611058c8337202430619000a818340d020625022881c540c0a0fbf0584817fc0c160601030a806ac02ce012100b58185c0f8e0407065e8246c167e0b1d019880e2412ba056d054c405ae0c4e061f00de8189404e6060d0228818141f7e0b0902ff8182c0c02061500c28074c03aa01dd012f809bc1bc2016b03c5815b41c2606108090c189c04e60619030681a040c0a0fbf0584817fc0c160601030a80fcc03fe04b104e080484098a04cb02c68272c16b901218306818141f7e0b0902ff8180406be03670090818441ab208c506ee40a960c4e061903128182c0c2a06210139806ac02ce02a500ff812c416ce061d04e580fb4099604c901ac8065c18b6060e8152c18940c4e06210139818340c3e01bd00e68077404be026f00b58184406be0be5062b8099c046604c70247835440c1e0263834d8095a02d701bd0139823140d3209af062b8099c04ae035f01198398a000b060d082a81894002a0451038a818141f7e0b0902ff8182c0c020615027f8140c0a0204f50310818440c4e08c5034c826bc01b200d7004a8010c0c32074b02428024c02d606170407807fc0f8e0ee303038187c0ff20847000283f0c04b70e6b030e4024e08a200150308818940d32062104d78183401ae00950021818640e9601dd0305818140c0206150049806c40352061d071181adc0456061f03c8837dc0c2d022b8305818540c0a0601030c800540c42009503a58388c0d6e045107df82c240bfe03ed00ff80e640f220de1036980ebc105e03b100b2c3b1c14a1009386a7800540c1a06210308818940d3209af006b8025404b600dd00ee81a0408a2060507df82c240bfe060b030081854039201cd00bf8187c03fe019905278378402ca0607030e81e2c04ae0f1504ed82ccc012606b7076e82564170101ff8305818140c020615030b81f1c10350165811e8354407f6074b03108005408a2060507df82c240bfe060b03008185403320a4f06f08181c0c3a078b01b18276c0f4e06b702588294c01d706f90068c0e2c11250043812d807740c4a0699031081abc03560de900b383f241bfe01cd076d805fc04c6061f01fd8010a012b060507df82c240bfe060101df80f0c1bc206168021c193c025e00d7030681a040c0a0fbf0584817fc0c160601030a8002c1356002103c58270401d5000b8327818141f7e0b0902ff8180400160edd06ac82114073203b903c48038c01de080b030b4005608a20715030283efc161205ff0305818040c2a060303c580f0c2086004306ac8211c0d9e0db3015b81834002a0095003a819f402ca04ff0281813dc0a0204f50310818940c22062706ae81a64118a00d105928037404b60f0106a7807fc1caa061900d5837a404c601cd07f38185c1ff2081b030e823bc0c3d016582ff818141f7e0b090021835640c02061503058180c0f16084706d981834012a007501e181c540d9e02b7000a81bdc0c6210430228805940c32074b073c83ba40b5e03b304a980ebc066e0ced03db81b9406be001104d6405960bfe060507df82c2400860d590300818540c16060303c58211c1b66060d004a801d407860715036780adc0dee06310821811440456062106ae80a9406be033704a982cfc1536048903c681cf40e9205e700b28131c098a062502f18177407be0285030e810741dd20da4820ec172c0839) (ReplayFast.packedGroup 2 0x15022881c54000a0bd9030c83b140c4201670327817fc0c02060507df82c2413fe001b00ea841540c4a06af00d58119c0fe6078d03138140c1cf60bc3030f8066403fd016383878005408a20715000282f640c320ec503108059c20aa062500d5811dc077e061700cc807241f92027303088189c0017035f03d44001620aa0625000a811440e2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7ca8186c00540bfe0601030283efc161209ff022881c54000a0bd9030c8193c1d8a062100b3841540c4a01ab000d80754061a03bf00b18185c14820199028180722061b) (ReplayFast.packedGroup 0 0x657019903d980d9c0156))))
def a12 : List (Nat × Nat) := [(2,0xf9078833c16c0ae05481c006c020), (5,0x8003fc1f20c105e02bc152040), (10,0x3e41e20cf05b02a406c010), (33,0x2820fc07c83a01c00d006782d815c0a904001fc09a04101f00d8040011), (73,0x7e03e41e20ef070033c1800b605702a410007f02800f806c020), (74,0x2200f1068833c16c06101b00bc040011), (104,0x3d01d80e8072835419a0a4), (117,0x3d01d80e8072835419a0a9), (144,0x3541840a90520288132092046022810a045), (177,0xb003e41e20ed068833c16c0a903800d8040019), (178,0xf907883bc1c80de06c035c1aa0cf0630308144056), (181,0x1f20f1073038419e0b605702a414807f02b812006c020), (220,0x8003e41ec0ea07403981c20b602c812406c019), (233,0x2000f907883601a00c905b02a40fe070028012406c030014808002200c), (255,0xf9074035c1a00cf05b02a4090036), (277,0x5802200f907883bc1c00dc06b835419e0b605482000fe05002600d805e020), (301,0x2aa04601a80b604c015c0700360100064014008), (305,0xbe03f010007d03a01b00b8035), (314,0x18009803f81f40aa04902080d4032011), (338,0x2000fe07e03e41e60ea07403981c00d006783301780b605802b815206e03600d8040011), (390,0x3e41e20cf05b02a412007001b00c0040019), (405,0xf907403801840c005782a4144092045022010006102e014009204101e00c0040019), (453,0x10007c83d81d40e807303841840b605101e00a8036), (458,0x8884001f20f607503a01cc0e106402d8130058028013409203801b00a4040008), (472,0x2300f907882d815209802c015c0700360140080022008), (473,0x2aa03a01cc0b805b02c015c0a9052022806c028), (526,0xf1074034018c0b605482200e2055026811406c029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501428058c0c1a001500b781a3c08a2035f00d7807541a7e01c900bf8187c07f60297023c8049403fe062706f782eea052f0621003b806ac002a000500b780a140d1e016303068010c035e01d500e4834fc02fe061f01fd80d7c0a020451038a80a5c0c4e046305dd81224032e03bf030b40a5e0c42007700d580054000a016f014281a3c02c6060d0021806bc03aa01c90094808640a0206ad0327811440e2a0c77010b80494077a03bf05c6803fc0c2d01af830283efc1612060104f6831041f8a02970303404960a020621003b806ac000a0285000a805bc08a20d3f06ff8072402fe0125030f8321403fe009380cc8181a0087007700b1800140d5a0015022881c540c1606050300818540f16056f02c980f0c0b0a0043028080d7c1c260ef5038581c1c0df2048905288353c08c6045901524010e07860015003b800140b2606010302818540c16078b031080a1402c6068f0228818440d3200930021837540e160123005b4010e0c22062704628010c0ebd00938308800140c42007701428058c002a016f02318189c118a0092803bc058c000a06ad000a8188402de0451038a818141f7e0b0902ff8182c0c020615031281d24008e04f7003b81e2c0ade03c302c88161409120e2707a68116406e607850316818bc108a0b57030781974035e0611046281a5c135e012f060d818741ff20ff705128181a035f04f703a481c540af2035f06c381c94130e037b037280ba415f10077831281d240c4201af003b80d7c008e001500028188402de068f0228818141f7e0b0902ff81804077609c104d88300c03aa061d00e481014032e0a2081ddc011c002a00050310805bc08a207150305818140c020615030b81f1c077e081b07e28389c0c3e0a5f031380a9e037a077280d7c189409ee004700b181834002a00050310805bc0d1e0451038a818141f7e0b0902ff8182c0c0206150308806bc0bb20ee902318117c08b208c503c280a9c038a037303168211416ae060f034b826bc01ae0c4106f080d560c0e025184078185a035f06110312813dc008e074900b181834000a06ad000a8188402de068f022881c540c0a0fbf0584817fc0c160601030a8094409120e2707a681164118a0785015382f0c038a01af030b80d540822091b031682112054f0611002381d240c0a0fbf0584817fc0c0201a705dc818740cf209af006b83784201502518312813dc008e074900b181834000a06ad000a8188402de068f030283efc161205ff030080eec077e009500b38185c01ae09c10601806bc0c3a0ab1024b80f5c09b50163800281ab4002a062100b781a3c08a20715030283efc161205ff03008119c02ce02a70774809440c4a0749002381224077e03c3030b8270413620c03006b81874092e01630308806bc177203d783938387c0c1e101f0051841740c0d01af82ff818141f7e0b09030082704136201d5002381884178607f7008e8181a02c7062102ff818141f7e0b090300827041806061d031283214146a060700d78058a04a30451023381c54054e0ee900b3800140d5a00150310805bc0d1e060b0302818040c2a028501eb81e2c078607cb01af8094207af062100d5818141f7e0b0902ff8182c0c02061505e180ee406be0c8503e58181c0f8e03c580cc8185a0773062100d5818141f7e0b0902ff8182c0c020615030881a64038a07cb01b180d9c0c0e09ff073a40a9e08ce0167000a800140c42016f0347811440c1606050300818540a0604f70280811fc0c4a061100d5809440f1601c48128c18440d32060b0302818040c2a07cb0091c0d8c06ce01230303407160c42060507df82c240bfe060b0300818540f8e079d030b8181c13820b6504d84059e000a06ad0310800540d1e060507df82c240bfe060104ae815bc14be01d5006b8096402ce0503027b8140409ea0625030882a5c0c4e01ab069f81a640f0d0167800a800140c0a0fbf0584817fc0c02095d02b78297c01ae05d902ed8179c0d5a062100b781a3c08a207150092818940e92004707e681224077e061707a4818741fee0497030382ee402c7019905e1404960c0a0fbf0584817fc0c02095d02b78297c04b20129006b807540bb206ad03278188402de068f0142806ac1a7e0bc30092805fc0bba061f00b180d7c06ce0fe480b1c175c0d3e028502f48179c08a205ff03098130c129205e303138095c0f4601c5034a81a7404a20b108002c005408a20715030283efc161205ff0305818040c2a10550312800141d8a0bd90233818840c3201ab00b381abc02c6079d01b181f2c12ba06870153829040f1a070b038880efc078609ef030b82a64163a00e10195c24540c3902a7800a818040c160605030a8058c0f3a0005022880d8c0f96068707df82c240bfe095d082a818940e2a0bd9030c81abc0c9e0ec503108059c035605030280813d40c220627034c80a9c003601cd80ea8035c04b201cd03c382a5a054f068703578193c02ce01ab023381c5417b203c3069980a9c0aba056b04dd8158c0ebe01dd009780734024a0edb0186c15a4076d023b83438059c1ef20dba80b1c005408a2071503038058c0c3a023b018681c2c0d160a4102808184202c70015022881c54000a0bd9030c83b140c4201670233841540c4a060b0302818040c2a016303c68140c0a02076d05b38184403ba06170345828540f8e0fc080b1c41540c4a0451038a8001417b20619035783b140c42001501df8185c13720be105b3807840c22050500b18290204770607000a811440e2a000505ec818641d8a062100b3841540c4a01ab0233818141f7e0b0902ff8182c0c020615030e80c340d0e068b03088140406be0e13052081e34134207c9019981e2c0e1e074500b18185c108a0b1d018881f6406f607a900ea8077c04be019905e481af40d76092504e581bac0c4e030b013981b9417c603dd011d81d54098d030d800a811440e2a000505ec818641d8a062100b3841540c4a01ab02338182c0c0a0601030a80c340f1603c303c68140c0a02061107fc81a640655) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ab000280a1402c6060d03568005402de068f022881c540c0a0fbf0584817fc0c0204f5023183ba41786012301df802540c2e01d5006b8096413820c0306f780614142a061d030f80d9c1fd9012382318059c09ea0015000281a3c0c42016f003b80a14008601ab009281844038a0699022881c540912070b009180cba024b00430310801dc0356) (ReplayFast.packedGroup 1 0x21c17fc0c0201630306801dc050a01ab0021804940c2201230313823140ebe01dd006b834fc0392009506f0805fc03fe061e8091c01dc024a0611034c8010c0c42))))
def a13 : List (Nat × Nat) := [(2,0x7c83c419e0b605481c006c020), (33,0x2aa03e41e20e8070033c16c0a903881840a004d01b00c0040011), (73,0x16c0980308164092036), (230,0x4441f80e006002000fe07d03601840b805002080f0060020), (285,0xa904c818409a0410148064022008), (296,0x7c83a019e0cd06102d81440990490228090036), (339,0x11107002000fe06102e015c0a0020), (390,0x3b81bc0d006782a412208e027012c052011), (405,0xb60520264118088042815008a036), (426,0x7c83a019e0cd06102d8144092045012006c018), (476,0xf907403801800b605782a412008003e814009a03601800a0040011), (482,0x1900b6030816406c019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x601000a8182c0c2a07c7030b82704000a016d03ce8181c0f16004301e0813fc0d1e0451038a8297c0432010f05668353c1c2a0ee90244836540c4a0745056d8187407fa09cb02618132c1f7a01a1025883564020a00f9030f40726008e02710312406f60e2a0451000a800140d1e00430300818140c2a060b03c581f1c0c2e079d0303805b406be00c30193807e40bce0fbf0584817fc1382060d06388043c09fe074b065b8344c02de03db0081802940b96060f039081e041dda08930528405be0c16061502068064c0986012384e5818720187060507df82c240bfe060104e08183418e2060b030a801dc0cbe06f7037a8211c1d16060f0325825b40c3a00e300748312c0c310077830283efc1612060101d94010e002a00050347811440e2a060507df82c240bfe060b0300818540c42016f0021818640e9603bd005e8189c00ee027b028080d7c1dd20f4d023381834018609c1009181e2c0f8e079d06f08181c043201d500278043c03320f4700e48187c045603b30280809ec08a2060b030a807e40465012380618114400860619038a802f400ee050107748119c0c1a045906a781d2c077a0f4d01af81884000a0627013d8005402de068f030283efc161205ff0305818040c2a0123030f806f4192603f902b78179c03f204c306f081e1404320bd70312406f6037a001500028010c0c3203bd005e801dc0e960715028083d3408a20ee906a78119c01860123030f817fc0c0a0fbf0584818041382060d01af818840c4e027b00b781a3c0c160615030380664039201e7010c8013c021e020b01158384c03f205cf0119c3cc40bbe0bd702e58189420e60725043c408ae0186062103038066408a20043030c81c54017a0077028083ba406be00150002805bc0d1e060507df82c240bfe060b0300818540cbe06f7037a81be4108e060f052883004105a04b1030e8029c07da04c48105c17fc0c0a0fbf0584818041382061903a581c540c16061502b781b4c016e0589056580dcc0cbe06f7058d8183c0c9600e904b64079e037a001500028010c0c3203bd005e801dc0e960715028083d3408a20ee906a78119c01860123030f817fc0c0a0fbf0584818041382060d01af818840c4e027b00b781a3c0c16061507ef815bc0da6057f005b8162406e606f7037c82c6c045601c5807482de2037b001500028010c0c3203bd005e801dc0e960715028083d3408a20ee906a78119c01860123030f817fc0c0a0fbf0584818041382035f03108189c04f6016f03478182c0c2a01d507ef815bc0b2206d302bc802dc190a0acb01b981f540e0e065f037b81be40c0e060f03258156c167e06cb03ec8294400460a9b0179812c41c86084b07ce818740afa0c0a8091c17fc0c0a0fbf0584818041382060d01af814040c420627013d818640e96016f0347811440e2a060b030a83d1c037a01d5013783f7c0ade05910369802dc190a0acb01b981c1c0cbe06f703038183c0c960be500118099c1096023300738131c098a0b2b030e4030e08a20043030c81c54017a0077028083ba406be062100028189c04f603bd03a58005402de068f030283efc161205ff0305818040c2a061700ff8203c0f8e0ee3030f8181c1f8a07f9035b8211c037a0189030e80e4c0c9601cb01d3807541f2e0fdf032f802da017b03bd03a58118c1ba900778002818840c220291002181864077a001500b7811440e2a060b0302818040c2a0627003b8189409ee0ee9023382314017a061700ff8203c0f8e061f0303806f403120fc306e5402f60c2a0043030c81d2c0e2a03bd003b8189409ee0f4d0305811441dd2045903c28184408ce08c5031380054000a062100b781a3c0c0a0fbf0584817fc0c0209c1005e83f7c0f16056f02c880c5c065e0f9d03838082a017b04f70310818440522045100ea8035c1e8e07b1030f80d9c203e0aaf01f48130a00ef06110021818640c420015000281a3c08a2060507df82c240bfe060b03008185400ee09c1005e8063403320185030e8181c0c3e079d01b18352c13b606b7042380e6415de02cd032581b7c1c8600c3064580c2401ae0b73054b80c3c118900c381de81c540ade00b7077a81be40f320c60805ec17fc0c0a0fbf058481804002a007704e0818440d32000503558189c0c420291002181864077a074b00b781a3c08a2071500918187403520a4f05cd8075404be08c5005e8030c08ce0fa704e380d240ef60ee9038180c3c09ee0b1d05fa8095c0c1e086f00b3c0b0c1c7501238002800540d1e062100b78010c0c4e0077009180d9c0bfe060507df82c240c0209c103088059c07da0403030f8181c1e8e00ab00518075403ba060f054b82d5c118a00bd006182c7408ce0fa700d7c271c14c90167830880014002a068f0310805bc00860627003b8048c203e036702ff818141f7e0b0903008270408a2071503058185402ce061f07a3806f403aa01dd00f382a5c118a00bd00618119c1f4e034903bd81bfc0dfa030f0188802dc13960845049f82f140f4e064107614059e0c220005000a81a3c0c42016f00218189c00ee0123080f80d9c0bfe060507df82c240c0209c1030c81d2c08a2071503058185402ce01d500ee82a5c118a00bd00618119c1f4e034903bd81bf4061e031104e582c740f4e017f8796822b202cf05ff030283efc16120601000a801dc138206270002818840c220291002181864077a074b00b781a3c0c16061507a383e2c127a0e7f071183b6c0d6e084701cc8192c1d8e0167006b82a5c118a00bd00618119c061e0aba80b3c0ef418660deb03698058e076a012584178294a02470611034c818840522061901de81d2c1f7e060b0302818040c2a0a1504fd81ecc03ba00d7030e806c41e8e093d073f8388c0c3e0edb035b80fb407320c33076381b4c053e082f004ac29440769007783088010c0c32001500028188402de068f022881c540c1606050300818540c2e080f03e383b840ff206070208818741f8609fa8021c0054000a062100b781a3c08a2060507df82c240085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6190115803e4008e01c903128189c15b602810231818741b2a03fd0720408ae0c3205ff030283efc16120601000a8182c0c2a07c7030b82704000a016d03ce8181c0f160043027f81a3c08a2071500f9807e401860b6303a281d240c4a0adb030e8082e07fa01e784e58130a037b0043027f811440e2a074b056b806f201f305ff030283efc1612) (ReplayFast.packedGroup 0 0x1f3061503e38185c1382078b002180f0409fe0005034781144037a))))
def a14 : List (Nat × Nat) := [(33,0x7c83c41c00cf05b02a406c020), (59,0x1d00e605c02d81600ae054829006c028), (74,0x3c81e20e406f034019e0c6061028811c04e), (94,0x1fe0f9078833c19a0a9), (97,0x1d00e6070833c1700b605802b8152090028012406c0300140080032011), (124,0x55407c83c41cc0cf06082e016c0a9051024811408901b008002200a), (145,0xf907a83a81cc0c205b02880a8036), (146,0x3c81e20ef06e03541a00cf066823010e04c), (177,0x1e40f106f03701aa0d0067833418c08e046021c09c04c), (179,0x7e03b01c00d4068033416a09504602140b804c), (183,0x10007c83a81d00e607082e016c07802c812406c019), (191,0x7c83dc1e80ec07503a01cc0d706a8308144085), (215,0x3e41dc0d505f02e016a0af047021406802e), (226,0x3901a80c80628210092005), (228,0x3c416c0a904081fc0e2036), (243,0x4001f20ea07403981b00d506102e0144078), (261,0x4001f20ea07403981c20d506102e0144078)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182808101c1c6d003b8310814040e2a0a8f030780294000a061b00ad815bc0cb2035f07eb818940fb2071d039181ebc0c0a0fbf0584817fc0c02095d00fc8173c01ea003b03278186407920c91020680ff4020a061d008b821aa007701f900068188402b60fd7031281a1c0c0a0fbf0584817fc0c02095d000f833ac0432061d079980ff419560626800ac14041fa2071500b582a3c0c1e065901af83f5c0c4a07d9039181c1c0cf2070f03d781a1c0c0a0fbf0584817fc0c02095d00028186c08a20481024380574002a06070031802940c42075d01e882a7c0c32061703278012c108a000d000f83abc013e086b030e820cc01360041001d8370c00fa0ce28025c183c014a0659030283efc161205ff031881ad41ab2002307888038c0c3a00890670820ca002b060f07e8818141f7e0b090305818040c2a079d06b282a0c0c42073b01a18018c167e06b5064f83f5418110005822881c54002a000507e88010c01fe004b00b5818440fb2050103878290202d7006100368181c1aca0620807fc0054000a004307e8811440c16060503008185401fe06110030801b40c0e062100b4c1e7402d100ff800a8001400860fd102288182c0c0a0601030a803fc0c0e079d0814805a61eb20ecb03ea403fe0a02001500028010c08a20715003183a9c0c42070f038380f0415ae0f4d003b4012e002a0005002183f4408a207150302818040096061103ec83f5c0a020a8f0387819e40e46071d03128183c0d560659007f8181c00c600a5031080f041c720a19024480ff4088e0463030e806dc0c4e022d001480724125500ff800a8001400960611028083f440e2a0a8f03078010c1fae062503ec81c1c0c0a0fbf0584817fc0c02095d02288182c0c2a079d06b182f4c0b3a0a830310803e40826040f01fc8100c0c2e061f030e807e414ce025d071f403e60f3a0e49065981ada0097006100368181c1ac606208021c0d8c06be06070012c01840c210005800a811440e2a060507df82c240bfe060b030081854000a068f0021813fc07820233007c8009407fa00e704e0805a402da0ad7024483d3408c609cb0313807240096056f06b28179c1fbe060702618035c06be022a8025c00140e2a0043027f811440782016902448118c0c4e01c90305800940466061507a68272c15ae060d000a803e407fa00e700b681a3c0c0a0fbf0584817fc0c02037303168211401fe004b0303805ac0456035f0061405ae09fe045102c88092c0986062501af805aa01ff071502288010c09fe0169056b80f041e9a00f901b9818141f7e0b0902ff818040c5a084505ab8183c0cba00150325818bc000a048902318189c0392060b0012808cc0c2a09cb030680ff401ce016d04e081a3c043a00d9006b83f7c0b220ccb02618181c06ce03170804820b40c4a00ff05eb405a60bfe060507df82c240c02001502288010c078200f9001280ff401ce09c1038a813fc0466000503478182c0c2a070b038881d2c08d6061900b48193c032a0a5f06de829bc0ade058702c5802dc1dba0b0d00da80d9c01b201e7030f810b4089603b7020b8160c1a4d01e78303817fc0c0a0fbf0584818041382018b01d8406560e920625038580ff409fe0451038a8182c0c2a00d700ca806d41aca05e70303807b406be01bd00f3407b60c2201e9805583ada036b0749031281c2c08a207150709805ac065d019583a4818940e16060b0302818040c2a05cf04d08384c02d70367011a4039e0c0a0fbf0584817fc0c020f93030b4009601f20043000a800140d1e0451030283efc161205ff03008187406fe09ff0012819ec0e16074b03a4818640c4a016900d98039c04e20a99030b803b4080e0c528073c189408a2060b0302818040c2a056f005b8384c06b2036703088183c1d6e06990143808b4005209bc8012c00540bfe0601030283efc16120005002180dfc13fe061d007c80f0409fe068f022881c540c260609056b812241e9a060d02318189c0392016b00b68064c04de056f02bf80dcc0c5a062f03258065401ce002504228189416ae06ab030781a6c045a065d03c18386414e2085900da8008403d201ed0589405ae0e2a0043027f811440782048902318189c1e9a0ad7007c8185c03fe0407030f8288c2076016a8137c00140e2a0043027f811440782048902318189c03920d4f056b818341e9a001502ff818040c0a0fbf058480dfc13fe061d0347805b403260fdf010c8025c01ae010f011580d7c018601f9010b819a40b9e0b5904ee835640c920091832180242045706110462809ea01f3004301e0813fc002a00050347811440e2a060507df82c240bfe060b0300818540f1607c703ce8185c0c0e016d04e0803e40c22022b01378187404e20ad7024483f7c08c600d70313823140392027b83d880d9c015600c28138c17fc0c0a0fbf0584818041382074b03a4833da04df022b007c818440bfe060507df82c240c0200150305818540f8e061704e081e740c0e078b038a81144008604ff01198001407fa09cb013781d2c0e92061903128297c050e0699006b81fbc1b1a03670261409be008603fd007c818440bfe060507df82c240c0200150305818540f8e061704e08001402da078b01e0813fc0d1e0451038a82b5c09120fdf02318035c0c4e08c500e481d7c0f62062501b38407c14a9023383a28344a045700f90308817fc0c0a0fbf058481804002a060b030a81f1c0c2e09c10002805b40f3a060703c58010c078204ff0347811440e2a045f07a683ba40e160749030c8189414be0adb014381a6401ae061d03f78363406ce01bc807cc17fc0c0a0fbf058481804002a060b030a81f1c0c2e09c10002805b40f3a060703c58010c078204ff0347811440e2a035f007c8117c1e9a0ee9038581c3c0e92061903128297c15b6010f030e806f41f7a01a100fa8211c07b600a705328183a037b03fd03038185c0c0a0fbf0584817fc10da04c50307812e40e7a061f01998062c03f200a501ed403e606be05ff030283efc16120601000a8182c01f1) (ReplayFast.packedGroup 2 0x70703128183c002a015b001d8181c0f3a0d6305418188401f2040f02018185c0c3a01f90533809741e49003b80028186c002a015b028083f440e2a016b05478183c0cb2035f07eb818940fb2071d0391819e40f5e060507df82c240bfe060104ae8114400c6062100208185c03f2003b06ac821140c96004b030c80f241922040d01fe8307c0c39))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b81af811440e2a07d903d781c1c0e1a0337015c81b1c1849001581af81404000a061b022881c540c0a0fbf0584817fc0c160601030a825741fa2016b03ec83f5c151e) (ReplayFast.packedGroup 0 0x7fc2ba40571))))
def a15 : List (Nat × Nat) := [(2,0x1f20f106782d8152036), (10,0xf9078830416c0a901b00a4042011), (18,0x1800b601b0084032011), (29,0xaa80f907883381820a90500244114088027810002000a), (32,0x7c83c41c20c906082e01600a004902280c0040), (33,0x3e41720b605480d8042011), (37,0x10007c83a01c20b805b02d010e07d02681240780360148064018008), (72,0x12e05701b808e03001780a804c007), (115,0x1d00e106c03541a00cf05b0220090036), (124,0x6c03081820b4054829c1440a004c824811407102800a4042018), (127,0x3bc16c0b00538288140091046022004c010), (180,0x1f20f107403841840b805482881400990490228050018), (181,0x2d815204101b00a4042011), (222,0x8884001f20e807383841aa0c805c02d81600a905202600f007102800d8040008), (243,0x11807c83c416c0a904c015c09203801b00a0040011), (244,0xa003000fa07102080a4040019), (246,0x14006002d80fa07101b00a4040019), (281,0x4001e20eb074038419e0b0), (312,0x1e20ed05b02400aa04901b00c0040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x451038a818bc0036060f03908009c0bce05c5077682a3c0eb600ef01a9824441e4e061c8077c1c5c1dd50027800d8183c0e42060507df82c240bfe06010316821140cb6062f04ad800cc002a035f0280800140c360451038a8182c0c2a00030312803bc0c06027b03c5839e40c420337030c8304c0d8e065100a480a1c0c3a04a301a78009c04d208a9030b8065414710269830c818840c06060f0305818540e220925015b83bb4079e0bb1030b403be0036060f0390818bc0066035f0280811440e2a060b0302818040c2a00ef03c5815c40222033707768304c124900ef832581a1c0036060f0390817fc0c02060507df82c2412b60033000a81404000a061b022881c540c160a1d007781d2c10020269005582a3c0eb606eb065280a7e0dae030a8077c1a1c00060625030781c840cb605ff0300818141f7e0b0904ad800cc002a035f0280800140c360451038a81864029a00ef01438187410da03fd0251824440b8e04cb02da81d6c052f075707c340a1e0d5e062f074e403be0c3206af00a68192c0c0a0fbf0584818040bfe0a1d0094807540c1606150310806ac14720f3d060d837fc0c2e00ef030e8189c07fe0d2b025183d74114a04ca8134c013c0036060f0390817fc0c02060507df82c2412b60033000a80d7c0a02071503f4820040c2e062107cd806640c3a004500cdc128c142d001b832d817fc0c02060507df82c2412b60033000a80d7c0a020005030d811440e2a060b030a8029400460269000d8066c0d0e064b014382874009e016d0022816f40b720d9302618128c0c3a019300c88063c19aa06208143c192c0036060507df82c240bfe060103168211412b60033000a80d7c0a020005030d811440c16061503c5839e40ac209ef030c805b40c1a028180a683e520337060507df82c240bfe06010316821140e2a060b030a8180c04f6078b073c81884066e061900da81b1c0e2202b701e78066a0037069b0011802940c0a0fbf0584817fc0c02062d04228196c12b60033000a80d7c0a020005030d811440e2a060b030a8179c0d1205bb02f481aac02da001b0301809ec0f160621019b827bc1af602850363818340c3a0ba10100818640ca201ab049580e341aa20a57030b4006e0c9600b700ad8006a04f70603018080d6a04df064b005b8006a02db065b02ff818040c0a0fbf05848256c009e009f00b6409a6014a001501af800140c36045103128000c1afa05e7013480c041d46060300ad8014204d3035f031281c940a02071500018171406f600470011802940c0a0fbf0584817fc0c02062d0422818bc12b6001500028186c08a2060b030a8188402aa009900228075c148a01cb047d8187c037e05df031383724096e0e810609808d60736089e804cc000c0bce045102ee8064414aa061c8019c005406be050100028186c08a2060507df82c240bfe0601038581c1c0cbe06f7037a8211c0c1e009904ae81a1c0c960111050e8013c013e003302f38056c046a059d0052805b4105a062502ee829540c3a0051012ec06440c410235838380d7c006605c503ec814040e2a037b0375800140c36009900ad8179c002a05ff0300818141f7e0b09037b8211c0c96068704ae81c2c02220a1d012c8043c0432060b030a81adc0c6206f503078197c0e12045103038358c05e2062107ed83fdc08060625049481a6c0d560285012b806ac0362061903ef8185c03f20f4107998057619ce061e8019c00540bfe0601030283efc161206f70423802640c960005030d81a1c12ba070b038380444143a009f006b8013c0dea060f032f80d7c0a020451038a8000c0c4a069b00b68181c1aca0621001981f6406fa0be9065882a9a00670451028080d7c002a065f037a817fc0c02060507df82c240dee0847004c825740c960005030d81a1c0e160707008882874009e009f00018189402da060706b281c540902015d02438182c0c2a06b703188183c064e06f90178800cc05ca05c7065883f6c046a0c3902018330c098604c50125c1234198100338280818141f7e0b0902ff8180412ba064b034382874009e009f00b68181c05e2062106a7809a403aa0631030780dec0dd60c6d0019832b41fb6040306618130c098a0627024681cdc04e601bf065f8061e097602668019c18841a9e0033030e830e40806061f0661806ec0c4e093d01398061c1009023583038183c0d36009f0343818141f7e0b0902ff8180412ba05010656822441fb6022b8201824a202db060f034d802940046086b044881874125204050201801120223035f0280811440e2a056f02b28040e090202b303ec402660dea060f02ff818040c0a0fbf058481bdc108e060b030a81adc064e065f038481c1c0e16001501af81404000a061b022881c540c06016d03ec80dec060202f90174818840c0e0c6d04ad80294004601b503448040c0c2e0de301e78353c056e0a7b05db81b240c1a087501d3818741f6607db0426802641261010380aa817fc0c02060507df82c240dee0847037a8183c0c0e002300528256c0e12070b00fc8173c0332101d002e801140c32011101e583f3c1e4a010303128187401d2028507c582c6a036b0607073c822a40c32019b830b8066400b9016d830181bd40c1e05ff0300818141f7e0b09037b8211c064e070b000a81404000a061b022881c540b8a0003077d839e4090208a90312818840c3205c3030b806ac0d5e0a3901448194401c60d8b04bd836ac131a019b06fe8181a002b035f0280800140c360451038a818141f7e0b0902ff8182c0c020615000a8180c0f160303049380d6c0c320621001d8171400ce000304518181c0c4a061704bd805b4066e07b7032f81bdc0c1e084707e98396a032b00e305df405b60c0205ff030283efc161205010228818540c160015030181e2c06060005030d800ec0b8a08a3030b825ec0006062501af80d6c0c42006703038249c0c320715003c803fc06fa0117015c8194c0d9e084706048196c147200e3001a82efa022f0551036382a4201ff070f0386803fc090d) (ReplayFast.packedGroup 2 0x60f0390829941dda075b007780d4c06a206bb035f816540bc60499019b8189402ee0713019c8357c032b0733059f405de0066071501af81144066e007902e2814040eb605bf030e81c840bce0005030d8182c0c0a0601030a81d2c08f20925030c83bbc0e7a073f00d981834098a041d01008004c0bba0f030013c05dc02e1001b801980d7c0a02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61703e380da2054b060507df82c240bfe0601017b80bcc0c42060300aa80dbc0fb50269836f83bca02ef05c502f3818c40066035f0280811440e2a060507df82c240c02) (ReplayFast.packedGroup 0 0xace008a086b02ee8064c0c4a))))
def a16 : List (Nat × Nat) := [(10,0x7c83c41820b605480d8052021), (13,0x1f20f106082d815209801b00a4032005), (19,0x9783500e805c02c0154088014), (25,0x7c83c41820b6054829406c029), (76,0x3f41f20f105c02d815206102c80d8052019), (119,0x7903c417e0b605982a40e2029), (127,0x2000f107402f416c0b0053828814009104401c004c010), (129,0x10007c83c41d80e806082f01700b004881c0080011), (136,0xf907883b01820bc0548244052011), (139,0xce06082fc1520a70478228082029), (174,0x1f20f107403601700b603f01e00ac036), (182,0x11108003e41d00b805b02d00fa0360148080032005), (187,0x7c83c41820b6054826010a07101b00d0052007), (195,0x2fc0fe07c83dc1ae08003f81b80bc03e), (202,0x55407582d815c0a9053822810c036), (205,0x7c83541780b805a8290068015), (218,0x2000f107603a016c09804881c00c203801b00d4040005), (277,0x10007c83a01aa0b804c81f40ea035), (282,0x3d81dc0e8073835c14c087), (293,0x7f03e41ee0f507783581aa0b6), (302,0x1c00b602c815406c019), (308,0x3501680a104c02540aa035), (311,0x11007883a01840b8054829014409204501c40a00300100044010005), (317,0xf107403841820b805b02a406c010), (320,0x88013c09a02f0100044018008), (323,0x2aa033011407d02a814009a02400c8028010005), (331,0xf705f82d8166032), (335,0x70033414209e04c024011a020), (338,0x30416c0a104e82600e205502780e006c0350180080032008), (345,0x13408c03e41e20c205b02d01520a204c024811407102a80e006c035014809004001900a0044010004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e50139807540c4e079707a74006e0bfe0601030283efc1612095b000a80d7c0a020005030d811440e2a060b030a8006c108e0087000181894005a007f0055802940c1e01a5054781874007a075d013d80c040c3206af00a6806cc13ca0a99030b803b40f8e00b38203832f2007b00870280800140c360451038a81884007a0159003dc05240902006f83a581862007b035f02ff818040c0a0fbf05848006c108e002d0052806940c3a00870001818940c4201a90280802ac0e2a060f054781d6c0dd600330228802cc0e420eed0040801ec00fe0d5904ad80054000a061b030581854007a060304b180c2c03aa06e103cb832940c3e09250138834ec0c2d003d830e8000c0c4a01a900c881c840c62035f0280800140c360451038a818141f7e0b0902ff8182c0c02061503c5839e40d9e0337030c832940e8e092500ba80c440e7604c7030681e34094e001301e78185c01ea0e8705a48038402fa003d00b8400b6010e00030312817fc0c02060507df82c240036084704ad800cc002a035f0280800140c360451038a8182c0c2a002d00378180c04f6078b073c81884066e061900a481abc035601a5034d8067401ca062706ff809cc04be022d07f6806240c3d00e58310805240c16061507ae83d5407da03df01ff8187c098e0617062681cf4114a04af0072824941125022d831081864035606af047d83fbc04be061703f28295a033b019d010dc0a0c17ed01a587f58183a00df002d00438000c0c4a05ff030283efc1612001b06ac8180412b6001501af81404000a061b022881c540c16061503438003400de062100ab8050403aa004f00d2806740ed6081f07b98189c0c3e061907ae82bd40e96089704e5406960bfe0601030283efc1612095b02808021c00360d5900028186c001a001503438114400de062100ab80504009e01d5001680d7c04360a5702618185c034a03ed040f8187a0437062100438000c0c4a05ff030283efc1612001b06ac818c40066001501af81404000a061b022881c540c160601030a80f7c093a048d07aa8131402ea0627019b806fc0f8e03c5049e401be0bfe060507df82c2400360d5900028186c001a068700168021c0006062503008211c12b6001501af8140408a207150305818540eba03fd030c81abc0c9e014d00108013c027e025900378185c01ea0eaf0436820cc1b260f550261813140c1e03d10313812740e9a069b00bb812e403b30eb9030f405de0c36000d03128182c0c2a0925039a8121c08b60d4f0306804d400ea0c97013082c5a02eb0715030283efc1612060b0300818540e7a0925039a83344167d006f81fe80d7c0a020451038a81f1c070a03cd065e817441b25002d80438000c0c4a05ff030283efc1612001b06ac8180412b600150280800140c360451038a8182c0c2a061d00ba81a1c001a002d03ae818640d5e01b30327805340042004f0094839ac15ca090f030f8185c01da03f30037400b60bfe060507df82c2400360d5900028186c02ea000d034381874010e000303128180412b60033000a80d7c0a020451038a8182c0c2a062100ab806440352014100ea8013c1bfe0797047d81f6c008a0627030f80a240506060f001683d741292075b03908204406a6078101fa81c5c112e061706a48157c04e10175830e8021c0006062502ff818040c0a0fbf05848006c108e0d5904ad800cc002a035f0280800140c360451038a8182c0c2a0603013d81e2c1cf206cf031080cdc0c320c5d00c88052402ee060f0390805d4005a081104378226c1f1a048f024f83694113a027301e783ddc0c4d01758310805240c3a019100228075c02ea096f0466837fc0c3e062704a4812dc07ea04c7030b8129c1e6901778310805240c3a01910318817fc0c02060507df82c2412b6035f0305818540cb20029011681f6c1b4e01d700ba816f40b6e0a8f03ad823341bfe082501798187c0c4e0617069d830a2010f05ff0300818141f7e0b09000d8211c1ab20033000a80d7c08a201770052816ec010e07250312807640c3a00290159835ec04f6062080ecc021c0e4a06250355817fc0c0a0fbf05848006c1ab206010423805dc014a065903448179c12b60033000a80d7c000a061b022881c540c160615013581e2c0ade03370166809ec00f20621004180554050a021b00ec8085c148a01fd0178c187c0c4e02e581f68252204d700870392818940e1a067902ff818141f7e0b09000d835640c02084700bb816ec014a068904ad800cc002a035f0280800140c3604510305818540c06015b04b18027c02ba07c701ff8254403170929044840576000a061b030283efc1612060103448180c02b605ff04ad8258c043205e702288185c03f203db07998062c0bba015c8043c17fc0c0a0fbf05848006c1ab206010423805dc014a065902e281a240bce095b00198005406be050100028186c08a207150305818540fb2037b00438187404d600b700ad8258c04320085017281f1c0c2e01f901ed8062c0bba061f052a825240c4a0f33031340b960dd60689022881c540c160337003c8020c03f2061701ff80e14197a03a504c080c2c15360479019c840ba04d70087030e80d7c0b8a0501038a80dec0fb205ff030283efc1612001b06ac81804108e01770052819640d12095b001980054000a061b02288182c0c2a0603013d81e2c05e60621019b8055400f202cd0041809ac05ca05dd01f680ffc0c3e1015030b40b960b7e05e7031880d7c0a020005030d811440c16060503008185414aa04c50312817940e7a028506148267c0c4d02cd80fc8185c079e02c381ff80e141301008782e280d7c0fb20501038a80dec0dd605ff030283efc1612001b06ac81804108e017702dd802940cb2068904ad800cc002a0005030d811440c160615015280acc0c06027b03c581884066e015503ed8064400f201d700438369c0106062506c18083c0eda06188159c00a40b7600a5032c81a240bfe0601030283efc1612095b00028186c08a2060b030a802dc02b6096300278027c0565) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd6503108155c1f0201d502ce8000c0c4a060b030a81e7400660715022882a0c0b3e035f028081864005a01ab030e837fc01ca0626801ec18140c160615030081e74000a061b07df82c240bfe0603017c800ea005b001b06b2818840322059d0001818940c3201ab03578167c0bfe0601030283efc1612095b000a800140c36068702ab82f0c1b76) (ReplayFast.packedGroup 1 0xff0d77030f400b60c0a0fbf0584800540c0205ff04ad8006c0b32003d0343800140c36))))
def a17 : List (Nat × Nat) := [(13,0xf9078830416c0a904c00d8052019), (22,0x1f20f1066030416c0a902800d8052019), (30,0xf9078830416c0a904c810006c010), (55,0xf107682d8098036), (61,0x4001e20e806802d8160070030814409e036), (63,0x1fe0f907883a01700b604c81e00ac036), (89,0x7c83c41c20c906202a4110048), (114,0x8003fc1f20f107403801aa0b805b02c014e0a403e81e00e004f02680d8040008), (174,0x3e41e20c805c02d815209804801f40e203801b00a4040019), (186,0x8003dc1e40f1074039016c0a905382180e0036), (187,0x2f814e08003f01e40f107403981c80ce05b02c012007f03a01c00d805002300f006c0290088030010007), (197,0x26810007c83a01b00d505c02d00fa03c01c00d4052014), (206,0x3f01c007d03c81b00c205c02800d4040019), (210,0x7c83541820b805b021406c034), (236,0x4601ac0b604c01240700360100064022007), (269,0x3f01c007d03c81b00c205c02c014006a020), (353,0xf906a834019208804281c40d2029), (370,0x7f83e41e20e806b8354170078), (376,0x1f20f107403541700b603f01e00ac036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb09000081bdc108e001508148181c0dea060f00118182c0c2a06b7032f81c1c08a2035f03108018c007a050100028186c0e2a019905ff820b40c3a00a3004581ea40c1a0201000782e9c05ca061e8000c01ac08a2035f000a81884205206070031800f40a020005030d81c540c0a0fbf0584817fc0c160601030a8384c0f9209a1019981e2c108a061703018000401ea000d00cc824fc012e010f009f8323c17f60207031382e9c026a061f00e1812dc1cfa060d003b825641e06073b003dc0dd409d9006b822880d7c002a062108148181c00c6003d0280800140c360715030283efc161205ff0305818040c2a00030312801ec0c320081013980a0c0c4e006b0301827fc031207c904d080ccc01ca0845030b8187403320191807082faa031307150280811441eba0619000181894007a035f030283efc161205ff0305818040c2a070b032f81bdc0df20487042382264114a02870263812340c39006b803d8186400060625000a840a40c0e062101af81404000a061b022881c540c0a0fbf0584817fc0c160601030a81e2c065e07cb077a82b2c06e6070b037b8183c0ca208a9030b829b4147200e306d54018e0c16060503008185400c6006b056a8180a0103062100018189400f6061900d5800542052060701af814040e2a01890383802041d4e0e470301402060bfe0601030283efc1612062100018189400f6061900d5806240dee0847038581abc002a10290303800f40a0204510040822a40c2e019906c5402060bfe0601030283efc1612062100018189400f6061900d5806240dee08470305818540d6e0501038a811440e16048702408197c0d5e001508148181c007a035f00028186c0c0603d50040827fc0f8e028703ea81f2c0c3a06cd030680ffc195209e080c4c0054205206070310800f406be0005030d811440e2a060507df82c240bfe060b0300818541c2607c904d081e2c108a0617030180004001a01990031824fc020b01d5047d401ee00060625000a840a40c0e0621001e80d7c0a020005030d811440e2a060507df82c240bfe060103a5839e40fd2048703018185c00c609ff00cc801ec010207c90199821140e760b3f000682f6c127e06270053c075418c50081800a840a40c0e062100cc817fc0c02060507df82c240c0609ff0031818940cbe06f7037a8211c0c1e0023034d80204014e00fd811281eea010306f5030781be40dee0707000a840a40c0e062100cc8180c00c60d4f0312800f406be050100028186c08a2060b030a802040ce2068103458368c0c1a061d03d481df40efe06270246806fc098e093d007bc12cc11b10081800a840a40c0e062100cc817fc0c02060507df82c240c0609ff0031800f406be0005030d811440e2a060b030a83a2c1386061d00ea824f4148a01bf0178401ee002a10290303817fc0c02060507df82c240a020451073c8180c13fe0621003181c540fd2061703a58121c00060625001e80d7c0c160615013980a0c0c4e0f5d022e8119400ee060d037b81be40d0208a507458131c098a03df030e400f60a020005030d811440e2a003d03108056402aa007a801ec0d7c0a020005030d811440e2a027b00ad805340037075d030c40056000a061b000d8181c1aca0621000a8055c0292002d804381862002b001b0303835940c42001501af800140c360451030283efc161205ff0300800b40c4a00030023835f40bce068902e280be400fe0ff7001e8187412ba0e0a8019c07541f01002d800d8181c1aca062103028182c0c2a060103ce800cc0e2a04510541800540a020005030d83efc161205ff00168179c0bd6028302e3800f412ba068702b883e0403aa010f012c8281c0c3e03f9004081fa40c3208bb0551818741ea2060e8040c188405060a07030f818141f7e0b0902ff8180412ba061700fd8065c020a0c8f049e81dac01ee084500e18189c0d9607fc8016c006c0c0e00150280811440e2a060507df82c240bfe06010016807540102074b0043825740d0e0fdf0052c15bc1cf1008787df8182c0c0a0601030a8021a0103002d00ef807540036060706b2818840c0a060b030a818040f3a0033000a80d7c0a020005030d811441f7e0b0902ff81864014a00fd00b88180c007a02f904518185c12f6097f0040805f605120fee80b8c18141f7e0b0902ff8180412ba06870327836f41f2a000d0306827bc108900fd800d8181c1aca0621030c806ac0d5e0033000a80d7c08a2060507df82c240bfe060b0300818540d1205c50142800f4016e0bc28052c00b403aa001b0303835940c4206050305818540c02079d001981c5408a20a83000a80d7c0a020005030d83534098604c503a681cf4124a00a5034481714050a003d07e2802dc1fbd00a586a68130c0c3201ab03578097c0c16061500528187415720f5503078189c01db069b013981f92014b061900f0807540c0a0fbf0584817fc1836018d06ac8185c1152060303438275a005b045100028186c06be001b0303835940c42007f000a814040e2a060b030a824f41a9a002d030c834fc03560dff031383d541292061d03cb8187a005b001b030383efc0c160605030081854005a0087830180be41c69002d800d8181c1aca06210228800140c36035f003f80054127a0d4d03028182c0c2a060103ce800cc0e2a0a83003c814041f7e0b0902ff825740d0e002d014281aac016e076507c08187413b60ab9035b8211c0c1e0ca104f781b2c0d9a064b06cd818341f720b4b00fc8185a005b0687030283efc161205ff0300825740c2a0451028080d7c0036060706b2818841a9a04c3026281d340c16079d001981c541506073d0492800140c36007f000a8121c1cf207e906a783e040c2e013f00c68187413b60ab9024e81adc108e060f065081df40d96064b06cd8183401fa0a36800dc005406be050100028186c08a20715030283efc161205ff03008256c00360d6502ce816640b3e0621000181894007a068702ab83e0403aa007f00ab824f4005a019903f48185a00ff01bf00dd801fc0c4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7150305818540102078b02bc81f540f960aeb02ad828ac0c190081803581a3c000206f50307817fc0c02060507df82c240dee08470305818540d6e065f022880d7c002a062108148181c00c6003d00028186c1f020c550027804fc0102061703e383ecc0faa06cd01d280e9c07fe03c70072c18741e2606188040c01ac0d1e05ff0300818141f7e) (ReplayFast.packedGroup 1 0xc4c18340aee0a2a8040c01ac0d1e05ff0300818141f7e0b09000081bdc108e064b03838114406be00150310840a40c0e0063001e800140c36))))
def a18 : List (Nat × Nat) := [(0,0x7c83c41c00c105b02a4148036), (10,0x3e41e20c105b02a406c029), (13,0x10007883a01c20b605801c0098036), (22,0x3c41820b604c813006c010), (25,0x15502c2090045018409e0300100044014008), (30,0x3e41e20c105b02a40a2036), (49,0xe805c02d815206101b00a0042019), (53,0x7c83c41c00c105b02a40e0036), (61,0x8003fc1ec0ee06f03040fc03f), (63,0x3e41e20e805c02d8132078030817c09e036), (64,0x1fe0f907883801820b605480d8022008), (67,0x3c419a0c105b026406c010), (82,0x8003c41d00cd0548244052011), (83,0x11107001fc0fa06102c014009e020), (114,0x55406a033016c08a038818406c02400c8028010005), (118,0x2f80f907a83540fe07d03601840b8035), (123,0x2c20fe07c83dc1e608003f81b80bc03e), (126,0xb404c01f40f205801e00e006a0240100064028008), (130,0x88838010006102e016009e020), (184,0x2200e805c02d81520a4044014009e04d01b00a4040011), (190,0x1f20f1070033016c07d030816009204101c00d8052020), (196,0x3c417e0b605702440e205002780d80600260100044018008), (200,0x6402400b0055028013c09a0490100044010007)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6af05c5803140c3a062701fe83d7402ba00bf003a8079c0c3e042f025b83ac408ba04ec803ac189c0c3605ff030283efc1612062f06ac8003401ea06b503278180413fe013f032c8218c00ea008d06718237c006e0039021b8187c0ffe04b7069081ce409d9015d830680ddc1edd00c980028186c0bfe060507df82c240c5e0d59000681bdc000e061903278054c00020611003081a2c09fe0129006b811440e2a060b0300818540666093b019b802ac1d5e078b00648000c0c4a069905c58033c01d300d3030e8031407fa00cd87aa8189a019300010308802ac000a061b00a9801840bfe0601030283efc161209ff03458114402ba01f9031282ddc20f5000780008184400c2068b006b811440e2a060b0302818040c2a080101e480054003e0007037b81b540666093b005b80cdc0156015d02ec81af4007b0a7503124007e0f8e05cf03ea4001e1002001f02ff818040c0a0fbf05848211c0c9600d70000818440d160061000a827fc000e00e90154817fc0c02060507df82c24108e060b030a81adc000206110030800140c360451037a82d5c1f4600b7005580574048a0624800fc17fc0c02060507df82c24108e060b030a81adc000a061b00a9800040c2200610345817640b0a00e305ab831540c1d001580008184406b20367030783adc0d2e062500238033a000f05ff0300818141f7e0b0904238192c0c160615035b827fc08a207150003818741c320f9b0004c197c06650007831880f241002074b00008184400c20005030d811440e2a060b0302818040c2a03fd020d829ac1636070903e4824ec0156015d01248189200030451038a818141f7e0b0902ff8182c0c02061501af800540002027b006481f1c0f3a0617030380024003e0333038581c240cbe06f7037a8211c0c1e064b0003825b41c3200e3007481874190e06188003c0d7c002a04510305818540c0a0601038a8007c066606f7035b83a3c0bfe0fbf05848211c0002027b006481e740c0e0501038383a9c0df2065f037f81c2c0f8e061700048001c007a0005030d8258c1bae068f034581834069a000303ae81204090e07d90312818640882077d017b810fc050e0d39052d839cc0c39001f822880d7c0002027b0064818040c0a060b030a81f1c0c2e000903ce8181c007a050100028186c0e2a0fbf0584817fc0d860319042282c741a6e000d035e8033406220313000f819bc0d1e068b000181d740c4a017305028201c0f5e070f00d0c0d0c090d0173830c818141f7e0b0902ff81804108a060b030a804a419c60b8b001b800e40c3a061f06958390c15b1001f806680c4c0c0a0fbf0584817fc0c0200c903618211408a2035f0000809ec0c16061503e38185c0012079d030381404000a061b000f8338c02e6003703138187c085e0e70800fc033408a2035f0000809ec000a061b030283efc161205ff0300803240d860845000682c740c16061503e38185c0012079d03038001c007a0501038a8281412c6001f07508193c0f5e061901a1832da02e700cd018980c4408a2035f0000809ec000a061b030283efc161205ff0300803240d86084500068182c0c2a07c7030b803d41a6e000903ce8181c007a0501038a8043c027e0ce3001b800e40c3e03f300b980f94098a03e3026581d440342043104928323c026a01f307b5405ce0c0a060b030a818040192079d030383efc161205ff03618211408a2035f0000809ec019a031303e38185c00120005030d8338c006e061f0188814040e2a04b10492805cc090e01fd00d4405ce0c2a00cd01888182c0c0a0601006481e740c0e0fbf0584817fc0d860845022880d7c0002027b018981f1c0c2e000900028186c19c60037030f812c4124a025900b982c740d7206bd018c814040e2a045b019e81df40e2610730449834ac093e06790312812fc0942061d0307805bc00520825030c82004079203ad00e4806fe0d5601b7012b406a6000a045101af8000404f6061b030283efc161205ff0300803240d8608450006800f40c16061503e38185c01ea013f009b81e740c0e00cd01898002419c60037030f80fcc04b2010f010c80c44163a06bd018c814040e2a0cb70243818640d5a01c9008f8085c03e604c300d481874032601b3807083e620353060b030a83a8c034a0d2b04e5818940dfa0c2c8066c114406be0001013d800140c36060507df82c240bfe0601006481b0c108a000d0305818540f8e0617007a834dc0632000903ce8181c000e0015028081c540c1a00770340825640e7a073b065b81864143e013f0671800dc0072061f01f980f8c0ffe043103138032e040a08de8064c001c08a2035f0000809ec007a00150280800140c360715030283efc161205ff0305818040c2a032f03ea81f2c1dea0acb01b981c2c0e0e065f037b81834167e060f032581a0412b206cb0366801ac13820dd700278020417ca062705758032c019a00c906008324c03ce061d030f8067e096e019782178269a0103000f079b83dac192d006b851d8185a000f0001000a80d7c08a20715030283efc1612060b0300818540f16030103ea81f2c1dea0f1f059f40006002a035f022881c540c0a0fbf0584817fc0c160601030a840a40c0e0001038481bdc0d6e08470747801ac13fe029500038180c056e03cf030b401ae06be001502288182c0c2a06050300800040dee06b7074781bd40c1e05ff07df82c24108e06f9032f81c2400d61029030381884007a071500408180c15aa078b06f680ba405e60ef505d080f3c0c320f13030b819440c3a00e306d582e3403130c6f031240206000206f503078182c0c2a0605030081bdc0d6e006b022880d7c002a062108148181c00c6003d00028186c1f7e0b0902ff81a3c0102062700e4806fc03120f81062a8075403960a4503b28067c0332061f030e8185c072e07c706544062600d6068f02ff818040c0a0fbf0584800040dee0847032581c1c08a2035f000a81884205206070031800f40a020005030d81c540c16061503c5815e40faa07cb01bd8156c0311) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10308801840d1604ff0094811440e2a060b0302818040c2a06f7003a81f1c0202040701e680cc40c4a05cf02e882e2c1c1201d303c6818740e8a074703138023608ba0eba803ac001c0c32064f00028186c02a600010308801840d1604ff00948035c009e0451038a8182c0c2a00c901ac80d8c06ce001503078000c0d2e062500678034c13be) (ReplayFast.packedGroup 1 0x2e70b5703db83e6c0f8e061d07c48032606b2086c803ac001c0c32064f00028186c02a6))))
def a19 : List (Nat × Nat) := [(0,0x1f20f106082d8152036), (3,0x8883e41e20e106682d81520a602480d8032011), (4,0x3a01700b00548298050025), (10,0x2800f907882e416c0a903880d8060020), (15,0x7883a01920c205c02a414c0a204902280e2049), (30,0xe106803341880b604601f0098036), (53,0x7c83c41c20c605b0220090036), (58,0x8883e41e20e105b02a414c08502480d8032011), (64,0x4001e20ec07402c015c090028013c07c02f0130044018008), (70,0xff07c83c41de0ea07403901c20d806a8308144078), (100,0x8003e41d00e106a82d4152078), (101,0x14e06701fc0bc04f026811805e00e), (102,0x4001f20f107403601aa0c205c02d81600a203f01e00e0036), (116,0x28010007c83c41d00e106103001700b60580288102078038015008203c01c00d8060020), (174,0x4001fe0f107402d81600a603800fc06c02e), (185,0xa404442000f907883a01c20c205b02d41520a60510248114087028012408803600c8030010005), (196,0x1e20e607203541840c105b028813c09c04902280f8036), (203,0x7f83d81c20d706a831812c056), (207,0x7f83e41c20d706a831812c056), (208,0x10007883b01d00bf05802bc14e070), (217,0x2900c802c015409e04d0248044010007), (223,0x17c07e037410007d03a01c40aa03c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7db030e806140046002b06ac8211c1a7a06f70367818641136095100a484034071e019907b0406160c0a0fbf0584817fc0c020a4b00f38023e040e061e8010c00040c020605030a8182c000e060303c581edc0c1e009b004f8037c03ba0153032c818440d2e0cb10342800140c36045101b1833b40b3a059f038581c240dee0003003f81adc0c4a002101448309c029e008f030e4054e013600010308818040c0a061503058001c0c06078b03db832c4000a061b07df82c240bfe060706b2833b40c42070b038481bdc0d6e084700a98053c02aa015906dc4054e0002060f06b281884013e01dd010e80d8c0c06061100028186c08a2015302f380a4400fe01cb03b2835340c3a0ff7004781894030a0f33030f838f40c4d015380008183c1aca0621004f8037c03ba0363030881a5c196206010302818540c16060303c581a14000a061b02288000c0c4a002100dd801fc0c3e0b850656830e40c3900218000818440c420003031280a240c020605030a8182c0c06078b00028186c08a2071507df824f411e2076506a6806ac0362061d030c8023c1cf20e5505d080f2c1c6a0f2f01d78061409ea0d4f037480a740d8a0743030f8189c08d204b903ca4001e00020611004d81a14000e0005030d811440e2a060507df82c240bfe060b03008185412ba0153030381e741aca0363067681edc0c4206ff037b81be40c1e0157004f83e040d6e084700ee809b40ade057103258000c00fe0f95001081894127a060d05db80a241a9a0fab044780d2c0eca056303138353c08b6046103be8187404ce09cb025981e9a02a7060507df82c24013605ff0300825740002061103428001c000a061b022881c540c16061500558054c0f16055702b7815c40f6e060f032c808940c4204ff03ae808140c32070500a68193c1b7a0f9505db800340c1a088f06ac821140c4e062f07d88289419b9022582b78000c0c4a05570300818140c2a060b03c5800040c2200ab00028186c08a20fbf0584817fc0ada0157004f80a2403ba00d9052281f840c3e061d01038079c03320023001583fbc042f0d3d04234081e0c1606050300818540c2e03cf07724081609fe0f2a80a9c18141f7e0b09004d817fc0c02095d0000818440d0a000700028186c1f0201d303104026e000e00010308800140c360451038a83efc0c1606050300818540136033303ea81bdc0f1607c703ce81adc0c060617030381a2c00c200a180a9830ca013700010308811440c16060503008185406c60607004d8010c00ce0069030180d840c41009b81b18181c000e00010308800140c36060507df82c240bfe0601004d802840c06068b04ff83e020143009b00508036403ba0363030380d640c1e0367000081844000a061b022881c540c0a0fbf0584817fc0c160601030a81e2c1e32070b032f81bdc108e002300f38185c079e020501d1805cc1f8e0fb30804408160c0e04c1020380fd4036a061f0148807ee02aa0a4480f3c29b4144d009b80508037c01b20001030880d640c1e069701b18181c06ce000700028186c08a20715030283efc161205ff0305818040c2a0621027f8074c0f160f1901e881c2c0e12065f037b81be4090206b704238008c013601e703d580adc05ea06c90736801ac14da09f305a7801141496061d030c81034047a061f025282f2c083604c901f08112a03cf0607001180f4409fe060507df82c240bfe060b03008185413fe059100ad8192c105a058f052583e54081a04c9030f8183403bf04b105b04074e0002061100028186c0c0a0fbf0584817fc0c0206030345827fc13d60963030c8056c100100a181b18181c000e00010308800140c360451038a818141f7e0b0902ff8180401420621027f8074c0c06068b04ff827ac002a001a8050c00040c220359030781a5c06ce0363022881c540c0a0fbf0584817fc0c160601030a8079a000f00010308811440e2a060507df82c240bfe060b03008185403aa004f006b8001c0c4200a103038019c02c201df01ac80d9c0c1e069700f3c3d6c00060625050a81a2c0cfe0603030681e2c1e32070b038481bfc0dee06b704238405c053a01b500f0c11cc069501df83038019c0c0a0fbf0584817fc0c160601030a80ccc0faa06f7037a81e2c0f8e084703078180c0c2e00a300e4c0664105901618000818440c42006700028186c0d0a00ab004f828540c1e062501ac81d2400060047027b83f34013204990579823ea0143000703108035c000206110228818141f7e0b0902ff8182c0c02061503ce80d8c19da07b703ea81c240cbe06f703078211c013e006d003883f4c0c06092703fa818640c2e00e30328825ec10a9009f8308802840d0a09bf050a801d2000f04510305818140c02061500038181c0f3a0d65040b4001e01ae000103088182c0c0a0601030a8001c0c06078b01e881edc0c1e00a3004f8072403a601a9030e800a402c101d38300818140c2a060b03c5813fc00020611022881c540faa0331038583cac0d1a001480e4c17fc0c02060507df82c2414da061503058180c0f1603050750838340f560847030c8194c038700e30518406a600020611034280ff4014604ff022881c540c160615066e826fc0c4e00470312827a41d6e048103c683d740e8e008c804fc00040c2206010302818540c160007030181e2c0f6e060f005180f4409fe009f006b811440e2a06170203839bc00d20173034283374137e065903138011c0c4a09e9075b8309c1152078d07ae818740e8e045d045283ac202e706170300818140c2a060b030181e2c06620a33081d405860c22060f034b8027c01ae068504df824b400eb004703124001e09fe009f006b800040c220451038a8182c0c0a0601030a81a2c00c20007030b81f1c079a0fc303db8183c0d2e00cf00698011c018a06250313836341d6e0f5d066481e340e160747022e80cc4114a0659075880582000f05ff0300818141f7e0b0904ff813fc021e0005030d811440c16061500a98001c0c32064f003a81adc108e00e30518805cc0c1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ff0300818141f7e0b09042381bdc1ab200f503188046412b6002b04a8834f41136061901c78051c02120107001f801f410b50021804d817fc0c02060507df82c2402a6095b0000818440c2a060b00038180c0f1607b706588183c013e019906b28008203330119006c818040c0a061503058180c0f1600010308800140c36045107df82c240bfe) (ReplayFast.packedGroup 1 0xae0c2206970658818540c16060303c581a14000a061b022881c541ab20847036780adc176e002b04cb8292c009a0891011e8187c0c8a04a505268020a0057))))
def a20 : List (Nat × Nat) := [(3,0x7c83c416c0a905300d8040011), (16,0x7c83c416c0a9053018406c020), (21,0x5540a084d025011808003e41e20d806a83401800b605a02a4130092045012406c03501480900400190080028010004), (58,0x1e20b605482040f8036), (71,0xf1074035416c0910440158090036), (77,0x3e41e20b6054829806c028), (79,0x2800f106002d815206101b00d4052020), (80,0x57e088024010e04f02480c0040011), (169,0x7c83c416c0a905300d8040018), (176,0x2c014007c83c41c00b605480d8052019), (185,0x3a01b00d005b02c01520a602400d8050010), (194,0x4601e20e806a82d813009104401840700360100064028008), (204,0x2820f907882d815209803080e006c0350100064020008), (212,0x14007c83c41c20d506802d815203601a80a4040019), (225,0x111042013409203500c8030010005), (228,0x23009803081240700350100064022005), (233,0x2200f9078838416c0a904800d8040019), (239,0x8003e41ee0f107603a01c80d7068030815e0a2), (240,0x10107883441600af055029811c02e), (243,0x15502300980450184092038010006402800a), (253,0x16007002000e206102b813c040019), (258,0x3e41e20ec0740384122070), (259,0xf1074035c1aa0b60488220090036), (267,0x55406a83341520940450220014004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5b073b8077400c205a502c58066200c30021000083fe4009f076d030e4004600420007000081844000a061b030283efc161205ff030080c6c064200ab04ad800440c42006100aa8167400ce06190027818940132006d030b801a403ae01dd00228027c1f9a05950307801c60932034e8036c00140c36062100aa800040c22029102f38001c0642002102288173c03f20ed7078580abc0c3d0067803081674000a061b00088188402aa05ff0300818141f7e0b0904ad800040c2200ab000380c840042006703128026400da061700fc84074204201608036c001c0642001103108019c0c4a0099027b81d2c000a061b0030805540bfe0601030283efc1612095b0191801e40002061103428008408a20715030580f1c09120ae900348075400a6056f05d0401a6000a061b00088188400c2015500008184405220007019080084148a0e7f030f8189c07ea0e3c8033c00140c36001103108018402aa0001030880a4401560007019180c8400420451075b80774148a07e1030f8187407da0e3d031383eb40fa606168030c00440c4200010308802ac000e0323034280084000a061b02288000c0c4a0289050a8077400c2015700a780524027a0603030b81864136e0df5030e4018600c200010010818440d0a00110310802ac00060625050a80774051200070191800140c360451038a8182c0c0a0601030a829140fc2004f030f818740c32074b04698189c1f5a0ee5030b4018600020021030881a140022062100558000c0c4a0a15006b817fc0c02060507df82c2412b60005030d811440e2a0159002781864078e03cb07f98185a00b7074b073c8014e1fbe06028027c0084000206110342800440c4200ab050a80774051207e1030e8035c0bfe0601030283efc1612095b07be806ac0fee0ff88008c17fc0c02060507df82c2412b600010308802ac000e0321034280084000a061b022881c540c160615027f8359400a60011000181d740c4a0619034c8016c009e00d704e88034c019e00c5031383d7400c204b702578187c1a120e6b022083d540c390061827f8131408820407020681e340c2e073b00a380e5200b704ff022881c540022075d030c8001c06460079019080c6c00420005030d8182c03a603d1010281e340e220ae9015b8053402e1001186b2813fc0bfe0601030283efc1612095b000081844015600070191801e40642002100028186c08a2060b030a8179c00b6021d006c8035c03a6056f01e8800440192061d07358187c07e6094905628131409860627031281cf40962049f07998249416c20a9b00354016e0bce0053000380c840002061103428008408a201ed031281d24008e09bf0307828b4087a0ac48029c00040c2200ab000380c8c0642002100028186c08a2060b01ad8008c03a600d700308014c0bce015b00f68016c0c4a061707518101c00a201f08030c00840c16000701908114406b6002300e9804a401ae04ff00008184401560685038a81854079203cd030c8185c00b60003031281a6413a20ae5007481fba00b700d70042817fc0c02060507df82c2412b600010308802ac000e007903428008403da01f903128011c1c49005380108182c000e0321022880d6c004601d300878035c009e0d65027f817fc0c02060507df82c2412b600010308802ac0d0a0005030d81c540c2a000303ae818940c3209d100a68364c080e040d01fe8185c2022061c8011c13fc064600790228815bc07a2020503c681c4415d20d308010c001c0002061102288182c0c0a0601030a8008400c2006700348180c0c420361019080d6a004300070305818140c020615030380d8c00420f5900118188405fe0eca8011c00840c0e000103088182c0c0a0601030a801b400e2010d0301400860c0a060b030a818040c0e079d0003800040c22045107df82c240bfe031b003c805ac1aca060303108356c00e60dd3030c8008c12f600208011c3efc0c1606050300818540c2e040f070040086000a061b0310805240c06060701b1818140c160615030081e74000e0451038a83efc161205ff001082114163a00f50367835bc0fea02b9030e82edc034e00e100c682f740212061f042e80fe419d1002183108181c06c6060b0302818040c2a0b75064f8104c081e03f9001181872000f00010308800140c360715030283efc161205ff0305818040c2a009b0003805ac0c06078b06ad8249c0c32002103038359406c60ced031081c240dee007303fa80ae40d6e06170362825ec13ee02c08015c02d40c39002386c48187a0043009b0300818140c2a060b000081844000e016b030181e2c0f6e060f032c81a5c1ab60927030c81a14000a061b022883efc161205ff03098182412b6006700298016c0c4203d1075082a4c0f560bab04c9820c40d6e084700a581ab40ca6029b0306831141f6a002300718219410920dab009381984106a011b059d4001e00020611004d81a1408a20715030283efc161205ff0305818040c2a0007030181e2c0f6e060f065881a5c0cb2015304ad800840c4204ff01e883594002200d3006783374035200470313818740c4a0da700c183adc081a061f03ae82a5402ba04b7021782dbc05ea00bf0277806dc1241001186b28180c07a204ff02ff818040c0a0fbf05848256c0c1e06590000818440d2e0cb1030a8182c0f160451038a8036401be002b030b8101c07460903030c840340c3a0029067f8279c1cd60c2704488187c0c4a022f066381d24000604c9042282c741a6a04b1032281904070e077d0008400ae01b20d6502ff818040c0a0fbf05848256c0002061106588183c0056061d001fc064c0ec5002b806f803641aca060301e8813fc0bfe0601030283efc1612095b03078196400020611034b832c40c2a060b03c58001408a2071501fe800ac0c5a062f001182894108a004505258013411220619011e8187c059e04a503a5832dc17420f2f03698106c075e04c906a781cdc053a07ff0633400ae01be00db006c817fc0c02060507df82c2412b6060f032c800040055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfc3034680084000e045107df82c240bfe00670310813fc00d6040701e681cfc0d9a03a3042282c741f520b3f01c481b0419a607cb018981874002a0029006c8035c01be012f00268074c0c820dbd015b82ba400d30d3503a48189410d6067305244019e00020611000881c540c0206050305818540c2e07c704018183c0d2e0fc3001083efc0522) (ReplayFast.packedGroup 1 0x33c1f2c056e061d000a82ba401be012f0034401360c320011038a818040c0a060b030a8185c0f8e08030307800040c22))))
def a21 : List (Nat × Nat) := [(3,0x1f20f105b02a414c036), (8,0x3e41e20b605480d8052019), (16,0x1f20f105b02a406c021), (17,0x3e41e20e105b02a414e0a20500244052011), (21,0x1f20e006c83501900b604c82000c204f026812406c008), (31,0x11804c015409203801a8080032008), (38,0x3e41e20cc05b02a40e205002400d8032008), (39,0x5801c00d405b02000c205002680d8040019), (41,0x11008003c41d80e805b02c012005001b00c0040008), (45,0x11008003c41d00cd05b02c00e005001b00c0040008), (48,0x2c00f9078838016c0a904882000c2050026812006c019), (51,0x4001f20f107403841a80d006603241840b605a02c015e0a905382881240910460228110071028013408803801b00d40600280130080032010), (56,0x7e83e41780b805a8290128034)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1c7008f807cc07c604c3025882494139602af006481bf40c4a0c2d030740116032601908014c001c061e0b1d037b800140c36060507df82c240bfe06010422803d400220fa9018980c4414da0021022881c540c160615030181e2c0d9e008303e58036406b203670307806640c4204ff01e880adc176e0345042d812241b2a0039001b81d140c3e04b100dc801140052061d04a8834dc1c850097802680084000e00010308800140c360451038a818141f7e0b0902ff8182c0c02061503a58025c0c06078b01e58020c124e0ba100ee81ba40d8e0bb7068e8380c068a06270244813fc1f59009782ff818040c0a0fbf05848013414da0001030881a340042000700028186c0c160615004d81e2c0d86096304228025c027e00f50006802ac0c1a0b3f04ac808041e060f01005f81cf40e760e8d009a82314006e00b5827a8187c087604ec8055c026c000e06c3058e81ae40d7a0005030d818141f7e0b090300817fc009a0a6d0000818440d1a0021030a8182c0f160963006b8075400fa0d37042280c64063a0451038a80c4406260e8d001c800dc0c3e00ab030e80fb41a560e43039a81df4177a0679005a80f241b2d00b58308818841f5a0f5b03138407c129100ab830283efc161205ff03008001c013606c30422818540c16078b0000818440d1a00210026829b4000a061b018983a34006e061f018882c740d7a0963008780754063a079d003e81d2c08a207150760807cc041e0d470307802ac0c420fad03c98189c0c4a10730506402ae0e9604ff01e480fcc091204c30051c116c0f01009b83a5817fc0c02060507df82c24009a0a6d0000818440d1a001100108001c000a061b022881c540c16061500418077401ba00d704e180f2c0b0a055b02ac802641c06062703e580c3c1f5a0359058e8183c04fa0a8d06a3818720133060d01008003c010b078f07ca4020e0002061103468004400420451038a80054065e06f5030781a5c014600cf075b801d200fb05ff0300818141f7e0b090026829b400020611034680084000a061b038a8182c0c2a07c7008083f0c0afe062504b1801e601ae0eb68026c00440042000700028186c08a20715030283efc161205ff0305818040c2a061703e38200c0c1e004d01e381fe40c3a0067003481ad4070203a301d380fd400e7073f0036c39641a45006982ff818040c0a0fbf0584827fc0c160615030b81f1c0d6e0847036680c3c0cba064b01d38183403020f948033c18040c0a060b030a8185c0f8e07f9030e8183c000e0451038a8180c124e0b97048181b1c081e0b1d013482982009b00010308800440e2a060103028182c0c2a061703e38200c0c1e069707e1800841f7e0b0902ff81864009a09ff03018019c0c42029107ad8077400c10067830b817fc0c02060507df82c24009a09ff030180f3c0c320011038a8182c0c2a07c704018183c0002061107e181a34004200070228813fc00d60407039f81b3407460845058e82cfc0712063f03608334c00cd) (ReplayFast.packedGroup 3 0x8303c581b0c1d1a0845059f800e4006e0647002281cf40c3e0135030e80056087609a68006c025c0c3205ff0300818141f7e0b090026829b4000206110346800440042000700028186c08a2060b030a80c3c06260845058e803d40dee0029003e800341a6e0dbd042f8086401ae013f012c800e4006e001500418187c016e06bd0022818741a560e43005581df4013500ab80108000408a204ff0281813dc07720624804dc0014000e061b0187834dc0c3e0e43030a818040c0a060b022882c740dee00b7018881864013603d506ca4026e0c3e060507df82c240bfe0601000380c3c108a0005030d8003401ea03110356800040c22068d02288182c0c2a03f303ff8189c04fa01fd009a804dc159a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf80068001c0c1605ff030283efc1612060103068256415360005030d80804012e06190026829b4000206110346800840c2a007d03278003c1f2a0a2b006b804fc118a) (ReplayFast.packedGroup 0 0x4e0c5a00f5000980dcc026a0f03039e800541189))))
def a22 : List (Nat × Nat) := [(6,0xf907882d815e0a9038814006c019), (7,0xf907882d815207102800d8032011), (9,0x14e09703a01ae0d5067031816c0b005702a414e09604401b80ac050027812408203601780a004c007), (34,0x6402400aa050027813409202000c8044010007), (38,0xf907882d8152071028012006c019), (51,0xf9078833416c0b4054812006c010), (52,0x3a01a00b6054829c108055028013c09003601a8080032011), (54,0xaa80e606b03381920c7045021809e00a), (57,0xaa80d6067032418e0a7045021809e00a), (60,0x44418007d0388104070020), (65,0x14007c83c416c0a904401c406c019), (66,0x12e08802b80dc05002780c005e026010004401c008), (75,0xf9078833416c0a9038814006c019), (76,0x12e08802d815c071028013c06c0300130080022008), (81,0xf907a83c41de0e606102d415e0a2), (90,0x3fc1f20f607883b817c0b603f017c0ac036)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2111 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2111 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2111 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2111 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2111 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 47, outRef (320+i.val) < 2111 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 367) : outRef (i) < 2111 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 367 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 367 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 367 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 367 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 367 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 367 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 367 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 367 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 367 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 367 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 367 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 367 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 367 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 367 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 367 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 367 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 367 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 367 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 367 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 367 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 367 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 367 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 367 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 367 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 367 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 367 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 367 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 367 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 367 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 367 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 367 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 367 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 63, newAt (2048+i.val) < 367 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2111) : newAt (i) < 367 → wantedMask (newAt (i)) = get4 s23 (i) := by
  by_cases hp0_16 : i < 1024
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
      · by_cases hp28_30 : i < 1920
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9105
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9105 < 367 := by omega
    have rr := routeEq (i-9105) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9105+(i-9105) by omega]
    change Replay.Sat f (wantedMask (i-9105))
    rw [ne]
    exact good _
