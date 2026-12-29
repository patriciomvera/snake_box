import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x48c05c4d1651637f12d896a7b126c135cde26f02581f709b44d93799bc896374f11d1d2452829337f9bf45206121471840cc466033199e42ca6610af82ccc1e19f0d28c283662871d50a004fa3be06f838c7743b61d88e9874a1470a2050c28228204202040fe12f else 0x6783341960ca6ec8325bb1789bbfddd2ea880f43d2c5990487443aa1dd9dac345442a15934a825492a45506c1e3a41ce171e7373a1b070e84b8039aadfcc6a8fd32598d8c7e63733ba480ced7525c817551945d62edaca96537514760e3470891c1ed0f341e8919) else (if page < 3 then 0x86cbaba1bf0d83293890d0b0e07119a05c44df48364064b825a57519690b46e9e2d69661d265b374c5e71c023941f80fa1c36e18bab0d4068cdf06f4379c5c9791bc05d55d6eea112909504c625d1500a74538de16e883e4306e140c13848302e110c03825c1004d else 0x8f4bb023e97a8bcfde52f09777bb35d690aefde42ca1a50c485c43ec3e50ff0f543da2021ec87c88fa1fa1e914e3ea9f59f947e9870bf05f8b0dc8a69fb5f92fc686f1faa1bafc0889436e2447a43dc4498f78f6c3dbbd9e2217a43501db4f0476c75a1dadd5e780)) else (if page < 6 then (if page < 5 then 0xbcb5e3af0d75c87631e58eac71636c84e596bcd627c39d87b1f9623312a1c8c4e87330f25ccc4c872c7e257abbc5d1aebd774bae5dc2edd76d7b7bda5eb6f537a0bcade36f0b778bb3dd6d5f8b0757f3ff954cab57e9aa96482ab47e92ab63ecab090fbb0dd84ebe else 0xa780fe687f43d151d2067fb4378e4b5adae0d7b8e035c9afb1c38e5ca8a55cd7f8e24732548d8d8e8caa6f817bdbdd5e22ebd13c66a334999eccd8aa45419e2cf38a95ef2f737abbd15e5ef1f787baeb2c595ccac894c4b65ab12b99c327622b22195fdeeef717a1) else (if page < 7 then 0x52fd3f15735d8a7ca5992ec967a45522eb9748948424ce8aa935a2a24d2ba9453ae9a20eac3506aabd56cf5546d3759b2cda27923c8d212907485a4154a4ca868aaa39a1e8954493445512a874483185026a594642431224b945c81d08ff69ea3fb1fd51128843fc else 0xa86da99f48fa57d33f5aa0569d7943ca9e60f77b3ad9d1dd0ee7b4dda66d0ee2b71538ba8b76766e4b7fecef59169c3525a795986ccb65ab32d98b24d65d9fecf7ac433e6c1558367e58c6b0b606b205822c5f5675fcaff17f5550aee5532a26b22a7729494d2a54))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xb5d5af2ddb6b88ac562e2b558cb5cc572df76bbb7644e2aff134b5644deafd6e0b55db7ed556de883440aadf56eab6d5061a70be86742fe197553aab5a32dad527830413a0af04f828c14e11f538a9e54eaa6d539b69c046da36d07fa3fc1fe4ff1803402aa1d510 else 0x99e4cfa68163b98ecc6663931bb92dc9ae4973d96fcbbec6b6f0975cbbac692f0b77cbcac736f2b8fcbc6de3739963cb6a5b36e2b735b96dc92b891cc8de46724d927c94ac1d250929d84a43520290c57aabd95958d2c6ca3511d7b63476227d14189fd6362af58a) else (if page < 11 then 0x8de5c12289700b7a5baa0cb6cf7fadad1f6ef54b4c5a3ecff66c6e7d9359b563cb1758994de979ae9242eb2c6efaa11968c0d504a778e928fc272be44f427ab656b2bd9727b3658b2ed97a7833bc9ddd93eca3705b28594aca76489c14dfe7033979ccccd2663330 else 0x3af9d6ceb47583ab9d58eaa7543a99d38e9674439a1cb8e1067e2e11624b105872c31614b065822c09600afc55429513489a24d026793349984cb26513249904c4261930497c4b72570f9078e3c5ba54f4ae933c4ba2dd1266b322971dcf2595735b995c8240b709)) else (if page < 14 then (if page < 13 then 0xa8f546c8da46b234119c8c045f22891348864a521e90d086442b205ceae6b830397f8c0a4c630117f8bf9e40e8417cd3446122f65b40bd45e94cc4628c2299030717635cdae2d6e6b535a1ac6d5d6acace9534a984939e28f127863be9de8ef07653b19d88ec2760 else 0x7263929c90e477213901c6ae319c536f5b7929a6ddb6e1b6edad5efaf797b4bd65e9af45796bca5e3ad896c2b605ae2d696b2b565a9ad41696a3f51f28f5476a34519a8b9458a2b51528894408c2460a30117c8bd7d922ed1748b9ae2a32116e8b5459ceb26bcf3f) else (if page < 15 then 0x1afa38943ca13508a3a11ca0c245a22c47983c03ee9f6c7927b388b3278fde7bd1b402386b23580460bac2961490a402e43200dac016006ffd7f89a1cbe65ef25d92d495e2d51678b145861550a6851c276132f977cabe4df1cf887c03c31e12f077833c05deceea else (if page < 16 then 0xa010c1a9a54cfa63d31a8ad44ca25d1168874409f0515e88f43ca00cfad680b3f95f2cfa578f7291447ae438ee350da4adc4ce258f9b7de5832248f747a2036ee0887b6b1b56b9465aae4d66ea152b52c54ad2a7d2a829f245ccbe1b3b2f06c88e71af0d896288e3 else 0xb34dc7acd1717b515a7edf96a1b6c5be2ccf666b32d992c9557ab1fd8fac83620af1d36a9d964ca7557469cf5cfafe573abf75f8afbd7368235c3ae15706b81589a7bd3daa95549a7a529ac874d3a685482a3b58eac3d32ea35580abcd32aa3351fa8bd45a9c74e2))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x525208e1944df796cabdf7d21b41fa09107b5b20e64ee49254ab8589b018b11b1a5fae14bdb4adaf72c15846cd541d25d235f1851dfa8da46235a8d209a57feb86b9d5aced61716b58dcaad496a3b965ca6e4f5e0aef5a36e3567db895c46b6d66bae459aae5b5c7 else 0x636292de4832a657d6d098540f76937165751b065928a14cb20d4b41b0e3095602c6d2d01534214b023d12be1e99be52b12c2d489c625acf0912f826921c00092569abe89a7318d7d099ee83e0586a02e54caacee6a2896697c39599da24dd3623d75951fe337197) else (if page < 20 then 0x7a94e370017ffbfedff2fef7f6bfadfcefe57f1bf7dfbafdb7eabf45f9e6432cc8bebd301c8c4439592e632b2ac90212f543e7019063910db8fa96243a6a9ad521916c12d2c4e9674a871c7ea58c3a034cd4baa518662c0cac77f90f1c69cd6e31223e1bd95d10b7 else 0xadabf208df37d339a2d913e89b44a8b7d2068d75048cb466a3741920ca021010e03201700c606002f81980ce7ce3e59f2915e8ae3469eb4f586ee01100e81df1dd8f7c78a3c11e76453251926c92648b029812c085be29b54d89786ceb6a9b52da88dd46ee21710d)) else (if page < 23 then (if page < 22 then 0x319d98c8c29521aba295776bc6600b0de944c7a646c284d6a5df6fc0d0e7c2d1fa5bd2bd90121924d5fed153058a154d366b039258c30c613f5f385dc30a84aa3860b2131a0534cadc42d97115b9a5824fdfc6a94aafae292c8a55ad9c30270112e31e0f84bb2c66 else 0x5d88285a46d2947950aeb2847d2391b1415007109faa3da844695d684acd881be5bd867813036b97b1c1c3f484591c1265e84f4056f34c0a421966545142344f414af1fd8ff6f495c48092b4c8d05d5a1e1f4eaf56a23d1dfd87008ee22a0a3f55a0ec217e5c93b5) else (if page < 24 then 0xa144c7e17b0c60bf48ec1587061c009cd0ac7c6a34254cdad43a3664de67133030fe229901109c4ae426a16695ba4b4fd2bec96cadf98ed4c658f13b56a1b451086fc90829ae8f70f387d57da3700e33152c84f7fad8ca7e20efcbb25d362340cc556dab868186ec else (if page < 25 then 0x446a93da7c1ef11c8e884deaac57729855e2af097e4c1cdaa05b2f009e1e7cb9f8a41564f8468c10a513e0506c19d041855440d612983317ee5259c3aa8d5665d89c5d7d689c1a9a4f4bce5eb2f4057cde9084eeb77682f2622f2e0abb03849ec4b797c8a6965803 else 0xb8058028013007928894200c0180b1c0860f2078a229ea233c1e44deca0d3af9d8aecc61a6e62cfcd38402d3746e47958e46b37cdbcca186d3b6a3cd55941193189c6b502c24e2b34c343b4d2e2b294663bebb08213014cf92d452493bd5e931a40aa560caca79)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xa36171de2694f4a715701caae007d138629eeee2ddd33440405006e42e97c2bd29a2af9a2d8eb14aa0fb12aa283176884e4da95197ec9786e54b303a42ae172eb037548023fc28c900cf09281497a8a8b585aa2d11680b3c59c2cd1660b0c00e2c2007004003a01b else 0xa268872866f87056bc141f8054856c102876c24608aa052b536d5ebb695b1ed928a593b10804ee70b0c165f055658001049f0e5179e85fd0bc0e21092f82160bd9601a90c734c02a82af1518826d2712536be85057cd07ad9c21c25f64b9dd9802a97dce749f250f) else (if page < 29 then 0xa6dcc49ed484d7b5c1197b07a9759bc72c8ed4f3d02c5d7b840d47b2c1085873d20a994c6948e92dc0518ad08f07dd149ca4cc4147980a5ef606c7961469604cc105280bd5c523f52016d1f380316e03359e4c7c96d2002008421d8dac5f00f81aa0450958fae00d else 0x21140f62ff42d01fb58901aa7784f015695209502917008b0f8b2df91d5966e15a64a0d254e72c58f48f51464792182bd892222e82b53542a7094433a3ec9c820472483c17c42f2180011e4227469534d3c4324526f4cd669720ab10c0715fca2102c552b843d2fe)) else (if page < 32 then (if page < 31 then 0x90857bc31e7c82f398e12ae7fd06f2002b20f853a0973d05682e01a8e58c725c648028318853138b417ceb247c149e252e494457208cf9481e485aae8b001804af010011264cb97a4c95c16c641f68bcc9642a973a62be60234e537ee1a7dc14be49c7cf8a7c8a95 else 0xcd662af319969c11662b09984ac84e12337b96ac12e2b315b91cc41e4b32d6d18854c5c22de35c2e8ad6d57a4aa11b4751582ffa7fdbe0883a0918dfbff27be3f2ac148399ec9658a3a921e4f1c69bc1cecb9a41c8e10018ba0b557c811548f0195044179150ca70) else (if page < 33 then 0xc9166573278a2ca1636f1fb8f5c4865671b581dc24e6131af97bc6f665b289943c78e61b10d879c68e33739794dc9865bb1ff8aac65627b13f8a0ccc665f2718b0ccde6af13b9d3ceae7533a39d8cebe75b3919c5c64e6672fd8f3c38e1d712f87ac79643b375866 else (if page < 34 then 0xc69e3231a98d5c09e2532658ddc12615f19d8cfcaae13f2a5893cabe3db2a9860c4561cb0558a7c0e62271f38f0c17622f16785bc16634b0d7827c54660f029816c0ae1fb05797ccdde60705b888c7e62d73418facd6e3972b197dc47e2331c391ec4764db36796d else 0x19d9))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x9606a04f03a01707b06525704c0450c40370090ce00e0cf0f80f61ff01303d0391e00860000082094ff0d836909f5001be20b0b803b2d05a00fc12a1f705d1610b90480dd01f20e0ee0fb0973bd4a64c20850920550be03807210207186e006 else (if page < 2 then 0x1fa30640813b12507900d29a06908e27602007802a0400dc2cf1950a92ca4770cb2de2af1c35780a50ab01915f2070b24cd0110c21830f94f48730b009402502107d4e70d52580cd09a10408b03127f0a002f00a0e40100a662005a0290c90ad else 0x5fe47230e0152b62cd1272bf05f8771b52dc2db0602bd0cc59502338004408a13a05c0c02c629506409821b10e13e08c29d0fd5902da2d81060881311ec1ee0140590240180e72a22df0ca00704908702c0aa19262202e1c80d62d116d08401e)) else (if page < 5 then (if page < 4 then 0x34323f17f0f70de1f405e47e0d30801382362485020a372312d2d40b714708d1870df00500f00104637109507e0275a10e212b0261494cc5531b00bf29004756804d2c122a0ff0d90035550731392e604113603316a20d01228a5a312c0e504e else 0x4a27c0d217d1a80f515b0d434a09002d4f612604322687a66305124218425b05006306f07c0d105607719a0d70930161a251111b0bc57a57b0220342400af05b0670da1242ad2a70bb1d41940762440620db32c27542c23103634c1130a70a1) else (if page < 6 then 0x23b27e1c62451c413500b1812541802d319106801c2591b303219327021e2e216306c1117a60f211406b0b410f0ba01a1886131411670fa1cd47525c31d18217c0b608207520207f00223047f4c41e910c47d0f321313f6d51ef0300a2028718 else 0x2860543495840352711cb06610a77804253a61608f10b19946a14b17e0a822229103f09b04b3bc73b3ea1371eb73d0c514a0b128140705300410d0ac05200c02b64329f)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xcb6b457ad0e0f054051a4135118645bc994324a1a6a8ac11c8854170b74ac9357464aa7408a035b72d6d80c6921dc81789516314bc46738c4f383bc920662646801d18767d3dcc27 else 0xa8388a9271d6b4f47392432a5ad6681005ad946b75b69b20f8ef738a69472a594c2b5ab25bbe42ca98a90d29add6c940fabc46125d2a1eb01a837ca4fd18136b3946cac996899471) else (if page < 3 then 0x6c01b5b1c87d84281d76d535b63d698316588b6b4818532224db9980914cbad78d0a004a10eb75badca93f5aa4068fdc657908235b36cf9d9d6a026aaf5a99458a01281d6d4f5af6 else 0x68eb53c190756cb62f7e0ba75ada459b5badd683f5badd6eb75bad48eb58247d6b7f5bad74bec247084c4da02391210a5387bcf64dad180c8a0b03523883add6eb71a35d69775aa8)) else (if page < 6 then (if page < 5 then 0xa32875bad3e2a998f5c8326f5add6eb531add6eb5dec26f0635bad5ccccf712d6eb75badd6eb75bad8eeb75badd6eb75b65816b6d1adb128b0d4acf6935badd6a6b5a4ed680f5bad else 0x7ee6a7955d6eb75badd6eb75badd6eb75badd6eb505add6b1f5badae6b75badb56b42bad316b75bad9ceb75badd6eb75badd6eb75badd6eb75badcde31b9ad766b75badd6eb6bbad) else (if page < 7 then 0xd687f5badd6eb75badd6eb56badb86b75ad9d6eb75badd6eb75b3bd6eb75badd6c7f5badd6eb75badd6c8f3badd6eb4dd0db7222e9add6eb75badd6eb75b5f756b75b2c2e55af176 else 0x16eb75badd69ff5bad0beb75afad6eb75bada225b5a97c7eb697add6eb75badd6eb75a29d6eb75badd6eb75badd6eb75b0ed6eb75badd6eb6b5add36b75a85d6df75b7b33eb75bad))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x7f6b75badbfeb75badd6bd35badd6eb60b4ed6eb75badd6b4b5badd6cc75badd6e635badd6db35bad51eb75badd6eb75bada3eb75badd68418dad0f6b44bad30eb75badd6d475bad else 0x25dfb5b3ed6eb75badd69d60fadd6eb74f6dd6eb75badd6eb75badd6eb75badd6eb75badd6eb75b5895eb6e2511c6b75b77d6eb75badd6eb75badd6eb75af3d6eb6f90bd6cb75b17) else (if page < 11 then 0x5c6b563add6eb75badd6aef5badd6eb75bad346b623add6eb75bad886b75badd6a435badc06b53fadd69e35badd6eb54dadd6eb72ed7d6eb75badd6b135badd6eb35badd6eb715ad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6b2f5badd6daf5bad479a75ab459a735a9bd6eb75aeebaeb5061b37eb575add69b35badd6a9f5badd6eb5a7ad)) else (if page < 14 then (if page < 13 then 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75b08d6eb75badd6eb75badd6eb75badd6eb6afadd6eb75badd6eb75badd6eb75badd6af75badd6eb75badd69fb5badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb5c9add6eb75badd6eb445add6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75b03d6cdf55add6eb75bad7feb75bad) else (if page < 15 then 0xd6eb41993d6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75aad else (if page < 16 then 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6e475badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75b06d6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75a7dc4eb75badd6eb75bad))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa6be293add6eb75bad35eb6b3add6afb5badd6eb75badd6e735badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd682f5badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad) else (if page < 20 then 0x126b75badd6eb75badd6cd35a5ad6eb75badd6eb75badd6eb75bad29eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb4bedbd6eb75badd6eb75b4cd682b5bad else 0xd6eb75badd6e875badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb63dadd6eb75badd6eb75badd6eb75badd6bcb5a20)) else (if page < 23 then (if page < 22 then 0xd6eb75bad8d46f5a66d6eb75badd6eb75badd6eb75badd6eb75ad5d6eb75badd6eb75badd6eb75badd6eb75badd6eb59dad6d6b75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad61eb5c01ad6eb75badd6eb75badd6eb55fadd6eb75a9dd6eb75badd6eb75badd6eb75ba9d6eb75bad) else (if page < 24 then 0xd6aff5badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else (if page < 25 then 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6a1f5a44d6eb75badd6eb75badd6e835badaf6b75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad97eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badc0eb75bad)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb68badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad) else (if page < 29 then 0xd6eb71dadc96b75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad786b75badd6eb75badd6eb75b40d6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75ba3d6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad)) else (if page < 32 then (if page < 31 then 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6d9f5badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad) else (if page < 33 then 0xd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else (if page < 34 then 0xd6eb75badd6cc35bad5b6b75bad2ceb75badd68075badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75badd6eb75bad else 0x1ad))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6701b80bc04fb80bc04e0079002800c00400108078038018c2041010804708104042019c202100c804608084032011c204101080770808403a0118202100e80470808403a0198202100e8066100e80640238408202100fe1010807c0230404201f008e1010807c0330404201f00cc201f00c8046321118c016007002000c80580280089902c80e40333205900c802664072019004cc81640420199901c80840333202100c8026640b201900acc806402a00999010806402b3205900c805e6404201900bcc825c0320179702b80dc02f5c06e017003d701b806402fb806402e007d4032015002ea01d00c805620050018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c0040011006002244042011004c8808402200f91008803c0130804401e00991047804401f0e047013803c010007802800d0e047013805c01e007802800d1e04f008803e3c05e011007cf017804401f3c03e011007de01f008803e3c02200f003cf008803c00f7804401e007f804401e007920190088026480640120059201100480172011004801648044012007,0xd1f0cf10cc40c600c320c040bd60ba80b7a0b4c0b1e0af00ac20a950a670a390a0b09dd09af0982096c090808d908aa087b084c081d07ee07bf079007610732070306d406a506770649061c05ef05c2055e04fa04960432040303d403a50378034902e502810252022301f501c7019a016b013d011000e400b60088005a002e0000) else (0xca04d022801714092045002e5024811400b54092045002e281340920459a049022801728134092045a084de82135a084be82111a0020008203e01e00e0060020c104081040438208102080c70410204101ce08104072021c102080f40438204101f80870417e04101fdf81fc07e037bf01f80dc05ffc07e037017df81fc07e03bfc076037017df810407e02ffe04101f80be080fc06e02f8203f01d80dfc8104072019f203901a8067c81040720358203901a8067c80e406e019f204101c80de080e406e019f203901b80d7901b80d40330407203701acd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b4d816c07601f00dc06402600b7701f80dc02fdc06e033013f701c80dc02f35088f903a80e406b3405a00f007003501900900293405a01d007803801a80c80493405a01d007803501900900293405a01d007803801a8090029cc06e035019f603701a80ce5e1119702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf03780bc04ff80bc05600fbc056027007c9814c06601b00a004e0220035380dc05e027,0xe240df60dc70d990d6b0d3c0d0e0ce00cca0cb40c9e0c880c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4f0a2009f309c409960968093a090c08de08b008820854082607f807ca079d076f070b06a7064305df057b051704e904bb048d0477044903e50381031d02b9028b025e024801e40180011c00ed00c00093002f0000)) else (if page < 3 then (0x7903081640af840b2057024ff03b817c0af840be05902bd581ac07602f01600ae05200b6b81dc0ae047d702f815c02fae07702f815f5c0be057023df02b811c02fdc0be057023ea81d40aa045d502e81640aba605b02b814f440e2051008e88144092011d10388144093c40a2049008e10288124023c40c2051024f102881340234409a049008f10288134093c40a204f008f1028813c0934f0a4d3819c06e02f014009e04a02353819c06e02f014009e0460076f02f813c01f7c09e047007ef02f813c08f7c09e04b023d342234c06601b00b805002681280194c06601b00b805002681100199a05d02681173409a04b022dd026812c08b4a06501a80b404e0258108015490a0d2426b49088f90348164093c40d2051024d20190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c01400920440046902c8124013a4092045004d90248114013a40b2049022d9024811c08b4606301980ac04e023810800d8e049023801f1c0ce049023e7024811c00f8e057024811eb812408e007ce057024811e7812408e007ce04f024811eb813c092047a203100c80540260114084004,0xd9f0d710d430d150ce70c830c540c250bf60bc70b990b6b0b3c0b0d0ade0aaf0a800a510a2309f509c70999096b093d090f08e108cb0867080307d507a70779074b073506d1066d063e060f05e1057d05670551053b050d04df047b041703b3034f032102f302c502970269020501d601a70179014a011c00ee00c0009200640000) else (0xf20710348197881a40ce049f2071034819ec214db08526c2141b084d6c212fb08466c2111b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10308164043c20810308167840c205d010f081840ba059c205d02c8087840c205f010f081840be059c205f02c8087840c205f02ee102f8174043840be05d02cf0837c0c205faf03780c005f02d015809c01eaf03780fc05f02d015809c01edf03f817c09ffc0be04f00fef81fc0be057fe05f02b813ff817c0b604ffe05f02d815f7c0fe06102fff030817c03fbe06102f813ff81840be04fdf030817c0af840be05700fff030817c0af840be057027ff030817c0b7840be05b02bc081f40c205dae03700c005d02d015009801cfa05d0268077740fa06102efd030817403bba06102e81370817409a01dfa06102e8137e81840ba05bac852eb00d803c01800b205602a0063c8164092019f206102c806708164092019f206102c8126c815c092019f205902b8127081640ae019,0xcec0cbe0c900c620c4c0c360c200c0a0bf40bde0bc80b640b000a9c0a3809d409700941091208e308b408860857082807fa07cb079d076f074006dc06780649061b05ec05be059005620533050504d604a80479044b041d03ef03c103930364030002d202a302750246021801ea01bc01a60142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xbc8506f2137bc84d6f2111bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81d40d3f207903b81d6ec0f603f01dc0e406602b00dbdc0fe07701bfb81fc0ee057fe07702b80dfdc0fe077033ff03b819c06ffc0ee07301bff03b81cc0afee07903b80dfdc0f207702bf903b815c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067fe07903b81cfd40fa07501afd03a815406bf40ea06501afa81e40ea035f207503280d7e81e40ea035fa07503980d7c81d40e6035b88586e2157b8853ee214db88526e2141b884dee2135b884bee2119b88446e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3881bc0d2051fe06f02780bfbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027f1037819c05ffc0e206f033f103781ac05ffc0e206f035f481e40d2049f20710348127881a40ca049,0xc0c0bf60be00bca0bb40b500aec0a880a2409c00991096208fe08cf08a008720843081507e707b9078a075b072d06fe06d006a206740646061705e905bb058c055e0530050204d404be04a80492047c04660450043a0424040e03f803e2037e031a02b60288025a022b01fc01ce019f01710143011500e700b9008b005c002e0000) else (0xaf04f824411f2208f043803f3c12208f043cf824411e087a904c8224013520990488226a4132089042d482641120878082040e2061810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20618103e81e40e30104081fc0e30207f0388106040fe071030c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa071bf85f6fe171bf8586fe135bf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc0fe07702fff03b81bc0bffc0f605f01fff03d81bc07ffc0f607702fdf42e37d0b0df429b7d0a4df42837d09bdf426b7d088df01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d03a81b40bbfa07d03d8177f40fa07b03afd03d81d40bbf607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2149,0xbd00ba10b720b430b140ae50ab60a870a580a2809f909ca099b096c093d090e08df08b008810851082207f307c4079507660737070806f206dc06c606b0069a063605d2056e050a04a604770449041b03ed03bf03a90393037d03670351033b0325030f02ab024701e301b501860157012900fa00cc009e00700042002c00160000)) else (if page < 7 then (0x1dc0be05802bc15408e0177782fc15e08faf053823c05fde0bf057829efc15e0a7047dc02c01520a60520220051d00b805802a414c0a40147402e01600a90520220051d20a90528227a41520a7044f482a414e0a5a90538294113cc0b6057029c14408601354829c10e027e7054829c10f6e0a9053809edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053e08284132021e10608284133820a104c82470414209d04ce0828413e099dc05e028013a0940460073601700a004c8258128088d805c028013209604a00636017009904b0250110018d805c028013209404400628413208900ccc8254112019d904c82541134209904a822684132097044cc825c12a089a104c825c12bac0b604f025c12408600b6b826412e017d705b826412f32097043805f5c132097043db826412e0879f04c825c02fae09f04c825edc13e09904bcf826412e087d504c825402baa09904a82175413a09904ae802c01400910470230111600a004882381180880086802c01400910460220021a209104780464411e08d008e702b813c08f045021801d9e0af047803f3c15e09f047e7823c10e00faf047821c01f9e0af047821f3c13e08f043d7824411e00f,0xe090db30d840d550d260cf70ca10c4b0bf50bc60b970b680b390ae30ab40a850a560a2709f809c9099a096b093c090d08de08af0880082a07d4077e072806d206a306740645061605e705b805890533050404d504a604770448041903ea03bb038c035d032e02ff02a9025301fd01ce019f0149011a00eb00bc008d005e002f0000) else (0x68833c19a091e1068833c19bbc0d0067832818c08e02777034019e0ca063023809ddc0de067832818c08e0276f834419e04fdf068833c11fde0d1067832fb01a00cd065031011804cec06e03341940c40460133b01b80d0066831011804cd1066831409bda0d10668317b419a0cb062f5833c19604bdb067832c097d60db066832f6c19e0cd065ef835c19e0c7d7063821c08f9e0c7043811f5c19e0c7023eb833c18e087dd06a833418bc80cc06403141840840226a833418a045e506a833418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f01700b00500102020c105e8286020c105f81070417e0a1020c041820bf050e082fc17a04180830417e0bdc105f82f4143fe0c105f80ff0417e09f01fff830417e09fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82df041720a904cfb02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0bf05b825fdc17e0b7053df82dc14e097f205d02d81680b3051024bc816c0b40598288124032ee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02e,0xed30ea40e750e1f0dc90d730d440d150ce60c900c3a0be40bb50b860b570b280af90aca0a9b0a6c0a3d0a0e09df09b00981092b08fc08cd0876082007c907720742071206e306b306840654062505f605c705980569053a050b04dc04ad047e044f042003f103c20393033d02e7029102620233020401ae0158010200ac00560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1fe0df06b833ffc1be0db067ff837c1b60d7df06d835c19fc20df067817f841be0cf04ff0837c1ae05fe106f835c13fc20df06b833f841be0db02fff83841be0dbe106f836c19fc20df06d835ff41ba0d502efe83741aa09ddd06a83340bbfa0dd06a8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41ba0db06aee836c1aa0cde106e836c1abf40de06e036c1a40ca02d6c8354132059f906c8354133c20d906a8267641ae0d504cfb03781b00d7069031812dec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b835c18e097f706f835c12fee0d7069831fdc1be0d7069fa03701b00d50690310129e80dc06c03541a40c402a6e03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d504a8157d41aa0c504afa83741aa095f506a834c12baa0d30628257741aa0d304afa83741aa0d3f206d03581a60c2049014bcc1ae0d5069ed835c1aa0d3f0070034419c0cc0640143c01a20ce0660320120050f0070034419c0c80480143c01c00d10660320120050e106882440a3c20d10668147841a20cd048f0834419e091,0xea50e760e470e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b860b570b280af90aca0a9b0a6c0a3d09e709b80989095a092b08d5087f082907d3077d072706f806c9069a066b061505bf0569051304bd0467041103e203b303840355032602f702c802720243021401be0168011200bc008d005e002f0000) else (0x7d83ac17607bff07d836c0f7fe0fb07581ee000f907b03d01d00d805c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41ea0e98083e41ee0e9f907b83d41d30107c83dc1ebfc0f707903981ac0b603b7f83dc1ae077ff07b835c16ffe0f7073835fe41ee0b703bfc83dc1ae077f907b835c16ff20f707381dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e6077f907b83cc1affe0f907b83cff01f00f50790390168074fd07a83540ebf20f506a81d7e41ea0e506afe83e41ea0d5fd07a83cc1abf20f50798357e81ec0f40798348164072fe07803bc1d40e606701bbf81e00ef075039815c06ef007783a81cc0ce05701bbbc19e0af037ff83bc15e06fff077833c0dffe0ef06782bfbc1d60cf037ff83bc1d606fff07783ac15ff40ee07603ac1940aa0357c03c01d20e607203200d1f20e905481a7e41d20e5054fc83a41ce0a98003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03601400608003841b80d806802800c1c20dd0688186020e106e8347841be0d1030f0037c1b40d606702780bdfc0e006f836819c09e02f7f037c1b40d606702780bdfe0df06b827f7c1ae0cf02fef835c19e09f,0xed70ea80e790e4a0df30d9c0d460cef0c980c680c380c090bd90b830b540b250af60ac70a980a690a3a0a0b09dc09ad097e094f092008f108c2086c083d080e07df07b00781075206fc06a6065005fa05cb059c056d053e050f04e004b1045b040503d603a70378032102cb0274021d01ee01be018f013900e3008d005e002f0000)) else (if page < 11 then (0x7840c1df06f77c0bddd06e7641b1d706b7540a9d30697440a1cf06773c09dcd02672c195c906471c18dc5062714089bf05f6fc07db905c6dc16db505a6bc05da901469c14da70136841419900c65c12d9700b6540299104863c11d8f007624111890044001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e3071037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07c03c01c00808083841820818083e41c20c18083f41c20c18083f41f20c18083fc1820818083fc1c20c18083fc1f20c18083fc1fa0c18003fc1f40f607703780fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83dc1be0bfff07b83bc17ffe0f7077837ffc1f60df05fff83ec1de0bfff07d83dc17f0007e83e81e80ec06e02f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f2020fd06e81f6020fd07681f7f81f80fb07903a817407afe07e03ec1d40da05d01ebf81f60f2075036817407a,0xbc30bad0b970b810b6b0b550b3f0b290b130afd0ae70ad10abb0aa50a8f0a790a630a4d0a370a210a0b09f509df09c909b3099d09870971095b0945092f0919090308ed08d708c108ab06b3065c062c05fc05cc059c056c053c050c04dc0485042e03d703a80379034a031b02ec02bd0266020f01b901620132010200ac00560000) else (0x3dc18209903b8104033c20c104c8184082019df06082640be04100ceb830413205702080675418209902a8104033a60c104c814c082019d106082640a204100ce7830413204f02080673418209902681040338a0c104c8114082019e105f82640c203f00ce082dc13204101b80670416609902080cc033820af04c810405e019c1053826408202700cf0830412e061020805f841aa0910308154023fe0c104881fc082011fd06082440fa041008fd830412207b0208047e418209103c8104023ee0c104881dc082011ef06082440de041008f0830412206102080477c18209102f8104023ba0c10488174082011d506082440aa041008e082bc12204101780470414e091020809c023f609904881ec032011f904c82440f2019008fb826412207700c8047d413209103a8064023de09904881bc032011e104c82440c2019008ef826412205f00c80475c13209102b8064023aa0990488154032011cd04c824409a019008e3826412204700c8047141320910228064023820990488104032011bf04c824407e019008d3826412202700c80470412e091020805c023c20c1047818408200fe104c823c0c2019007e0826411e04100c803e01080402080ff83fbfe07efe83f3f60fafd81ebf2078fb81dbea0f4fa81d3e20f0f783bbd20e8f481a3c20e0,0xf120ec90e800e370dee0da50d5c0d130cca0c810c380bef0ba60b5d0b140acb0a820a3909f009a7095e091508cc0883083a07f107a8075f071606cd0684063b05f205a90560051704ce0485043c03f303aa0361031802cf0286023d01f401ab0162014b0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0xc3049d1824ff812007e0087e02400f8010f804801e0021e00900380043801200600086b02400ac010ce048013802198090026004320120048008618240021200430085b024006c010b404800d00215c090017004240046010fe04581fbf011607cfc03e002fe0116078f803c002fc0116070f0038002f800c000bd602b002f3011604cc804581232009000bc3045e1802ed806c00bb404580d2d006800bae017002e8c11716023a3005c9822e4c01720010005fe838418207d0308107e41c20c103c8184083ee0e106081dc0c2041ef07083040de061020fe837c18207d02f8107841ae0c1030815c083c20d506081840aa041f906683040f204d020ff830416607f02080cf841820af030810405f9e0c1057813c08202fe1060829c0c2041013fc83841320790308067dc1c209903b8184033de0e104c81bc0c2019e106a82640c205500cfd834c13207b02980678419a0990308134033c20c504c818408a019ff06082640fe04100cfe830413207d0208067ec18209903d8104033f20c104c81e4082019,0xc280c130bfe0bcf0ba00b710b420b130ae40ab50a860a570a350a1309e409b5098609640942092008fe08dc08ba0898087608540832081007ee07cc07b707a20780075e073c071a070506f006db06c606b1068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xfe06401f8091f80c803e0123e01900780247803200e0048e00640180091ac0c802b01233819004e024660320098048fc06181f3f00f8043f803c010fc0186070f0038010f800c0043d602b010f20090043fe05b01f806df80b603e00dbe016c07801b7802d80e0036e005b018006dac0b602b00db3816c04e01b6602d8098036c805b012006dfc0b403f00d3f016807c01a7c02d00f0034f005a01c0069c00b403000d35816805601a6702d009c034cc05a0130069900b402400d2d816803601a7f02b80fc02efc05701f005df00ae03c00bbc015c0700177002b80c002ed6057015805d9c0ae02700bb3015c04c0176402b809002eae02180bad815c0360175a02b806802efc03e008fe00f0023f0038008f800c0023d602b008f3814604ece027008f30098023c8024008f0c14786023b601b008ed0068023ae017008ff812607efc04981f33012604c,0xa540a2509f609c709980969093a090b08dc08ba0898087608540832081007ee07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f042003f103c2039303640335030602d702a8028602570228020601e401c201a0017e015c013a011800f600e100cc00aa00880066004400220000)) else (if page < 15 then (0x5600dac04b5602bd602f015f602f015d28097280d404ba809400b9808e7011df00f803fe017007df010807ff010807e100f803ee808403bb605bbb01dcf807e7403b1a00d9a00d002cd0088037a011006c401a005f005c7007801e7007801ee00f003c500a80161c00f0a005e046efddc6dbd886b1d34687fe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81c007e0307e03800f8060f807001e00c1e00e00380183f81ac07e02b7e03580f8056f806b01e00ade00d6038015b801ac06002b7f03380fc04efc06701f009df00ce03c013bc019c0700277003380c004ed6067015809dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc03001335819805602667033009c04c,0x8e308d008bd08a80887086708520831081107fe07eb07ca07ab078a076a074a0729071406ff06ea06d506c0069f067e065f0640062f060e05ee05cf05ae05990584056c0554053c052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 16 then (0x12208d042c5802f2c1175608b8f045c6822f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f0814409204502181098608793043c5821e2c10b0e085f6073019f703980cfd81dc0e7d40e6033f6075039f10368137e81c40dbc40da065e206d035fb035812f781ac0579c08e027ee067023ef033811f781a40cfd40ca045f3039f581af940cb9c0cbec0b6053be05b025df02e816e3810e2810fe80f406bf408203d8203d01afb01d80cfb01980af880c4023c408203182031008f101880bf10178046080c405fda06dbd01eed006ed01efa00dda0259401b88037d018e2025,0x725070306ee06d906c406af069a067806560634061205f005ce05850570055b05460531051c04fb04da04b90498047704560435041403f303d203b10390036f034e032d030c02f702e202cd02b90298027702560242022e020d01ec01cb01aa018a016901480127010600e600c500b0009b008700730060004c0039002600130000) else (0x39c187e60e7e5061f98397ec1b60cbdb069832fec1be0dbdf06d832f7c1b60d3df06e836f4c187960c3c7061e2830ff41820bdc105e8277f417a0bbc105e82efec17e0bbbf05d82cf041620a9ec05e02c01540a4046768237b417b7a08ded052d28236f414b7a0abab052f582ec157d60af055dd82bc157ca0a9052d4829410b660a3ab051d3828e94147be0bf04fef827c11f7e09f047ef827c12f7e09f04bcf825c11fb40ba04f027012408adb05ded822eec117b6093bb049ed827eec13f3e08b9f049ed8276ec13b3a08b9d049e9824e5c1272a093cd04882367412208d,0x6fa06e506d006bb06a6068406620640061e05fc05da05c505b0059b058605640542052004fe04dc04ba0498044f043a0425041003fb03e603d103bc03a7038503630341031f02fd02e802d302be02a9028702650243022101ff01dd0194017f016a01550140012b0116010100ec00d700c200ad00980083006e0059004400220000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x3b817c0b005782a815208701778038010007f03881b00c2058028013c0600208083e41d20de06c035c18c09602b7802b812008003881b00a004f01800bc04c020008f6037019e0cd0620230099ef03f81c7f81ec0e006c035c19c0c604f02580fe056027fd03b81d80eb067833415406ab0038010007d03081540a004901078038010007f03881b00c205c02780c00416007002000c20550280134092020ea07303901ae0d506983081451006782bc12008f02800c002200c0044001fe0fa07b033c17c07ed0050024411c0880087f83ec1d609e04e0248115ec0de06c035c19e096043815b601ae0b8050026412208700c7f03e010007f03c81d80dc06802f016007c0388003ec1c20dc06d8360140060fd06e835417409e049022af00f803f81e40e806803080dc06b3405a01d00700350190053fc1fa0fb04f027012408afa05f02f01760b20555c01e008003f81c40d60500185f81fc08003f81e80c205701f00defc0fe070837c19e08003f81d80dc03efe07002000fe07603701840bc05802800f8041d00b8058028c0510007083701b60d806b82800c10007c83841b80d006082640c15e0a3047804401ffc0f0075039817c0b005782a814c06e0177f03c01de0ea07302bc11e06efd05e02c0146011006c001c20db06c0340140060a403200f206802b814009e0490047c835c14609901b5e01f008003f81e40e806801b80d7ec1ee0f3fd0768337b41ca0cdfd0768397b41d60cdfd07683afec1d60cbef075832fec1de0ebfb07683afbc1da0ebf7073829fa41ce0a7e9073831fdc1d20e7e90728317d41d20e5ed0748397c81d40e60720308145e60c3eb051f5830fcc1d7ce0a3,0x132e12cb123411c3111f10c910a6100f0fac0f3b0eb10e400ddd0d5f0d080cbf0c690c060ba30b0c0aa80a5209e1098a093408eb088708160798070106c5066105fd05c1053704d4048b043403c30387031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a011800f600d400b200690054003f002a00150000) else (0xa483e010007903a01a00b0038ee06782f81600af055021c05db80d0066831014a08c0266402400c205002180c00400190065f01f20f506a82000fa06c02e00f3fc1ee0ea072035c1840a2a403200c20500218064023c20d505e028013a085ec07503701b40cd062030811808a026012a980cc02e014009a04a02274307901ca000ff07c83841b80d70500182f80fc05182000f407403600f3041600a304f024007e02ebe058028c13c0900175c02a414c08803c81c40d3d00b80548298110028d806b83541840b8051028013209204502200310007f83841b80d705002640c1fe0f906082f81780b00500266980cc036017009a0490220047fc1c20df05d027012408aa403200d00580280134092011002e302dc14c099047022010fd00c205c02bc1520a20490228110028b804b81e00ae04001c40dc05001f00c005e026e805c02c01520a404380a38012008003f81840b005002780c005e0200088022000fd07d038419a0bc03e7f83ec1e609e04e0248115d00c205c02dc1600a9051024811408801470830417c0bc05c02c00810007e83e81e80dc03e76839c1700a904400a35819007902c8067741aa0c303e8177d01b00c304a01530c1600a00470230110010fd07c830417c0bc05c02c0141860a905380dc04ff20e106182f81520a002077037818608e0276182f81780b805802800810006f03601a00c30500183781a00c3047013a5c11408401b805f1814c096047022010fca0d504c82301100850027e83e41820b805802800810006082e01600a001e80d7fc1f20f704f025c12408600b64030417e07f02400fe000ff06082f01700af02052019006802b81400920440047083741aa0ba04f02481156106701b80bc050027811801dfa0fb04f027012408a03dc3c0e406a0330190084022b0038010007d03081780aa050024eb03200ec06802f01600ae050027812402c008e606b032018e0c2043015c093840a9051026412408a044c001c20de06c03341400608003fc1c20d80678334140060,0x170416a0163d15e71577150614b0145914101386132f130a12a6124211ec11a3114d1104106d10090fa60f420eec0e7b0e250da80d100cba0c160bbf0b690adf0a890a3f09f609ba097e094208ec0889084d07f707bb0765070e06d20696064d05f705a1054a04e7049e044703e3038d032902d3027c020b0174011100bb00640000)) else (if page < 20 then (0x1ac8d120cc02676b07e01f3761b176d1acf611a6f591a2f45198f44198743197f3018e72f18df2e18d71c18471b183f1a183708175707174f061747b583e00f10007c83a01c20d505c01e00ebc20dc06b833c19a0a004c8183701a00c302643819e0af037813803c00f005001afc0fe04001fc0f406e02f00de680b404a81d007803801a80ac0334008003041780b8058028010003c01a8064023c20dc06c035c19e0cd0500183041780b8058028010207d038fc03c01d60e906401a28010006082f01700b0050020007803800c80470417e0b401b00d005d3405a02540e803c01c00d4048019b805802a414808703c81c40d3fe0ef06401c40de048e106a82e014009d04c8220031fe0ee070833c19a0c6047013bc01c20d806302580f207703800df381900c7061029c10c04f024fe835414009d04a0233841b80a504e8264129e00cc03e81b7701b00d506182500a9d00b80548234110028e9066032018a0c20420134093c80cc064031418408402681269011006402400d0050027812c0920440180044018008c6057829812c088043803e980cc03e8140086011bc03e010007d03c81a00b003500cfc83841820bc0548280081dc0ed057829811c02eee05802bc14c0a504700bbfc1f20de06c035c18c09602b5c01e008003e81c40d00500185c01e008003881b00d00490180047581a262009002800c004a0200088023fc1c20dc06c0340140060f906c02dc140099044021c031100480140092030010006402200cd0058028012208c04380428008002080f80780350180080033e00c804001c40d806802c0140086030f607a83601ae0d5063025812a056,0x12d912a71282126a1252123a1222120a11f211da11c211aa1192117a1162114a1132111a110210dd107910160fe70f760f120ea10e090da60d430cfa0c620c190ba80b450afc0a990a3609c60963091a08d108a20859081007ad074a0698064205f80587053104e80492042f03cb035a034202de0288022501b4015e00ed00700000) else (0x1fa0fb07303901b60c20517f03580c205f027d1024010c0840084001fa0fa076035417807cbf03f810007f03d017806e03300bcd016807401e00e006a023af81c80d406603201080454b03901a80cc064021008a2e07203501980c80420114cc15406a01d00b80560220055c41cc07603701a00ce0460135c41c807403601a00ca0440125c417407a01f00f00760320154440d803c01800a804800cb881b007803001500900191104f017807c02000f805801d1104e017007802000e80500197104e017007802000e805001911043011804c016007002000f71043011804c016007002000f4d0420110048014006002000b110420110048014006002000b490420110048014006002000b350420110048014006002000b2f0420110048014006002000b610420110048014006002000b710420110048014006002000b750b520a204f008803d748b4e0a204f008803d740b4a0a204f008803d748b520a20115d02d382880456a0afa09c04c00700316a0afe09c00e5a62be8270039698afa09800c57e045021810800a0030012aa022810800a0025540450218014006e060ea07303900d406603274238b83a81cc06a03374238183a81c806a03274238183981c806603271637683900c9978c660c005d0100075988c720ba01d66031b82e8075978c6a0ba01d65c31982e80758e0c1e0b601b63630682d806d8d0c160b601b63430582d0069840ba60ae01760c2e782b805d830b9e0a80146610640308090042d14661061010b44197c184042d0c65d061010b811bb41c0060dde0e00306ec36183680b5b6c1b405a,0x124511ef11b31177112010af105810010faa0f530eef0e8b0e270dc30d6c0d150cb10c4d0be90b850b210abd0a5909f50991092d08c90865081907cd0781074f071d06d1069f066d063b05e205a30564050b04bf0473042703f503a903770345031302e102af027d024b021901e701b501830144011200e000ae007c005700250000))) else (if page < 23 then (if page < 22 then (0x4d81ee0b603f80e006e02f013005b31830b041420990300043c01700b005302901100700145aa04e024010804d0080036d5830814409e021008a000f907403601aa0b803e81d406bf20d706402f814c09902400dbe41ae0be05c02dc14c09901b5f81fc08003f81b80bc05702080df741aa0cd05d02781380920455e01f00f704001fc0f207403400e31c83080b404201d7f83781b00d706302580ee056d506082dc140099044021c0313405a01f40f203c01c00d4048014d505202641180880428116980cc036017009e04d02200330816608a0430212000ff06d03041780b004e026412408a0207f83681820bf04e0248115b40c105f82bc1380920456402c014c08803c8120082039ff07603ac19e0cd055027813809204501ab4017a0a00488220021bb0d13740afa0a204f0270045e80dc06d83601ae0d504a01535c19e0a604b02441100878003f41f20ec06a82fc17809e04e024811407c8003fc1fa0f406e027813809204501f29c0ce037017809e04d023003a980cc02e014009a044018ff02b808203f01bff03e01cc0de06c035c18c0b604b01d80adf40ee07603ac1940aadb06c035c1aa0cf06302580adbc0db06c035c1aa0c604b015b1816e0a904c8238110087f006302a412c08e044021c0e002ebc03e010007903401840ae03801bd801c008003c81840ae0500278083f41f20c805c02c01400480204001fe0fd07a035417409e04e024811407cff07e83ec1cc0e4061028bd81b00d706a831818a09604a815ae816c0b4059828812403701aff83e41ee0ea0720308145f60da06082fc15e09c049022b201700b7058029011008702400a2c00fd07003741aa08003081780b0050c105e02e01600a003f80fc05f0007f83041780b70580280133b301b80d6dc1600af05482901320880147f82c015e0aa053023805dfa0f507503981aa0c20517f83601ae0d206302580adfe0fd07a03b01b80bc03e7e83e81e80ec06a82f00f805df805b02000f207603a016007c03801b809802de009104781c005e00ff805a02000f2074034016007803801a80900297807c02000fe07903401840ae038,0x183b17ca17b21776171316ba166e15fd159a153714c6146313f213b3135012ed127c122611c2118610fb10a5104f0fec0f620f190f010eb50e520dfc0d640ce60c820c2b0bef0b650b1c0ab90a560a000990091f08ae084b07c0076a06fa0697064105de056e04f0048d0429040603a3034d02f702a1024b01e80151010800710000) else (0xe0607d03a81a80cc035b881b007803501800a8022005c105e02dc1600af05002640810007f830416e0a004c81025c0ae03f81c4076030017809b3c19a0b005002441100878003e41c20dc06b834019e0a0cf06102c01440a0049024411e08a0440043401600a0048822010a010f907083041320960488220031980c803601a00b80580280134092011002d3412a04401a80300100058802400a004901800bc02200c003df81fc08003f81d80e205e01f00be000c105f02e01400408003f41e80dc050024411c08803e0042f80fc04001f40f206c02e00d6900c803401840ae050024802000ff20d8060826412c091044006220061028013c0820300178044018008afe0b401a5540a4032011406802c014009e04d0248028011100480140092030010004400b2e08802b812005001f00c005e026010004401d0007e83e41e80dc06c03081780b805482880f80789b02d80fe05701f00e006e02600cf002400fa07903081600a004d0180080022008b003800fa07903081600a004d0107d83dc1e00ef07302b80ddc20cd058028012208800857f0660270099bb81980ba04f0270099f00f004001e40e807103701b00d005801c00c3fc1f20c105c02c014009f0204001820be05c02c00c2021008d54088024011405001800bc0400110050022f80fc04001f40e806c02d80f37817c0a7050027c10f0007083781aa0d00500182bf833017409c0265c02c01520a4047821c05140040010407803701a80c005e020a0020008203e01e00dc06a03001079033016c0b40598133c816c0b4059828812403701ad54045002800c004f907903a81d20c2054828a680b403d81cc07803801b80d40497807c02000f2076034016006b0007c83041560990200087b81bc0cf066831811c04eb803c00fa07103401840a0030ff07e83041780b805781037019e0cd06202ac0997007802000e206e0340142c012208e04602200c202100cf0303901a80cc064cc057f05d028813c09c0114001820bc05c02c013206101080475419a0c105e02741331004801400400110070022c00e003e81840bc0580280083f81ee07e03c81dff81ee0f2073035816c07e,0x1894184817e41781172a16c61670160c1582152c14c9143f13e81377130612bc123e11da11691106108810630fc90f650ecd0e280db70d200caf0c590c030bd10b850aee0a8b0a27099a093608ed0896085708010790071f06d60673063405de056d050904b2045c03f803a203590302029f026002070196014d00f6009200560000)) else (if page < 24 then (0x31815e0a604b0244110087f907b03d01d00d806081e3fc1f20d806b833c18c09602b7c83cc1b00d706a831812c056a403200d00580280124088007f007782bc0fe070037d2019006802c0134092011002cd816c07902b80f807003701300665c0ae03f813c06e030017809801d55011401900880280136007002000c205b02c0140041980b4e0db05100e804401ee106682c01400910470223c01d00b805b82c01100700146a82e014009904b0220031b40ba04e026412e092045021f6018209904b0250110018fd07d03d01aa0cd05e01f3fc1fa0fa07a03b018207c8003f41f20f606a82e01320788802400c204d0180080022008ddc57f0610288084022a001fc0fa04101c00dc060020f607803781b00d204b01c00ad700af05482901100870147b03c01bc0d8067826410e07002b7b03781b00d7067826410e056b805802a4148097044021c051fe0fb07a83981c80c205102781380920456a83341520940440217fc1f40ec075836c19e0aaef07382e01520880147e83c81da0e6061028a6c0b603f815c07c03801b809802ddc0be05e82bc11c02ea603c019807d0308134088011aa808a0248044014009ff07e83e41ee0ed07483081520a2ddc65f06d03080b4042ddc68906d016b54148099048822010a045e806102e01520a2050024812208a04400a0021fa0d5050027413208c9702b80dc06d01f00c005e02690040014009e04101f00f0070030017808002200888024009a0490180080022008f605f02e016e0a904c821c06d2e08802b812006e02800f806002f010004401d1004801840920410180044018008fc07c02000fa07a03c81d80e806c02c00f0071f40ee07603ac19e0cd05dfb03b81bc0d706a833c19a08702b013bc81da0ea07303341840a2e060f00387d03781b80db06b835419e0cd02d5c01e008003f81c40d0061027fd03b81d60ca05ef083701aa0bc04e82641190007083701b00cf0500182fc0fe04001fc0ec071030813c07df00f004001e40ec07103601a00b005001c00c3f81e008003f81d80e206c030813c07c030e106e02f013a099042eb83541700b70500264128018,0x184a17f4179e173b16d81674162b15c7155614e51499143513dc1386132312cd126a121411be1168110410a010540ff00f8d0f370ec70e640e010d770d2e0cd80c8f0c460bd50b8c0b280adc0a6c0a2009ee0998090108b8085407b0074c06e9065105e0054904f30476042003fb038b032702eb0295023e01cd013600ac00630000) else (if page < 25 then (0x1f407e03d81c80d4066032016808403a0114001dc0c105f02e01600af050023805dfa0e106082e01600a00206602400d805c028013408803001000440111102c00e004001900b00500119c0bf053823c1140860075201aa0cd06403140d005802801240117007802000fe071034014005f7007802000e20680308134061fe0ee06082c015e0aa04700bae00f003f81c40d806102780c2e00f004001fc0e206c028013c0615fc1f008503c57f07c0308144078f907083041320940440063200d0058028012408802400a0030010005f805a01f40f207103401600700350120052aa02280920190050027b01c20d5066831012204cbe03f00fa071030815406bfc0df06781f80c205fb803c0100071034013c05e011ddc5a706102880b404201d008803d980afa0e106e03601600af053028814009904a022010e04101f80dc04401c00c4401200710268080022008da06082fc15e09c043c001ee0f407083701b00d706a831014006002a6c02e014009904a021c031fc0f9050821c0fde80dc06d83601ae0d50620153f81e00e606f034019e0cd06302b811c07102700be980fe06601f80fa0610248016c20c802c01400920460220023f819807e024811400bf20d706082e016e0af053025806d2e05701b809e03e01800bc04c011fd07c83b01b80d506081f2e00f004001c40d805002780bff819c07e03881bc05f3405a01d007803701a80900290007e83e81f20e106a81f3e81dc0ec075836c19a0aafd07d83e41d20a904f027010f5c071028013c07c030017809804001100600235c1aa0d306082fc16e09e04e02481150007f03e41c20d806a83081780b805482880fc07c03c4001fa0f907083601aa0c205e02e01520a203e01e2000fd07c83701b00d506102f01700a905101f00f14806401a00c205502801240220058003f41e80d506682f00f96007803801aa0cd064031014a09004001840b00500260083c01d80e006a83341900c404802300ba0500267803b01c00dc06683201880900460140099410420134092035012006400bfa0f907403601aa0c105c01e3b01c20d5068033418808c02644012004d02480c005e011003de01f008003c81a00ae04901c00dfe019008003c81d00d005802801240880380047f03580fc07903b80dff41d80d5068033418808c0267f03741aa07e03881b7841be0cf05d027012408aed4703,0x1b011a7719f919a3191918b5185f17e1177d171916b6165215e115af1570151a1490140613ba1364130d12c4126011ed10eb1094104b0fb30f5d0f210ebe0e1a0db60d520d090c990c280bd20b6e0b250ac10a6a0a1409b1091a089d07eb074606a1063005d9051a048303f90395033202cf026b01fa0163011a00b7006e00180000) else (0x296042011002800c004a3810804400a003001266042011002800c00493810804400a00300121e042011002800c004b0055504902400215f8aa60920480043100c8054026011408402200500180096808403a01780880380110078028009fc0fa07b033019008402200f00700151404a015003801800a80122c09602b00d803c01700345812c05600f006002e0069902c80e403a01b00cc0455fc19804cbe05301f80cc04001f40d805b028013407800cff07082bc14009f04b007801f0007e83e41aa0cd05e01f2c014c088038019809004001c40d806102e014009a0490100046000ff07d03e41dc0ec072036c19e0c205502880fd0007f83e81f20ee07503901bc0c205101fb8181fc0fa07503881bc06b7103600f006002f013809001e00cf906b82e016e0a004c82200314c06a8330148099046022010a06c02e01340920118003f41e80ec05f82f013c09c04902280f935078024010007103401400600200088023fc1f20c105c02bc140040b805802a412e08804380a004be80ec07403941880a90324d41f008003c81d80e805801c6b835417009904a022010e018ee06f033c19a0c604f821c09dd80df06e036c19a0c40460133d81b60d806b835418c09602b7f83041780b80580280081fe0fd06082f01700b70580103fc1fa0f4076030413c09c04902280f97c07e035410007d036015408a03ce106c035c1aa0cf06682800c11004c82400b2050018006402200cff07e83841bc0d806a82800c14007f830417e08002080f00700300107c0320100079034015c0a004f02480e006e008b803c01000710370134060011ff07c83a01b00c105c02dc0f17105702400dc05001f00c005e0110070023fc1c20c105b82640817007802000e206802680c0023b00b804c825011004101080478181fc0fa07b03301938181e40ea06a03300d7d01b80d804981535c17c0b805180da8c12e03700bfe83d40f2075ff06782f815e0a604380bbc0120071034014009e04d01780800234107801f40e20680308140061fe0f907a03a01b00b803c5001fa0f905e02e01600a004001040780380180082e01600a904b82341100870146b02fc14e097049021802d7007802000fe071036014006002f,0x193a18f018a6185c181217c81789174a16cd165115d5157e152714d01479145413bc1359130212361191110610ad103c0fd90f340ea90e1e0dc80d650d0f0cab0c480be50b820b1f0ac90a6609e90978091508a4084107c3072c06c8066505da0591052d04ca047e043203f603ba038b035c03060289022501cf012a00c700710000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0xd805c02801320930446702b813c0900478228023980860420133c01900b805b82a414408804201e40d2028fd07c03c01da0e906402e015208803400a2b813c090047822810c02f008f8024011008003881a00a004f024010806002f0140088040018008802800df80f004001f40e807103401700a003c0187e02140f80420037802b812008003881a00a004f0178098040011ff06f81840bffe0f007783b01d60e006e03341900900460140099e00c80308144023d80bc0580290117610780240100071034014006002000880233012408a04201300091004802200a004802100c0050022010006002200e005001bfc1b00d706182580adec0c205c02dc12c0920450218108036e0054829c10806001b7e021810807cb6043021006dc00860420183581900c7061029c10c057024fc03c01900c305c02a414c08803c81c40519e0b70548264110087023803fe01e00e607203201700a905302200f20710144580640220098802400a00300100044017e009004001c40d004d01000440115fc1e00c205101c3e01e00a904c82240d2028f80548264112078f004302100e11004801c409a030010004401dc20df06b82e81380920456402400d00580268124060020008802000bbc0d80618258114086042015b781b00d706182580ad7807c02000fe07903a01a00ae049d805c028013209300c7c03c01d20c806181a3e01e00e9064028c0d1fc09204501f8092011004fc03c01d20e4064031c0d15fc1fc07e990448120051fa0fb07b83981c80c2051027813809204557e2aa824aba05a01d007803800aac816807401e00e002a8a05a01d007803800a99816807401e00e002a4205a01d007803800a8b816807401e00e002a2a05a01d007803800a87816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030012a80d405a01d00b805602200f0070015c80d4066032010804400a00300122a042011002800c004bb810804400a0030012be042011002800c004,0x16e8169f1649161a1590150614a313b1132712eb12541225118111451109107e10350f760f2d0eb00e670e380e090dda0d770ced0c8a0bf30bc40b6d0afd0abe0a680a2c09fd0999094308b90856080d079c0753070a06c1066b061505f005c10537051204c8047e043403ea03a00356030c02c2023901ca014d00de0094004a0000) else (0x2000fd07c83d01d80e906e02f015209e04e021fc015c09003881b00d005002780f806002f00880233c18c0a604f82641100878003841b80d8050021810806002753019806c02e0134092011002ff033015c0710378133f010c07c0037e021c0f8004f606c030c12c086042015b701b00d50620250126054de06d02f81740a7050027012408a043df81fc08003f81e80f205e01f00dfe01e008003f81e40e206802c014009e03801bfc03c010007f03c81c40d005802800e006e02fe106682e01520a404c824411008701457f07e030814407cf905f02e016e0a604b01dc06d8e418407f03e81ec085e00e004081f4083fc0f00700204083ac08604201fc0c205f880240116084028012406002f0100046c00e003f81f40c20570280124041fc0f007003081440920480228100071034018009202f01000475819c086042012408f5209904902240170007c83d01b00b805b821810807e03c5382000ff070836019a0a004302100e206002b812405e0118883c010007d03881a00a0030b882b8124090045021810806e02d014009204201f00e806001e00e0044009fc0fc07802b812008404001f00d00490180080023900860420123ec1d80dc06d834019a08c0265f419006802c0140092044003df41c008003081700b00500104701c80d4066032013808402e011007801e00a00370032010007903401840ae04f0248080022008ff06102e014c096049022810c08401b6b0218108056f8054829c10807801b57f05b0288138036ae043021005d4e06701fc0dc057028013c09200eafe0c205b028813c09c01b70837017809d04c8250123900a90538210090036a904c82240474806401dc0d005f02c015c0a00490047802b8120080038814009e02f0130080023f00f007483901900b805802a414808803400a3fc1f40ec075833c19a0aafc078033012409004502100e20680308130092020008e7021810804ef004802000e2068028013c05e0200088023f81e00a905381c008203ff004802000e2068028013c06002f0088030011fe0d705f02e016e0a904c821c06dee0b703c81dfa41ac0ce064031c18404992045821000c004f804302100f1fc08604201fbf01e00ce06602b8124090045021010007102600c0040011f006702b812008a04302101000710280134040011,0x1a4619ae190a18b4184317df17961767173816e2168c160f159e1507147013f313b41351130512c9128d124411c61155108a104110050f870ec80e640d710ccd0c9e0c3b0bd70b730acf0a3809bb098c0943090408d50864080b07b5076c073d06bf0635059e05480497046803de038802f10281025201fc01c00191016200a40000)) else (if page < 29 then (0xeb06682f01600af0520233fc1f20e806c035c1820b803c4001fa0f407602f00c205d026f8038010007f03881a00c2058028013c0410007e83e81e80bc030817409be80dc06d835c1aa09904a0153fc17c0b805b829812c07701b78030814409c04902280fe07d03d81c00c205f02d0073c01ac0700308164093d80dc066831011808b0264001fa0fa07a03b01b60d505e5c01e008604201f40d00610248107c01840a204e024811407002d00e804401e00e7802b8082031fc054829c10807c01b7f03c015c09004001c40c205702800dc0600260084b815c07103580f806002f0135c01e00ce06602b8100071034014006170078038418c09004702000fa06802480c005e010fc07c02000fa07903601a00b805801a8067f01c20b8054829013207c02400a00210007f83841b80d805b028013209704902180c0016a603841ba0d506601b00a004d02200325c0ae03700ec06e03001780a804df20f005482640c2051008e70218108011007801ee00f004001f40e206803080c0023fc0f005702000fe071030815c0a003701800bc04de00e004001fc0e206803081700b0050027ff02b810007f03c818409e0370178098023fc0ae04001fc0ec06102780dc05e026008de01f008003c81d00d005801bff03c015c08003f81d80e205e02800f806002f01345821000c004f007703801bc0cf064031812008e028013bc015c08404001c40dc05002200f806002f0130050018008002f603841aa0cf066831011804ce106c02e013209604a0104042011a483c010007d03881a00a0030bf03f810007f03b01c40ae04f01f7c032010007903401600ae04d02480e006e011002ff03e81ec0d406603201080440110078034014004fe07802000fe07a03b01c40dc06c02800f80617c0aa054823810c08403f81c40dffe0ee06d02f81520a404f027012408e043021005d9c09e048023c10c04f008f703781a00a905102641240890277f03e81ec0d4066032010804401c008803c01400486042010efc0fe070837c1ae08604202000ec07101f76038419a0c30460132d3830814409204302100fe07d03d810804401ec6e0da06102e80fe07d03d810bf81f40f6042011007803800a0030012e20ae049024011408604201fc0fa07b038812407c03000f0070022004f00570240100071036014009e0370178044011fe0f907083701b00cf0668182000ff070836019a09f04c8182900c8034015c0a004d024802000bf80ce05701f00e205001f00c005e0260100044018008b883300d805c028013409200c002d201ac0cc06401a00a004c02481100116a419c09e043813803d9406a02d0138096042011002800c004,0x1e3c1de61d831d1f1c951c311bce1b6b1aba1a711a1b19b7194618af188018371793172f16b1160c15821505146013e21371131b12d2126111bd113310a9101f0fbb0f170ee80e5e0d930d300cc00c5c0beb0b470aa40a0d099d08f908a308330790076e06e3069a0600059a051e043803a1033e02da026901b8014700c9007d0000) else (0xb805482641120280087a03601aa0cd062030417e0af04e025010e0548003841aa0d00668280132060d706a82e014009904a022010f380900438070020004d506082e014009904b02200aa04188820008203e01e00e0060020b802000fe07d03881a00a0030017ff03e01cc0de06b835418c0b604c82580ec056fe04381f8009fc0fd07d83c81d40da05f82781380920456402400d0058026812406002000880178010e0600027003200e2051008f0828012208e04401440219c0ae03f81c40de04ef907002a41320710288046bf154c1d20c905a82c0140099049022010a010be03841ba0d504001f40e806c01e70837c1b60c305d027012408a0430210092047d605b025c117f00f004001e40e807103401600a004101f00e0041c20c105e02e01600a004081e40e3f00f004001fc0f207103401600a00370178066b8120071018fe033815c07c03881bec0830814409e04e0108045cc0b605702a414e0a204802180217007e03c01600a0047022010007103401840a00300085c01f80f006602000e206803081400619a0b0050024411c0880084401e00c8048022c10007103401600a004d0238044011e80d806a834819a09402a6ee31b822e9011006402400d00580280124040011003ff03e01cc0d806b831816c09603f81d80c205f02b5801c00df04001fc0c20580280083f81f00f006b02b81520a704202000f00710308140060026f806702b812008003c01c40d806801300800231004802340a00300100044011fe0f4076032018209e04e024811407c02478038019009004001f40e206803081600a004901d00d4040011006001bd81840b8059029812c08a043021006d2e07f02b80e2030013002ff815c071037802ed814409c04902281080360027482a40e2069bc03e0100079034015c06e019c105e02e01600a004081e40e3fe0fd07603701820bc04f027012408a03e5241e009004001c40d00500100044011fe0fd07a03c01c00dc06603201840c105e0288140092048822811007c0280043c01d80e006e035419a0c804802300a004c022ff83f41d80dc06082f01700b0050027012408a03e7f83f41f60c105f827012408af006402000e206802c0134092011002f8038012008003881a00c205c02c0140040011004780240100071036014009e02f0088030011f20f007083701980c806082801320900300143c01c00cc04802000e206102e01340920200088023e41c20c104c82581220880208046000da06082f01700af050027012408ab882b8120071028013c07c02f0088022000ff07c83d01d80e406c033c19a0c205c02a814409e04e0248114078,0x1de01d971d001c9c1c391bf01b801b1c1aab1a1419e5195b18de18af1873181d17d4177e16e4167315dc15ad15091499140213d3138a133112c1120f1191113b10891033100e0f830edf0e6e0db00d190cb50c2b0b460ac90a720a3609d309a4094008dd085307d506d6063f059b053804bb0417038d02f6025201e2016400e60000))) else (if page < 32 then (if page < 31 then (0x7c032010c08403881a7fc1f40c105e02ec1640aaff07303081820bf054829c14409e04e0248114086003eee2d383081760a202d010804401ef807802d010007903a01c40d005802800e006a03000a70309b02d80fe06a033019007c03701a809802dd00c1054826410a028a002000fe04101b80d4060020fd07803901c00ce06303041700b0057029814007f03e01e40ee07103401840b0054028013c08403501780a00480220108038014006a004001820b8058028010004101f00e006a0300107f83f41820b805802bc141dc0cf065031811c07f030817c09dec0f206082e81700b705a029814409904b024808203600cda02000e804101f00f006e0350180090040014f807002000fe07903401840b005702800d4041f00e004001e40ec06803081780b005001a8082aa03c012008a04402000e20680308134090042014008804001100500129c0ce03f81c40bc050027811801d3605b01fc0f605f01b80d404c016fd07c83041600a004c82440fa011b883980fe06e034019c08c0370135c417407a01f00f007603701a80aafc0fe04001fc0fa07503701840ba05901bff83e41e80d806b8304170078f907803801820b8057828010207d0307e03c016808003e81d00e206802e014007003500a7f83f41820be05c02c0141bb8afa0c205102700fa05d02a810807402200f7c82e015209904b822010e05602400a38015209904481640aa0288003fc1f40f606b833c0fc06fc8058028011008703881840a2010e805c02a414e0a2050024811408804380b8050010ff073030417e0b60538218109700a9050026410803401700a0021600a00458220021fe0f906082f016e0b00500266aa05202680c805a022810807403401600a004901e00dc06a0110054d016807402280f006e0350120017e41e00e006082d01520a7051028013208a04481f40e205802a8124080018008d701fc0fa07b03881bc0cc06400500180094008003e41900c105e02e01600ae051028413c09c0438210100071037812007803701a80c0040004fd07c83041600a004c81f40f3f00f004001e40e807103601a00b005002080d7fc1f40da06082f01640aa04f027012408af8078038018209904302100fa06802c015406a011b40430210069700af054828013209104380a0021f80f807803801820bc05c02c014008002078038010207d03cf803a4152079034da8264051d40bf055829c115c20d005d0288138092047022810c08402766032012006c03401700a004d0248110040011004001ebf832013c09c0428122c00e004001fc0fa06102d81600a17807c03541700a004c825010c08404001fc0f20740340160092018de06c034812c086042013c092047be05c02c814c096043021006dfc0fc07d83c812607f03eeb02d813c0970490218109cc0b6057029c10c0848003041780b805801fc07e02f,0x2063201a1fc41f131ea01def1d551d0c1ca81b001a5b1a05199518d7184017a91712162a15b9154814d8146713f6136b1308128b11e7119110f7107a10240fc00f500eac0e490dd90d9d0d3a0c5f0bee0aef0a65092408c1082a07a006fc06cd065d05d30597055b053904fd047303c203760305022c01bc0159010300ad00640000) else (0x3f41e80f207603a81cc0e106082e01600a7051028013809204502180f93407802d816807403800f006a02400a4001ee0e106e03601ae0a004b8183f41f20f007683841900c104c82400fa0600285c41080440120050022008002c001fa0e106c03341820bf050027012408a03e0182e210006d03041700b00500278138092048022810c084038814009e0410088022e20ae0480218108071028013c07c0110047702c01540a6047021810802efc05a024010007d03a01b00b805001e00e006a03001000500220088003681820a9053828013c09c04c82481140898003c01c20de06c03381900a004801800a19006802c014009a0490220090028008002cd01820bf05a02bc10c08403a00f006a02400a4d016c0b404302100e803c01a8090029f80f0045021810807103401540a004d02080f006b7e0b0054829c1440a004e82641100860420042fc0fe04001fc0e2057027810406f70078033815c08003f81f40e20680287f83e41cc0c105c02d814e0a00430210081c20df06d82e813809204501f80ad00070836019e0ba05002701240910450182000e106c03341740a004e025c1240910450182680b403a00f006e03500a0037201680a90538210100074024010407c03c01a80c004802000a7c032016807103480d3e01e008003e81e40e206802c01400700350187e03c01c20d806402e014e0a204c824810807103401840aa05001a8050023e00cc06401f40e006802c0154022008fd07c83981c80e106082e01600a70510264110085030fe03c00fa07103401840aa05001a80c3801900b005002200e2060028f803201600a004401c00c2051fe07703801b40d6067833418c09e047017809de00e805c02a414008803800a00219006802c01400920440120050022005f807803801820bc05c02c01400810380187e41d80b00548288140099046022010807103081473817e0a7047822810c084ae047821810804f007ff02fc1740b6057027bf01f00c803e01c40d37e0b605701fc07f700b0054828c110028fe07c03580f006102ff7033c1600af055029810e02eec06e030c11804cc105e02e01600a004081c40c3fa0fa07c83d01d80c105e01f3e01e00b404001e40e206802c01540a003500cfc02d010007903a01a00b003c01a8090032014f806402e01600a9050022010807903881a4050010f807003041700b005002040f8071030da02100dc06a033011007803800a0030012000c105c02d01600a004001d008203e01b80d40600240100053341680b0050024411008702700d3e019a0b0050024411008703c013b201600a205002201080710308144021cc0c105f82a414e0a204f824010c010afc110048022810c084028012406002f0100044014008aa809004502100a004401a80c0040019008802800bf00b404001e40e806802c010406a02400a4001fe0c105e02e016003f01b80bfe01e00ae05382000fe07903a01c40b005001b80d406002f,0x215e20791ffb1f8a1ef31e8f1dea1cea1c5f1bfc1b241a8c1a01197718df186117bd172616b5163715ad153d14b2141a13b612eb12a2120b1119109c0feb0f6e0f0b0ea80e110da10d240c9a0bf60ba00b570b0e0ac50a890a4009f70994095808f5089207fb076406c0064305ba04ee047e040e03910314026001b9012f00be0000)) else (if page < 33 then (0x17c07e03e41ea0ee07603981c80d506503081540a204001fc0fa06c01ae783041540a904f821810807f03881bff81f80f207703b01cc0e406d03281840ba05502880fe07d0357e02d010007d03d01d00d803c01b80d4048014ddc5a7061028811605a0215c41fc0fc07603541900c205f02a81520a7051024812008c043021010007d03881980c806101e0082e01600a90530234110028b804001e00c105c02a4140091044021810808003e81c40d006102480a2f810007e03e41e00e606a830c1820b8058029c140099044021810808003e81c40c205401a8084023d80dc06503101180860420133f01f20f007603981c80e006a83201820b00510270124090046021810808003e81d00e206802a0124078020fd07802f01600a4049024011608604202000e20680248080022004f0066024010c08404001c40d00200088023fc1bc0dc06d830c0f605abe05801fe0fc07c83d01c00d806a830c1820b8043021010007d03601500a004901a8083fc1f20f406c030417008604201e00ad600700360186096043021010007f02e01400920208003fc1f20f507483981c80d506102f814409e04e024811407e037ea82f4148099044021408bd80dc06a833c118086042013008b3606b82d813209703f81ec0be03701a809bb018608c03e81840bb9e0cd05802801220880087803801980c8058028012208c0440140021980b520a201d008803d69c2fc17c07f03f01840a9053828812408604202000e206101a808403de40ed073039019a0c20517003201600a004401c40a2049be03e41b00d5061825010007d0360150079e80d806a831012807d03081740a9e00d406082a4132028f8078035816c0b404001e40e807003400f006a02400a6082f01740b805b82d01600af053028814009904b024806c019fc07c03c016808003f81f40f207403881a006e0350180090029fc0fc07c03c016c0b405802a814c08e04001e00e206802a80c0048014f805a02000f2074034015c07803801b80d40480148003fc1e00c105f02e01600a004081e40e1e00e106082e01600a004081fc0f2070f007083041700b005001f00e0040f807802d010007f03c81d00e206802800f006e03500a7083041700b0050021810808103c81c70417a08604201f2d816808604202000e804101f00f006a030012008002954ad257cafc0c3c6582ae757f049dd0045fc03c016808003c81c40d005502800d4033e00e606d030417e0a9053828813809204301c2dc13209704302100adf20e807083041700b005482801100400147803841600a905102801100700288124021c20a9051028011008604201300210007303841b00c806082e01520a705102801380860388144090011f007082c014008804281c00a2010c805c02a414009904381c409003101455407e03e01e00e106082f01700b4054828011408804201e00d005502801240618c0bf053027c132088043fc03a01700a9051028011408804381e0050010,0x21a120bb203e1f731edc1e831d421cec1c061ac51a621908183017a61750163615b91514143b13e5137512ea12a1124b11c11175108d10370fd40f490ed90e900ddf0d140c490b640ac00a3509b809480897081a07de072d07220717070c06f406e906de06d306bb06a306190582053904af042503b502dc026c01ef00ed00970000) else (if page < 34 then (0x1f20f007003201820bc054826411008003e81c40d006102480a00416c0b402080e4068019fe078038019c0ae04001c40d006102c014005c020a004001820bc05c02c014008003f80dc06a0300105c02c01520a004b82441100870140043e41e00e006403041780a904c822010007d03881a00c20490140046fc0fe04001fc0fa07503701780ba03eb883f81c00d6058028012208804381f40c205f0280130092020fe06682c015c0a0048822010e07e038814007c0300178098040011004001759169c25c0f007002c015c0a2050024411008704001fc0e2068030817c0b40580280130084030013008003800ad645a709703381840ae05101fc0e204e02100c004c02200f6882d3830814404201d008803dfc0f606f036018c0b0050025812208804381840be0560265802300fe07002d816807d03081600ae050024811c04001900a0023581600a0048822010e0560270132e20f907803041780a9050026412208804381c40c205902480a0023fc0f007783b01cc0db06a833819a0c404601b8099f20f007003201820a904c824011008003e81c40d006102480a3c01d80e006d835419a0c806202401180500267030b004d826812e07f03c01c00b605a02b813209004001f40e206102c014007802600c8050021e00ec0700354190092048023011408404001f40e20680308124060019008ec03541700a2050026412008804381840b20490087803b01c00dc066832012008c0280130092045002df82680fe05f82d010007f03e81840ba05701b80d4048014b883e41e00e006f03201820bc054829c140099048022010007f03881840b005602801300780280100070022004b005001f20f007003781b00d706a83341900c606082f01700b0054828012c095048022010006102c01580a004c01e00d405002000c8047e41e00e006403041520a104c822010007d03881a00512e05701fc0e203701800bc054026b883f01f20f007603981c80e006d83601aa0c8063030816c0b4057028813c09c04b024812008c045021010007f03e81c40c2056024809804001800a0044014006b884b82200ff07c83201820bc05c02c015c0a90538288142099048021c10007d03601840a004801b80d406002f0130080023b00d5060826412c08800c0056e209c03e818407802000e80500191004c824011005902801200840300140088040011007002800d7107f03c01c00d806402a414e09c04c824011008704001f40e206102c81400900280104001fe0c105e02e01200710188043c01c00d806a83201700b00530294132090044021c10007f03e81c40d006102c0124040010002f030b883f816808003f81f40e206102e816406e0350120052bf83581840a204f02700ad7e09a03f81680ae04001fc0fa07103081740b203701a809002800a0030013580b405601d00780380060025701fc0e407103781900140060027f836c1b00d506302581200560085c41fc0fc07003601aa0c105b02d014209904b022010007f03e81b80d806102c81580a004901d00dc06a0260120030014006ff07c83601ae0d5063030417009604a81e00adfa0f9074835419a0c105e02a413c09c043fc83d41d20d806b835418c09604a815ae20fc07002d813809604001fc0fa06c03081700ac05001b80d404c02000c005002200a0035c413805c01e008003a014008f803801900c105482641100860145c41f80e005b02000fe07d03601840b805001b80d404c02000b4c825c10c08403f81e40eff00f007603201780b805802a412408d04402181080680147f83f41d80d506683041780b8058028013809204501f3541700a004c8250110059010fe83b01aa0c3046021810804cf606a831813209304302100ad7107e83c01d80e006a8320124090046022c10c08404001c40d0020008c401840a2049024010c084028012406002f0100047f81f00e006b033016808003401840b00500260083e41e00e006a83041520a2050826410c08404001c40aa04901afc83c01c00d806a83041700a904001f40e206102a812406a020008fc83801820b805802800f80600207f03f01e40ee07603981c80c205d02a81440920430213f01e80e006f83601aa0cc06182640b8054,0x2f812ea92e602dbc2d172c9a2bc22b442a782986281c275b26f52637255e24ee2415237122a6220f20d91fe71f431e9f1de01c781ac21a1119a0179c160d15aa1539146d135312e211af10ee10950fa20f3f0ecf0e5f0cd00c390baf0b320a0b09a70937086b0815075706a6064305e0057d049703f2034e028301ab013b008a0000) else (0x17107c83c01d20e006a83201820bc05c02c01520a004c824411008704001f40e20680308124050010,0x1410000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2177 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (6618+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6618 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6618 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6618 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6618 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6618 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6618 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6618 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6618 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6618 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6618 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6618 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6618 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6618 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6618 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6618 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6618 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6618 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6618 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6618 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6618 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6618 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6618 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6618 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6618 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6618 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6618 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6618 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6618 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6618 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6618 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6618 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6618 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 6618 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 6618 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 1, refAt (2176+i.val) < 6618 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2177) : refAt (i) < 6618 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6618, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2177) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6618, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2177
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84d0425827740e0a09e308538305c13d2046102298282405360739014580a3413ee0c530501828ec140e006d066a8326c078e01090626829ac010a06b081eec08941dce074f000281e7c1e3206c503b881f742086085701cc82d4c006203dd042482f3c06ea06b103f78005c17c60711001a82dd41adb0a4b0369c03d40e0903dd801083b9c0e9e000503cf81cac1e3206c503b881f940fba07e103f180e6410ae0fa9082180f740b5a003501e38292c0b5e00f503828200c16120b7503888083c002e06b101ac82f3c129e0381056a82134093610de81eec0b24045e072b077381dc4089607e503ee81f840fc60c4904c582574063e06d7038d8292c1ee20263007a80f1c0e0a00d905ba805e61c620710802fc432c213e1043042b80e640da603dd002f8149c02f203f505e4c43dc17c60077048cc2bc4197103f5842b80e6400ea0b0b05f18060610920bc880bcc3c640d7a07a901cc8401c10ae017907a082654045e0af10035405e61e3206bd03d480e64200e06e103f28283c0c8e069108218112c0fba07e103f18215c1f520e4b0113808bc00d60849042e82184179e0375035481fbc0fe60da505f180d24016e0b2d02e182cf421fe031f05868060400720d1f05f68015a00d7052701e182564152e10ec802fc0f740732109f086581b4c200e104302258215c1e320179048c83c8421ee0be30027801dc009a005f00358011407ea0af184248213c165e031681fac1bfc10ae0f4104ca808e41e1e06a9010880b24045a022b0114843dc0fc20fa903f181f94175a06bd03d480f0c153204ed01fa80dd41096077508288025c20a606f30723806c421e503f58354808440c8e07dd03a181fac0fe6035f01b2836941d8608e305a682ddc0116040f037a810ec1a1e03f5000f424660dfe0f19035e81ea407321007032381a440dc207cf08218112c10ae0e4b07ac801d400c6006f003c808ac055a02c906248262c17c6031f036783d1c0fde01ab013180dd41092077501e38434418620919014d80914057209cf8105833b202f306d3037f80f740732109f08658401c0f9e085700bc83d041e4210f704ca81aa40a2b023906b68410c0896039901a480c7c0dfe021105f18427c200e07dd042b83c6400860181002a81bd40a2a0919006a8369415e1051580c081bd40592022f011581bfc0d7a07a903e7803a41556051501ba82b1c0eea06f3004b806c4139d0179836981bfc07ba0399084f8432c200e07cf042b83b7c1c96023900bc835b603c208fd00ca8331e0de60b750378405e610ae0f59076f81bfc0732109f080383c640d7a1043022581f7402f2084905e780dd40d5207ef06d28035417c60349005b8010c0a2901798164808e4045e022b042b83d641dbe06ff078c81af40f520399084f8401c0f9e10430225805e400860181002a801240b5a0f47037a80f1c06920919028a80dd4158e077503798025c0362020f04e7c43cc11d905158164808ac045206ff035e81ea40f9e07dd01af80d6406ca0da503548427404220f5304e78023a02f3085701cc82f8c198e017881eec3c640da606bd03d480e64213e10cb08038410c089607dd03f081f8c10ae066b076f8392c045e023907ed8433410a2084904278217410c20b2f05e780dd40d5207ef03f980d941b4a0be301a4801d4160a0beb00f0835b4165a019500ce81bcc0de20c17020d844040a4e0b3d06b582d8c104a0b1b01ee81454089d1101835481bfc1c9201b7087ac11040de910cd81cc8427c219606d30803819ac1c96022f078c81af40f520857087a83f6c0732109f086581b4c200e066b072580b240472022b076f83c640d7a104302258215c0dfe10cd003a801e41892098b05f180f1c063e06cf07a381fbc0356037500f481dd421a110cd87ed80e64213e10cb03698401c0cd60e4b011c808bc1dbe0f19035e81ea42086044b042b82c1403c20e7900db806ac032a06f307a381bd40de203d305f18433406910fdb81cc8427c219606d30803819ac1c960edf08218112c10ae0fdb04248218406ea07ef03f982f8c0692004f00c580604217a10ff885481bd21fb70399084f8432c0da6100703358392c045e0f19035e81ea410ae0fdb087ac149c12b20cb9054b82c2c21db03ab036782cb40d510fdb81cc8410c213e044b086581b4c200e066b076f8392c044a0fdb016480ab41e3206bd03d48191c0d2206e103e78215c0dfe01cb003a8018c00de007900e88075c13160be301e382aac1ae2029b036783d1c1232024506768098c041602b887edc19ac1612031b0378831240ea60cae80e5c1bfc059202ad011c808bc04560225033583b7c1e3206bd03d480e64213e1007032381a440dc207cf08218112c0fca07dd03a181f840fc6085707d4842f406ea077500bc832bc030200550024827340ea2074f037a8025c0a5a0b25068f82f540e7e0fdb00e5806d421bb0e15014d43f6e0d7a06ff066a80b24047201e5085b80a441d4a0af107a6c0e9c05750179837f83c640d7a044b042b80e641892098b05f180c7c0d9e0f4707b8805e4078e10d100f241b4e2196104302258427c0732085707d483c6402b210dd07a682124109e085d043082cbc179e094b01ba80c5c0fde07f301af80d940f3e0e4b05f180d24044e02290118808e4031200750004825cc0b5a031f009182c1403c205b900ca83f6c0a4e0b6302d5843b40206016d002b843bc16ea06c1005b81b4a21df06bf005b81b4221db099703578438c028a10e7810a8022a1fb7102500c48056400ea079f0725808e403c2019b051d8065417d60b050004808a4044e07e103f183aa421ca10f1087381104082204ed05008209416c609f901d8843b41dda06b9087781c321e9b10dd00ac8432c2086044b084f81d0c10ae0399078c843d41e4210f705f180d240312031f087f801dc0096004d048f832e422020995058981e040f0a0799075381a8c0d720fdb05ba81aac032a0f4d0122808f4215e00f5063044406213e07e1086e80e6410ae0fa9086581f8c0fca10f505d6844042085) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe9014583134053606b103d780844010e02ba8042c4094213e005f077381d3c0f3e06f7000281f3c13260225042b8432c1f82002f03b180ab404560f19036281ea416fa0771050281a6c0dca1043022581f940fba07e103f180e641f520c4904c582f8c12ba031f018d81b5c0fde0321038d8292c1862095f01ba82b2c04c600fd007a803ec0936) (ReplayFast.packedGroup 1 0x42c0ab40456072b037281f94140a073d04fc827d4141a0771034d80e641f52104300428013c00e6004d00228019c1d22091f01e3802740e0a07a10584828ec18a6))))
def a0 : List (Nat × Nat) := [(47,0x1f20f007003201820a904c822010007d03881a00c2028), (53,0xa003fc1f20c806082f01700b0050026410004801e00d4060020), (66,0xafa17e0b883f81f20f007003201820bc05a02c01520a004c824011008704001f40e206c034018009203c01a80ac05002100f004401e005), (188,0x5f81fc0e006702000fe07603881800ae03e), (192,0x5e82e01600a904b822010e028), (229,0x2e20fe07c83c01c00c806082f01520a004e026412008804001f40e206102c8120050020), (494,0xb883f81f20f007003041540a9050026411008704001c40c005002480a0040011), (506,0x8003541820a9050026411008703080a0042011), (650,0x5c41fc0f907803801900c105802a414009904b024411008704001fc0fa07103601840a004801800bc050020), (873,0x1c00cc030012408a005), (1164,0x7f83041700b005482801220880438100050010), (1255,0x1fc0fa07b03881bc0c8042011007803800a), (1400,0x17a0b805802a4140091044021c050010), (1508,0x3fc1aa0c105c02c01520a004c824411008703080a0042010), (1635,0xc805802801220880438138098048), (1718,0x5c41c00cc042018009202400a0030010005), (1958,0x2fc0fe06082fc16e08003f81e80dc05e), (2158,0x5f01f808003f81f40d805c02100f004401e00e002800c004), (2163,0x12e05701c409e03e01800bc04c00e), (2167,0x1980b605a0130072019), (2170,0x6f03601a40c806302580ac048), (2176,0xfe07803601a40c806302b812c08003881840be05002400dc060026)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x109f03f281f740fc207e301cc8215c1f520f1904a280fd400ea007902968312413160be304ae80f1c0d960df1039b80c7c063606dd03f781c8401b20771000281d3c06ea017d00d58098c1496084d0425821141d2202b9007e81c2c0422021306b642516045e022503cf8112c0fba074303f081f8c1a8e0b5306f883bb40ef60b25048f835141a3e000905ab8312413160f71018d83a9211ff0055084f81f740fc207e308218215c07320f1901aa80d44069a034f047f8149c11ca06bd037e819ac10c604bf066e81e7c15520cb503788208c109a0c9f056c82f3c06ea022f03d281aa4165a0da48472c149c0fca07dd03f081f8c0732085707d48410c02b208e50333818bc0cbe0679057a83b2c10c604bf04688337419ea10bb065a824fc0cda0a3503c98119415ee0e0706374239602b207e103f18215c0732079f04728212410ba0863059782f3c06ea082504fe837c40d6e07f3060082d4c000a0d95039f808941a8a071705a082c4c095a047d058d423960f3e015903f081f8c20860399032782c4c18de021f03bd81e4c0f1a07cb05a98001401d60e7b0422820f411ca0ec5025f832d211cb052703f281f840fc60399042b83ea420860f19066e812bc1d9a06b7025682b4404220aa104cd8257c164609450291c148c11ca0ef1823e82b5a133707eb04cd412be10ae035901d5812bc0706038706ca80c140e2d0e7b83cf8087c0f1a0793058981f940732085707d48410c1e320b2f05e78252c06ea049b024e8266c1d8a04bf073bc2a9c17b5099b83f981e7c0a4e07dd03f081f8c10ae0cdd036583b340d6e0e63025683654165a0b1b023e82b6211ff034f01a680d4400aa109f03f281f740fc207e301cc8215c1f5210430623823fc0cd6066703178197c0cf20159057a83b2c0a5a0863025f833d419ba0a350336803d40fa20af7008d804ec04660b13063782e440422021303ce83b3c0cde03c501ac80c1413360ac4847fc427c188e034f01a680d4406aa005508218112c0fca07e103f180e6410ae0fa9078c83b7c0f3e07d5035e81bf40a5a0863025f833740de20c9f0117823fc109a0ac507cf80f1418560f7104a181b3a11ff06fd025f8218c0fca07dd042b83ea4179e094b01ba81aa409360c2b03f781fcc06ca0da5072483e7c0dea0bf905df41f560f3e07dd03ea8212410c60bcf06e141f560f3e0857032782c4c18de021f05c8808440426079303ea8212c108a08ff06b680f44186e06b7038b8391e06b20fa4847fc087c0f260c6f03f081f8c10ae0ec50355814b4158a08fe86b6c1f840fc60857060b8117c08a606b701ac8281615aa038283eac1f7410ae0bcf04a58370c214e06aa83bdc1f740fc207e306f8835840ef3052d066e4193e0f3e07dd03f081f8c10ae02250119808e416a60df10296812fc19ba0d6103e881d4c1a8a005f008dc39ec1cee008d8426830ac1295005f80f08046c0275005588148410c0896109f03f281f740fc207e301cc8215c1f520f1908658017c0dee06c5037283b9c0d36064f050283f040f52077105ea801540a4e077b067983c8421ee06b105f180d240f320035000380c6c132a0a090114808ac045e0b2f05b880bf41092071104ac832e4152e0215006d82b5c018206d70045802340ebe00e9004e8025c00fe077703bc8017400d207d50122834320ef70055029383c6400be06c5084f83b9c0ee207a9042b8432c1f8206f703e78410c089607dd03f081f8c0732079f04c9800140e9e0b7d0115808bc0ef608fb06b6816d40b5a003504e682de416c60a4b04288213c10c206d7056b816bc01ea0c3103828130c08a60e318217836ae10ea03ec86b6c08ac0a4e0f19036283b9c0ee207a9022581f940fba07e103f180e6410ae0fa906248262c17c6031f018d81b5c0fde0a4b06188257c06ea00f50261808fc093a084d042481c1409ee095905508146c0a260c2d861682b5a11f710250117808ac044a109f077381d3c0dee0005029381b940fca0a05039e827e413ea0a0d078c81b140ee2069b03f081f8c0732085707d482d4c005e0763047d800d4139a007300268019c10ba0861059e802741476082503d082fa211f70f1903628427c1dce0771037b8410c089607dd03f081f8c10ae0399062482f8c063e031b03f78292c06ea00fd007a821341092084b038282564182e0085822982b5a00ab1029002f81b940d36109f03f280e6410ae0fa9050282f541e3206c5077381dc40f5210cb07e08193c0dee1043022581f740fc207e303958021419e60bad0790843dc0d620be303cc83bc4042200350003808a4045e0231011a80b24141207ed059780be416e202fd042481c441532008d03bf8292c01f6005500278048c02060105038d823cc09ba04ed015c80afc078601c1008bc01a419d90055838881cac0dee005500918040c0e3608f3026d813b421f206d6802ac1c4400aa011700c2803a40292071b01e18070c11f50a09818b83b0c0eae0d6c80ddc03d414950085802f81cac1e3206c5084f83b9c0ee207a9042b8432c1f820a05034d81b940dee07cf08218112c0fca07dd01cc83ea40f3e0993000281d3c16fa0229011580b240ef603dd00428009c1412004f003980134008a005b003383a44013a070503d082dd40e22020f00dd82124179e0375035880d9417de0d5880ddc4094078e05ab0584828ec18a601bb0511c0a2c05750a09811a83b9c0fca07dd03f081f8c1892095d018f81c6c149600f5038282dd40e2209e98107836aa010b1025084f8432c00be06f7042b83f040f9e079f04c983b9c1e3206c503d482df40ef603dd0116808940e9e0005039581b940fca0a05039e827e413ea0a0d034d8410c089607dd01cc83ea4005e076300428212410ba086105e780dd40d6207ef03f980d7c06ca0d5903bb8021c002e0be3005b8288c0e220041003382d3415fe09e5051d81c6c087609df02408291a010b1025084f8432c00be06f7042b83f040f9e079f04c983b9c1e3206c503d482df40ef603dd03a780014044a002f03b180b240109) (ReplayFast.packedGroup 2 0x7e3042b80e641e32030302968247c12660cdd05628321c0d7e0321006082f8a06070159058981e7c0fba085706e181cdc06b20bcf05c880844042607d5042281c5c060603808327c1e7c02b208ff002a8427c2086085701cc808941336052704ac80fd4075e0b530327837c40636046304d9812fc10a60a8a84cdc0b2402b208ff002a8410c0896))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73703f481fbc0422021301ba826640d6d099b810f81e4c16120ec503eac118c186d030388218427c00aa079f0327831bc0ef6015905a9803ac043e078d03c9823fc0fc2) (ReplayFast.packedGroup 0 0xad1803a814b417c6))))
def a1 : List (Nat × Nat) := [(42,0xf907803801900c1054826411008003e81c40d0028), (47,0x2c014c070033010006c03081700a004d0248080018009), (66,0xff06e835419a0c105f827012408a), (70,0x3f41f60f907682e01600a904f027010e028), (139,0x3f81f40f60660320108082022010807803200a), (141,0x4001fa0f907a02f01700b00548278138087030817409a028), (221,0x171042013409202400a0030010005), (385,0x7f03e41e00e006403041780a904e026412008804001c40d006102480a0040011), (599,0x1fe0fc078030415e0aa054824010e08003e01c40de0680280080022008), (657,0x4001fe0fa07b03b819e0c104e024811407e), (807,0x2e20f907803801900c105e02a413209004402000e20680308124050011), (956,0x3f41f20d5066830417807c), (957,0x7c83541820bc04381f0098004), (1002,0x3f41f20ec06a830413a07c), (1138,0x7f83e41e00e006082a413c09c04c824011008704001f00e20680308124050020), (1149,0xb883fc1f20f007003201820a9050026412008804001800a003c01800ac050011), (1151,0x1f20f007003201820a9050826411008003881a00c2028), (1186,0xb883f81f20f006a83041780b805a02c01440a004c824011008704001f00e20680280124040011), (1229,0x5c01f20f006a830417809d04c82000f807103401840a0030), (1268,0x14e06701fc0e2057028013c09200e), (1282,0x3b81b40c105802bc1540a604e024811402e), (1284,0x5c41c00b0050024411c088042018009202400a0040010005), (1297,0x17e07f02000fe07d03701780b603e), (1384,0x4041fc0f906a83041700b0054828013208804381f00e206f03080a0042011), (1558,0x7f83e81dc0ec07583341820bf055027012408a), (1718,0x3c01dc0ec070035419a0c806203041540a904e024011808703e014009802e), (1749,0x7603701b60d3066831011804c), (1816,0x3d01d80dc06d83601aa0cd06202300a804c), (1827,0x77033c1600af05502a410e02e), (1851,0x1fe0fd07a03b01cc0e4061030414407c), (1912,0x7f837c19e0c105f827012408a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e103f2801541d46094f07678410c089602030609804a412be07ef01b8820f40eea0845042482134128609ab03ee83c6403320be300c4801d4044e06cb06f0819641be20d1f05a983e1c03da00fd007a8306c0e15022788218112c0732109f002a83a8c12be07ef078c8215c1f5209ab03f181f840fca094f04a180dc4109a0849042281dd4107a019901a480c6c063e0be30004801d403120ecf01018304c0252020100fe80d8c0fba07cf0113808841336052704ac80ebc19120bc7027982b5c0a3a041f020e82a840ebe0bc3022780f7c023a0d8284cdc3b3c0fba094d03a782d4c03da0a5500f0803f401ea019d060b837d2129b0ea703ee81d0c0fc207e307528266c1dd9022788218112c0732109f002a83a8c12be07ef078c8215c1f5209ab03f181f840fca094f04a180dc4109a0849042281dd4107a019901a480c7c17c60009003a806241d9e0129010181f74044a02270118808cc04720b5300158313c130a01e303c581d44183603cd02108049c191210e50776806dc219d0199876780e6408960ea301018304c0252036301b281fcc0fd607ef03f281f740fc207e3042b80d54069a034f00cc81b2c1be206b7073182d4c1b3e0225004881c5c0a420c47029383224178e04f3025d82a840c3b0b27008f41486042200d504a640666069e034d01aa83b3c089602030609804a4040201fd03f281f740fc207e303e78066404420a750293839f419120bc70279812ec154204a701c4804741b060b29008fc2f0c1e4d011d8094806541d12011f008e8078403f20bb881c4c1ee40946034f01a68366c07be0ad7056c820941efa0389030e8148409170d6b0245429d61d9e012903e780884089607dd03a18311c1d4e0c6b01088084c0d5a06a5053a806dc1c750a75810881a8c0f5201290100829d4063e034500c4800d4016e0b050857807cc15a3023d004dc025401350a758767804a4040201fd04cd800140e9e0b5300f682954023201e284cdc08440d4607a903e7842bc1e5e023d083c406660f9e034f01aa83b3c08960c1303f281f740e8607e103f180894045602310119808e4055a0d4705a982c941d4a0d1f05ab81ea4130a0199027882bcc0976029d06188222c063e07b901a2825cc016e0a7505908341a130b07cf06b08065419b5019983f183b3c06aa022506a381f840e860b5305928347c16ae034f03ee83a940896023902938311c1ba607e501a6842d417f20b27044580eec0f9e019900c482c1403c208fd00db806d403360441051e810441c060825058d8227c119d019983f183b3c06aa022506a381f840e860b5305928347c16ae034f03ee83a940896023902938311c1ba607e501a6842d417f20b2701dd81ea40592022b03e782f7c063e0c3108518431c0986023d01488066c2166082505fe842bc13a20a3d047e8233c036e01b5070182d1c1635005588218112c213e07e503ee80e6410ae0fa9078c80154033206f7036283b9c0e52077102968218c19ba070500a981f4401ea0755047f80d44123e079d010f808cc02760ad102328414410a60c36847fc1d540dee00f5033981e7c193e0e9100028351414960355018f8425203330055084f8410c10ae0399078c823fc033206bd037e8401c0a5a091f0431824cc19ba091d006d81bc418de022f0457819ac21ee0be3003b82612115f085701cc83c640d7a091d022580fd4139a00e904c5802d40d9d0199847f8427c10ae039900cc8266c15e2104301cc823fc10ae109f00cc8266c21ee0be300c483c840fc20fa903f181f94175a0159002a8112c115e007700258247c197203c306f881adc0e6e04ed010882c4c046201230090803d40e160ec3082981fb405f207170081823cc0e4108af88218112c073208ff042b8427c0332099b087b80d2406360f2100ac801540fc207e3078c822bc0a4e0959065c82a5c075e039f0703839ee097e0aa88703c1e740d9606b7036e82474165a022f058983b1420a60ecc8457c410c08960399047f8215c213e019904cd843dc0692031b05f181f841f5207e303f282eb409360f2100ac801541c0e052d048f812fc12660cdd0300813dc20a20b4f02ff8214c1096041907cf82b1406ea08af01d1820c40fe604e702fc811021c0f018900ac837c40d6e07370003839e404220717058982dd40462070b05a0c03d40241099b80cc8056411fe0055084f8410c10ae039903cf8266c1092086305e780dd41be206b703f780d94000a074f05f18062400ea05ad032783a440a4e070b05b182dd40b560e0884cdc066411fe005508218112c213e07e503f081f8c0732085707d48266c07ea0075003c8149c0a5a098b05f182574078e073706f881b740fd207ef03908036404c6037500be8212c1d220319038580ffc0e2e0af785c882bd605920b8884cdc1e7c03320159047f801542086044b084f80e6410ae0fa9057a82c4c043e099b03c982d041d8a0af705ba82564190f03ab076642d060fc207e302968247c12660ac502d682cae06420be2857bc1e7c18de07e503f081f8c0c9e073700c4805f41722095d087142bd60f3e019900ac823fc00aa104302258427c0fca0399042b83ea41e32022f011c8438403c20ad103658193c0a4e0959065c82a5c123a00db059581b7215a3085702968247c097e046502eb82d3a0c9f015906f881cdc1d220e790181c1c2c16ea071680ccc056411fe005508218112c213e07e503f081f8c0732085707d483c6406060663086a819e40a5a091f0431812fc12660cdd048e81e7401b6066d0637808bc04720199003b8312417c6031b03f780c8406ea084d05624066601d201e1006180664169d030380ac823fc00aa109f03f281f740fc207e301cc8215c1f521043078c81e7c0606085104248213c10c603750365837840cb20df103f78347c000a0be300c4801d41f0e0e8f07488366401fa0c188181c1e7c02b208ff002a8427c2086085703278266c0606052704ac80fd4075e08e48181c410c00aa015903cf8193c13360b13047f8427c10ae0399018182b4407e9) (ReplayFast.packedGroup 2 0x2110104819ec161e0a31064482f1c0f76061c832cc40a4069e034d01aa8199c0cbe0cf305ea81cfc08960c13033c81f3c0cc607a90330819941d9e022f015682cb40cb2067b0293839f419120bc7027980f1409760977055080e7c0a36019501c482cc20cb302ad011481f3c0f5200d5064d8397c044f0b7f014e406660732085707d48427c0fc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6650225808a40456022d011c830c421b20659829382bca0c3b102903338197c19e60bd5039f8112c1826067903e7819840cca0663076780d34069e0659061a808840cde) (ReplayFast.packedGroup 0 0x16430c8905e3829d617860ad684cdc198c0f52))))
def a2 : List (Nat × Nat) := [(42,0x7c83c01c00c806082a413208804001c40d0028), (77,0x13405a01d00e603c01c00dc06a024), (142,0xf0070033012008003e81c40d20610268124040011), (143,0xff07d03b01d60cf06082f01640aa04f027012408a), (204,0x3e41e00e0064030415209904802201000710308124050011), (275,0x1c0c2f80fc04001f40f406c0350198078035), (385,0xfc058028012208804381f009c04c), (452,0x2000ff07d03c81dc0ec07583801ac0cd06082f016c0b405802a81440a104c8248114061), (581,0x7f83801be0da06b033813c061), (656,0xb804b81e00ae04001fc0e205001b80c005e026), (782,0x7c83c01d80e807303901c00d506103041780b805b02d01600ae0550288142099049024011408003c01c40cc064030814004c010), (807,0x3f81f80f007003201600a0048822010e08003e01c40d006102c0124040011), (812,0x1fe0f907403601aa0c105c01f40ea035), (1111,0xa004001f20d506403041780a90500264110087040018409004101f00c0050011), (1151,0xf007003541900c105c026412008804202000e20680300134048005), (1190,0xfe07e02d81680ae051027010e08003e81c40de0660320090028004), (1218,0x2c014c0880380198092048022810808003e81c40c20500248080022004), (1229,0x7030b883e41e00e807003541820b805b02d015c09904802000fa07103081600a00260120064028010), (1338,0x3fc1f40ec075833c1820bf055027012408a), (1384,0x13405a01f40e603c01c00dc06a024), (1402,0x17107f02000fe076038818409e03e), (1403,0x1fc0f004001fc0ec071034018409e03e), (1424,0x7f83e41d80eb07403981c80d806783081820bf05c02a814409e04e0248114078), (1429,0x6a82e014009f04c822010e018), (1440,0x14806401a00b00500268124010005), (1603,0x7f83f019c0c105f81f00e206f), (1853,0x4001fe0fd07c835417409e04e024811407c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23901128072c11de023303f281f740e8607e103f182d4c1dda0b2504c28374c1a3e04530622842d203970ee705a9819ca00d70ea30142808e406aa0003084f83c6400d606770331819ec030e0f63073c82c14163e06710337806dc04a60bca8035c3a8c0472022501a780d3406aa0003084f81f940e8607e103f180e6410ae0fa9082183c641a8e0b53077682c941ba60d1f085a82d5c0656005500358072c04da0d7d027c80dd4124604fd841e8349a09f307cf03ee81f840fc6035f01b283a941d66041b80c3808fc1f01026d88218427c0fc607e103ee80d54044a0239011982d4c130a045f045683bb400060ea301cc8215c1f5207e501a68351c0e860b25068f80d3c1ba610b5078c82d5c0656005500358084411de09c70164808ac045207cf01e9809b40fd6035f01b280d8c1d4a08f90250812d4151e00d5058d82244011e01b7021281df403ca0b05018f842ca04db109f01e980cac1d46000303ee81f840fc61043042b80e6406ea09230425820f4003210d70250834ec17be08930552823da03970355011282d4c1dda07e501a681f8c1a8e07e103a182c941a3e034f011c8374c216a0b570195801ac042202ad03e78215c073205350780804a40026001700e58380c0e2a0a3d00cd82d7a03970355011282d4c1dda0211009481f94069a07e306a381f840e860b25068f80d3c04720dd3085a80cac16ae022903e781f7407a60ab7041281d7406120923055980d941d4a008f03be81dfc21560eac8094c08a4044a0ba08035c08e41ba60285035a8061c160a0b1f087d806dc04a608de802ac0d64179e083d02508224c112a043b021e8248c036e086f0182812220007109f03f281f740fc207e301cc8215c1f5210430225801541d46037104af826ac129e084d042481fbc0fd60129037b81aa40f32000301a882eb416b60b1107da8170c0b5a0c13065c81bf40dfe07cf0108814540441000380948427c0732005507518257c0fde104302258215c00060be3003581bf4155606010609401ae2086044b01cc8427c00aa0ea304af81fbc00060349018f804a40cd606f705f1801d41dbe085707d481f8c0fc207e504a781aa40f3207dd06d283c640d7a037103ba821240f9e07a9003580884042206ff0293832e41f060af307b2401ae1e320129035e81ea42086044b01cc8427c00aa0ea304af81fbc00060349018d80c7c0cd606f705f1801d41dbe085707d481f8c0fc207e504a781aa40f3207dd06d280dc40eea08490115808bc047202c90618801ac04da04c3037f8072c17fa0a9901088078404ce0345814880afa00070129084f80e6400aa0ea304af80d8c10ae0371041e82124109a1043022581f940fc207e307d480d34069e0003037e814b4097e0f9f0690813e200070129084f80e6400aa0ea304af80d940cd6085707d481f8c0fc207e504a783b7c0d52035506cf81bcc069e079903ee836941e3206bd01b181fbc06e2083d03ba821141092084d08218112c0f9e07a900018088404320211037f8149c1f060af301a283d9407ba0ad9025f82a9c1cd503458354808440dfe052707c181ea4069e034d01aa819ac0dc207e50507827b413ce09e103cc81bdc0c8e0691022581f740e8607e103f180c7c068a0035001980124164a0f2d068f807d401da00eb051e82c1416a2076b052440f760a4e07a903f281f840fc60c3107b280a8415b2029d027e83362000707cf01aa804a40cd60edf01cc8215c1f52109f03f181f840fca005507518253c0d52079903ee8257c1b4a06f7078c81af406ca0371042480894045210c5011c808a4044a034f01aa804a40cd60edf01cc8215c1f52109f03f181f840fca005507518253c0d52079903ee8257c1b4a06f7032381a440dc2036503f981fbc06e2084d04d58410c08960c47085e8035404220b7700f082fac160a0b510047806540336019d088081dfc0de20cef00158305c00060199820d82f7a0253109f01cc801541d46095f01b281fbc10ae03710422821241f5207e303f081f94129e104302258080c02520c1300cc81ca40d6207cf03cc823ec06a20bad05ad816b4197203c70395816ac04220221011480f74004e008a847dc0e6410ae0fa9084f81f8c0fc207e5002a83a8c129e0199035881e642086044b01018304c0e5207cf078c81b140f5207dd04af835641dce012901b180d940fde0371041e81dd4108a08490426819cc000a0e1103888280417c60035047d808840422072b02938273415e60b218077830c211f70f1903628427c0fba039904af83564208607ef05f1802dc089603490773819cc0e9e0c13039481ea410ae0fa903f181f840fca094f035880d9406e2077504a1808940456022d053182d4c138208fb00208130c0e560aff05fe428060ce606b103cc80d54069a034f05a980894012200eb029082cb40e560527064482f1c09e60ad90349c2f0c1541019981cc8410c0896005507518080c182601290100807f4213e095f01b281fcc0fd607ef042b80dc40eea084903f281f840fc60fa904a18253c135607dd078c8066406a20bad05ad82c440692079f0004816b4063e0cb901e3816ac0d260df1035b81cdc0e9e0c29010881c5c1c720b7504ffc03d40e150693818d80c7c0012079f03ee81f3c0d26022104a681d3c11fa0b7504ff808440e1a0c41007a8295a13ff074f035181aac01ea0b6905dc423f6044208fd035c830d40e3108fd863583b820d27102503e7800240312079f03f2808a40462023904b98078417d601e300ca8066c0b7210f1051d816dc088204110500827e411fa0b75034981aac0e1a09ff05bb806d421d108fd83cf81f940c3a0eed035c81c640e9e0c28830ec23f4036a06950875406662052039908218112c00aa0ea301018304c0252020100fe8427c12be036301b281fbc10ae0371041e81dd4108a0849042681f940fc207e307d48250c129e0f1907678066419e60667032f819e40cc20bd503e781cfc0c3a0be301a484354063e031b04cd830d40442066f0108808240cf60a3104ac80ebc1641) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1f06798351c16a60a34815bc0d3c069a07e501cc82d5c18ca0187011f82c7c1c820da901af80ca4074a0e728136c061c160a02b7058f401ae1d46109f01aa808940396022901a780d34000607e103f180e6410ae0fa9082183c6400d60849042e82f3c06ea082501af80d9406c60ea902508223c1122026d033b8198c0cf60661020d8199204db) (ReplayFast.packedGroup 1 0xd70f19011280a140396041b05ab8319404060187011f80adc1c82006b04a1836a20837102903ee81f840fc6))))
def a3 : List (Nat × Nat) := [(1,0x3e41e00e0064030415209904402000e2028), (42,0x7f03e01e00e907003601ae0c805c02bc15209e04b022010e07f03401840ac028), (53,0x17107c03c01c00d806403081820b805802a41440a104f0270132092048022811008704001f40e205002480c0050020), (148,0x5c415c090037014007c030017808002200e), (204,0xd806a834c18a0c104c8258110018), (229,0x110070024010e0600280124060020), (310,0x5e02c00ff07c038010007f03e81e40d0061028012406a020), (347,0x2bf85e01fe0f806082d01520a2050826410e08003e81a00c2049), (418,0x2fc0fe04001fc0fa07603a81b80ba03e), (494,0x7f83f01f20ee076039019e0c105e02d01600aa051027013208704001f80fa07403600f806e0350180090040014), (525,0x2bf04401200870280124060020), (638,0x7c03c01d20c806382a414a068), (782,0x6b22d384b81e00e0067030815c0a204001fc0e206c030817c0b005002100c004c020), (841,0x3fc1f40f907b83b01c80db06783081540a2), (1150,0x5c01fc0f006702b810007103601840a0030), (1279,0x1f80cc03e012408a005), (1280,0xf907803b01d00e607203801b00cf06103041780b805802b81540a2050826412409004502000f0071030014009203c01b80d404c005), (1424,0xa082d00e803c01b80d4048014)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb988023c0e6410ae109f0001800b420920f19082183ea404b20701058982d0c030e021f03e581e3c0f1a0789063781f941722020b01088084c17fa041b047d82d5c06420f6305f18031412f2068705ea81cfc19320a83001a800cc008e002b077b41a1e0d320695034380f4c06b20dfa85fec07b404f201e3015a806dc03560b1f035f81b0c0d8206a301e982626060a0b1a847dc061c213e07e503f081f8c0732085707d48410c1e32041b05ab823ec1ec6044701958257400aa0989033042d0e0e6a0b9101088084c154d0701884f81f940fc207e301cc8215c1f521043078c8089404720285020d82d5c1bc20c6504318061c03c20b1f023281c0406e209430426836bc1d2a0251069241c06213e07e501cc8215c1f520225020d8378420860701069282ca4161303af07a541c060732085707d48427c0fca0225020d83194050a0f1905ab8061c163e0de104318410c04a2025306d780d7c1746037501d182134168e0447047d409660fca09950112808e4050a041b05ab83194030e023f05a48267c1c820ce30571836bc00d708610584400b60006109f03f081f8c20860f1901aa80d34069e09ed003581c0404b204470226800b40d8a0ee7039381ca40ce601cb038d80014040608630112809e41a8a021f058f81c140f26024f022f83a740e55002d882181c0404b2044d0223801ac13da034f01a680d540006109f03f281f740fc207e301cc8215c1f52002d07518080c1f5a037104af8253c18ca0365020d83ad403da0bcb00f0400b620860701012c81134088e006b04f680d3c069a035500018427c0fca07dd03f081f8c0732085707d483c64005a037104af826ac129e094304268336c18de021f055582e8416860bfd020d807b404f201e105e581b2c0e420cd907314336e0fca022501428106c16ae0c65085a836bc19b30255058f400b620521043038080964089a04470035827b4069e034d01aa8000c213e07e301cc83c6411f60cf3020d8089403da02790096800b403c60c45059481ccc1be206cb03908001418810c4583f081f8c0e6a06cd069481c8c18830da1058f423ee0fca085707d482d5c1bc20c65085a82ca411f507018035827b4069e034d01aa8000c213e07e503f081f8c0732085707d48410c0f32079f0767819dc15f6067901ac82f3c129e020300c382114107a0b290250819ec17820e7901c080c26060a066e812cc01ac13da034f01a680d540006109f03f281f840fc60399042b83ea420860259077381c9c0e52067300e580014040608630112835141626021f038281e4c08be0e9d039583744041e0213038081ac204b3006b04f680d3c069a035500018427c0fca07dd03f081f8c0732085707d48410c1e32030901b88257c1356094f03ba81fbc06ca0259010183eb40caa0677035a831941b620d1f020d828d4176e022500f6802440e9e011900f08148417960734812cc1fcc0fde0849042681f74168e0c6f010f82aac17420bfd00c382d0c083601ed013c8078403c60d6b05e581b2c1cc60b1f012a80964184f043b039042f2e1092084d03f081f8c08ca0e9c85a1c2124109a07e503f081f8c1bc20bcb05a142ff61092084d03f081f8c0e66070905e5c117c1d390ba183f081f8c0e6a067b069483bb4180a070d00c383a6c21a601208555c2c4c17220211010981ad40d4606ab00c382aaa168f07e503f081f8c044a0515020d837841663052501ebc234414f103098035827b4069e034d01aa8000c213e07e501cc8215c1f521043078c83a8c06120b290399837841be206cb033c8061c083600050112807b404f2012d009182c4c03c60b1f00a1805ac1ad60717039080f5c06560ae48594c1f840fc608630292823441aee0a788184c40a41d4609ed01a780d3406aa0003084f81f940fc60399042b83ea420860f19028a82c4c061206770331833cc0cf6018707b1842d40422032b002a8198206130ea3078c8410c0732085707d48427c0006035501a680d3c13da0515063782c4c0fc207e3001681cd41a4a06cd069483bb40e1a0187020d8358c1d3601230090809e403c60143007e82c7c0e320c1b0581805ac07ae0c5701ba81c8c0fde043a8016c3a8c13da021f03c781e4c18de0b13003580d3c06aa0003084f8410c10ae0399078c82e440422021305538061c0e0206a3035681aac1ec606af019580f4c155603750491820f4061204a100168224c03da0eb705cc42aae0d5a0f63035780f4c0fd6035f058d81a94036e025107b041c0610ae035905e7821241096084501c080e0c060a03bb062681c5c08160701053c811541b7d0aa7835a81c54154b035904ccc2f3c060a0998828ac1f940fc207e301cc8089404720285020d82d5c18ca0d2500c382c7c1ec601e3012980944216a01b706d480cac087e0c2705d1401ae13da035500018427c0fca07e103f180e6410ae0fa9082183c6400d604470226814540f32079f0767819dc0cc60afb033880d64179e094f010183d8c108a083d033d8128407560bc101c14145613da0355028a81c9c0396020306e3414560f9e09ed01aa81f940fba07e103f180e6410ae0fa9078c82a941d46020304af8253c0cee06b5063281fac0fe60365020d823e41d6a022500f681c54044201e10582808640a290aa584f680d3c069a035503f282654044a0285020d80adc16ae0c65085a823ee1ec60d248035c27b411f6006a84f6c057402b20afa847dc0d3c069a035500018427c0fca07dd03f081f8c0732085707d48410c0f32079f0767819dc15f6066703178197c06b20bcf04a78080c030e0ecb0422820f419ea04a1051a82f04217203830477c0eac0cf5006b83e780d540006109f03f281f740fc207e301cc8215c1f52104300358265404420ea3010180dc412be094f032a81c9c0cee06b5063281dd40fde07eb03f980844186a0219068f8106c0e6a0715051a82edc03da074f008c80784160a051580ca835ac09f30b1b0384404660232018908618295200d7034f01a680d540006109f03f281f840fc60399042b83ea400d5) (ReplayFast.packedGroup 3 0x4781cc8215c1f52109f0001800b42092025903f281f840fc6070106378087c0f26097900238257c1356094f055582e8212f31029010f81e4c18de07e103f181a1c030e069506798106c03da027900968078403c609790431811941d29097986b58061c16260df1036583b14000a0b1f00918050c02d607170390812b411f704e505cc41a560fca07e103f18378404320ce28343c1f840fc6073303848086610c610968023c215c005a1049000183c642086039907d48427c04b20701010f81e4c18de0b1305a18061c008e0d2505d081b341dda070d033d8106c1096000500f6809e4025a0bcf00918078c163e06b900a1805ac188a0b03010c81c6418ae))
def a4 : List (Nat × Nat) := [(22,0xf007003201820a9050826412008804001c4092028), (35,0x3c01c00d506403041680a904e026412008804001c40d006102480c0050020), (53,0xd5066830413a099), (140,0x8883601aa0c104c825811008403481840b20490120030010005), (268,0xff07e83b01aa0cd06082e01600a004e024811407c), (300,0xf807803801aa0c105a0288140099048022010e08003e81c40d00610280124060020), (388,0x15e090047821c09c010), (491,0x4001fe0fd076035417809e04e024811407c), (636,0xf8077037819e0c604701e009c04c), (650,0x2e20fe07c03801b00d506082d01520a204f027013209004382000d00610280124060020), (835,0xff07c03b01aa0c105c02c014009c04381f00f004c), (842,0x57f07f83b01aa0c105c02c01440a004e021c0f804c), (1143,0x1820bf05782400fc010), (1149,0x3fc1dc0de06b835419e0cd04381dc0ac04e), (1220,0x77037819e0cd06302bc10e04e), (1228,0x3b819e0b805802bc1520a6044021c05c028), (1270,0x1820a104c81c40a2049), (1362,0x1dc0cf05c02c015e0a9044021c05c028), (1363,0x3e01dc0b805802a411008703c013805c028), (1365,0x2e00f807803801680ae054829c10e08003f81c40d00610280130092020), (1412,0x3fc1fa0c105c02c014009f), (1428,0xff07e83e01e00e906a83201820b8054827813808804381f00d0028), (1432,0x3fc1fa0ec06a830417809e04e024811407c), (1441,0xb803f81f00f005c02c015208804382000f007103781a00c2028), (1443,0xb883e01d80e006c03541820bc05a02a414409e04e026412008704001f00d00610280124060020), (1509,0x1fe0fd06a830414a09e04e021c0f805d), (1534,0x2220f8077038016808704001fc0f206f03401840b0050027013005c020), (1555,0x7e03d81bc0d806302580f8056), (1568,0x2f014807c0320100079034017c0b0057028012406a008), (1570,0xbc05201fc0f806b032016808704001f80d005f02c0140092011), (1644,0x17807c02000f206802c015c06e035), (1645,0x17107c035816c0b4051027813809004382000d00580280124060020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1043078c8078c01060bad087b82f8c081e0a7d04a881b341dda0723058f8001c1b41095180d581b0c0e1e0b1f05ba8203c20a206e381af841ca081f04470126806ce081e06cd058f82c0c02e2043b00d98120c0e31040f873c806dc0356043b01298224c163e0951055d409360fda03d300cbc3b0c081e08e28041c215c005a0351082480a4c030e023900f182fac03c202850118808a40006109f03a181f8c07320fa9082183c6412f20a7d0622806ac036a10e3036181a640dc6064d05a48065c1d220b1f0327833e42162024d01288203c10c6075d01af80ca415c6103f004182ddc0d5d097980c381f940fc207e3022380cac12ba000902dc816dc024605b1021d81704163e02710366802fc1cf206bb04a8c1b0406be08d5817d8254205270231042b800b406a2104900018427c0fca07dd03f081f8c07320fa908218195418ca0735068f828d404320293046a8400421ee0be300258048c024200f5038483b0c20a607ed059780be40e2a083d0081812840e3e0893047fc111c11e508d5810c800a41d220075009181c2417c60b750195812160e2a0309808181c7a0527021903f081f740caa0a35039a808e40462104900f1839e41f4e071502238237416ea0c5d05a081c220433018900be81134008f08dd038f400b60006109f03ee81f840fc60399042b83ea420860f19001684124008e06c5077381c9c0ce60771010181e7c11fe0705003580c240526048504ca8087c0e520793010c412160ce60ee703a7800140e4e07e503f081f8c10ae03990112808c4050a08d5009182c7c090a071b012a8095c0dae085f81d282e8a090b0727058f81f940fc207e3022380cac02ea04e501ec810f412ba043b0208801cc133e04850412832e410be07288149c011c0ce6079f000181c9c04060f1903628215c005a1049084f80e641f5210430395825e4162602110149425e60e560673077381d3c000a072703f281f840fc603990112808c4050a002f046a8048c163e025101278094c0dae071b019482e8c1a9a044701ec80e8c11d708f30388423560ce6044d065781c060306095d038d40c260ce6079f077381d3c000a07e503f081f8c10ae0fa9001580894132a0b13010f81ca40f260863022f83a540e560dd10149c084c041e06b1055281c42008f08570016841240006109f01cc83c64008e079d03cc81e7c1d9e0677033180d64179e020300c382124108a083d065c82dec1a96067b033282f040172038106f380c22008f08570016841240006109f03f281f740fc207e301cc83ea420860f19002383f341d46020301b88257c20020655063281fbc1a3e0be3051a82edc0312007503a783e1c005600fd007a807b4183607088023c215c005a104900018427c07320fa908218011c0526006b018d842540d2a08d50142831bc043e0ec5033681c040a4a03f4846ac0e642086031b077c8218410ae0f19046a81834197206630338801dc01860ae305578199211ab0399082180c6c212a0ef9078c820440cc6067b033882166049e0b1e8408c410c0636085701cc80fd400ea053505f1832141365069583f281f740fc207e3032a819dc18ca0709068f83a441469029388148011c10ae002d08248427c0fc6039907d48410c0526099506378087c0f260701030681a5419e5070183c98215c005a104905898000c213e07e103f18410c07320f1905a18061c08aa06cd033d834a40e1a0c05003a82f8c15c6032b03f781b7c0e460375005c8212c155e0c170140831ca08ab085701cc82e440422021301cb819bc154a066081cbc410c10ae039901fa801d400f2053505f182b8c10c607e9019581fc40fde032101e380dd4108a038107d781abc0d5606ad0411806ac1f79029380168427c0fca07e103f180e6410ae0fa9082180a4c072e060d033c8218c0a4a0f4b056b83a4c08aa0a79049f824f40a1b04bd05df40e5e050a002d00018427c20860399078c81c04030e03970366819ec163e007505f182b8c06560c09036f40e5e0e0201870142808c410ae002d08248000c213e07e103f180e641f521043078c8143416ae0b1f01288093c04a60daf01af80ca415c6039705d1801d40096085901d1819c402460825022380f641975050d88148061c050a023901188215c005a104900018427c0fba07e103f18410c07320f19068f833cc07ea0075029a82f8c15c6032b03f780dd4109a084b040782c7c0d86050d00d582a6a101f0251012781b520e0302930164808c410ae002d08248000c213e07e503ee81f840fc6039907d48410c0caa0733033b831940e6a0863003a801e41a3e03c705f182b8c146a0bb7019581fbc0db6071f07d380dd401b2017d0131824540572084d0425821141d2200fd01088084c1ada07088149c40a4050a002d00018427c0fc60399042b83ea420860f190149818340cee066306798061c047e099f072081c020c1b085701cc801d400f20be300c0832e205270285042b800b420920003084f80e641f521043078c80a4c030e060d05ab83494047e099f046a81c0615c60dae8306c40a40006002d042b84124052601870142808c4213e07dd03f081f8c20860399078c8347c19e603f5003a814d417c60ae302848141c065607ef01ba8212c0a1a023f0231839040dbd050d831e81b0c146a0bb7048a83a441d2e06be8231c08fc11aa0427869881b52052702c90118808ac213e07e503ee81f840fc60399042b83ea420860f190364819540cee0c65039a81ea407ea0075003c8347c0a6a0be305718218c065606db01e381c7c01b2017d046580a4c1e690047842b800b420920003084f81f740fc207e301cc83ea420860f19012c8011c00d6031b077c8109c18de07090336835840d7e070300c38001416a60d63074d8048c04f201e300b582c7a084f039908218427c06360ef90430801ac101e081103f281f740fc6085707d4808940472041b06f08338c1366046304758214c109609ab01ba8271c135207ef01b182f8c09420a8f043c814341516042702808183408290047878c8011c2085) (ReplayFast.packedGroup 3 0x535836683bb41606099f0121803d40876043d039b81c3410de0413043183b0c17ba03c7017c83baa081f039901a883be40636044705f18061c10ae02510129810ec087a01b7043781074091206bb04cf8103a0913035f05d182b1c200604888207c1f740fc207e3036e83a940d4a0863007a80844153203c7036880aec10620295848782f7204ef07e103f18410c10ae0399078c8204407ea0075003c814d417c60ae3043180cac0fde032101e380dd4109a0277036681c8c19b206de813bc203c163e0277036181aec192201ab006c837a403d20295048782a220107029300c380a1404720231042b800b406a2104900018427c0fca07e103f180e641f52))
def a5 : List (Nat × Nat) := [(22,0x7803801900c1054826412008804001c4092028), (35,0x1f00d805c028013209104381e00ac018), (65,0x17107f03c01c00c806082a413208804001c40d006102480c0050020), (203,0x3c01c00ce06402c014009104702200a0010), (217,0x17807f03e01e00e907003601ae0c605a02a4132096048822010e08003c81c40d006102f81600a0020), (268,0x3e01aa0b8050026412208703c01840b2049), (294,0x7803801ae0c806382c0140091044021c0a0010), (315,0x2fc1780b003f81f00f007003041520a004c822010e08003c81a00c205802800a0042011), (329,0xb883f81e00e0064030415209904402000f00710340184092028), (330,0x3f41e80d506682f013c09c04902280f807b), (388,0x1f00d603c013c092047), (459,0x7f03e01e00ee07003041520a004c822010e08003f818409c04c01700a0042011), (519,0x17e0bc03f81f00e006b835418c0c105a02b81520a204c825812208804382000fe07903b81c40d006102b012408a040), (531,0x5e01f00d605b02000fe07903a01a0092036), (554,0x17007f03e01e00e006082a4140099048022010e08003f81c40de0680308130050021), (561,0xbc03e01ac0b604001fc0fa0790340184092035), (578,0x1f00d606701e0092047), (580,0xfe07b03801be0da06b83181700b7054826412c091044021c0bc036), (646,0x3f41ea0ed07303541840a2), (666,0x17807f03e01d40d806b835418c0c105c02d01600a004e0258124091045022010e08003f01e40ee07503401600ac0490228100032010), (774,0x7f83541820a9050026411008703080a0042011), (842,0xf807803301900a2048021c10007803881a00b0049), (881,0x5c02dc1600a9046822010e028), (896,0x7003601aa0c205c028814009904902281100790300164092018), (1031,0xd605b01fc0f2077), (1032,0x7f03e01e00e006082a414009d04c822010e08003080a0042011), (1068,0x17807c02000fe07903401600ae035), (1071,0xff07b03041700b7054826410e036), (1130,0x67831816e0a604c8244110087), (1141,0x7f03d81c00d806b833818c09e04b01fc0c0056), (1151,0xfe07b03801ae0d5067031813c09904b01fc0ac04f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1051040082aa206230727010180d440fc207e303cf80c44050a0995064f8087c0e52070503c98218c00d610968188c1c9c06a20311039380d44031a05ad04cf832e40b8b08630394405d60006005103938080c1e3206c5084f83b9c0ee20857001680d44209207e503ee81f840fc6039907d48410c0e5601750790843dc0d620be3010880634018a0007001a82c4c1bca0285050481b5c163e07ed017c82dc4049e0d8d0388823fc0e3501758001801440e4e0203078c81b1410ae002d01a884124213e104301cc816fc050a01750188c2f8c15c6032b036b81c6c01720c0c80bac215c213e002d01a88412400a2000303938080c0b7e0285011883b9c0e9e0005078c81b140ee2104301cc80634006a0175074883184133e0311059780c4c0e0a05af039482134180d05bf83cf82c4c193e020f017dc1c1404330b750388405d61dce000503938063402460b1f02d880944156606d68028c00b406a2109f042b80e6400a2079d03cf824640732005103cf8427c0fba002d01a881e641e760003079081ad420860857087b82f8c018a0187031d81f841f5207e303f282eb41d46078503c181e0420920743078c81ae40432004b002282a0c0476024100ba82c4c172210af03568318416ea00f50355405d600a20781084f81f84005a0399042b83ea406a207e303f281e7c175a0ea3000181f740f320f3b079081ad4208610f705f1803141e32018703c1841240432004505418012c0d720f9d03538271c0f3a0231014280b2402460121058f805d4081d0219835c81ad421f60f63017d81abc088e024d056382acc06c606a501288020e163e0abb014183ada00a30857001680d4420920003084f81f940fba07e103f180e641f521043078c801441f9a0ea3010180dc412be09ab04a782eb40caa0c65042481fbc0fd60365035a8347c17c60b1105db828d40b5a074f001a832e4078e073502d58084418520e39038a803d416ea07088028c215c005a035108248427c0fc207e301cc83ea42086008300a080144132a021f03c980a4c04320f2101c3814941e960a7907498138e063603978400826ca070f0b1304ca81f940fc207e3076382dc41d99021980418215c005a035101cc8427c2092104300a08014405260cb900018265418de021f03c980514030e078d058983c640b5a05d305f182b8c0fd207ef01ba8211409c60219006d80eac070e06a3062a807ba070f00c30074807d404fe01e102e680e5a04330b1304ca83d2c070e02188271c0e640fde095f019080cac208607210381801ac1651029385898265410ae0849043182f3c04330ec505ba83b32028b0687003581c2202830351042b80e640c1a0bc88028c0a140472023100418215c005a035108248000c213e07e503f081f8c07320fa9082183c64028a0bad087b8271c17c6018900f08078c1ad60141002880a4c155a0ea1010c81aec03de03a505a483d2c0d9502198142808c40fca07e103f182c7c133e00c500b5809bc024602430003837c410c60525023280862052706c304cf803140e42026f04318149408ca0c91010cc30741d3100518142808c4088e024d005f810ec02de017100918014404e100bf82728138c163e0271005f81aea0283039901a88215c21ee0be300c481f940fba07e103f183ea40caa0c65068f828d418ba01230090803d401fa0709040183b0c20a6046103f682cbc0e2a084d00d4805040e3e096f00b4c111c156901458142808e404620083042b800b406a2104900018427c07320fa9082183c64028a018700f08078c1ad60169010c80a4c17c60ae303f780dd4109a0849065c81734072e00bd835d802f418190397858f8030c04aa026f07e58090c151606dc8149c0a1404620351042b80e641e3205ad000483a84197201230424816c402d60b2f055982c7c0d75021981a88410c10ae0399078c81b0c04320be3057181fbc0daa0375005c83904109a084907e58090c1972072102e682a2a0433035102d68267c197208630390405a606a207e503f081f8c0732085707d48111c06560ef904ae80c6c0b5a000902db832e402460849042e80f6406ea0441020882b5c1bd50145811c808c4044a104903f281f740fc207e3032a8319404320d1f00f1828d4176e074f0748800c40246070900a283e3a01070857001680d442092109f01cc8020c16260c6f00b480a4c1e4205bd05c8808440d5a0b75035540a4e07320857084f8000c005a0351082482c4c16861043078c800a400ea0be3057180cac0fde0375041e8352c1782024b036681c8c0e1a06df05ba802e4195207188125c2e440422039680b4c0e6410ae109f00018020c005a0351082482c4c16860187063783ea420860f1900b483c8421ee05bd05c880a4c049610e282dec1c340d721053061940a4e16260211055582b1c21f5016980c3831bc06a2104903f081f8c02d2108b05ba80a4c0a6b0d290391836dc0e31029385c881c3c04970f6300f7405a6030e03510824826540c9e0863010f81e340f120793063782c4c0fca07e103f18111c06560ef904ae80c7c0b5a05b50004816f40b6e03c700b481b341dda070d06028031415060fb9007e8200c0b7e03ed05ee810bc0b8a0877042d8228c0826050080b4c087c0f9a07cb03c781e340f120c6f058981d0c17220211010582ff40062074d0010807bc018a0a8300b4808ec0506027b01408078c013a097300da81dbc1b7101ef87c881afa02d30b1f00628092c04a202b500f1807bc03e601f7002b8027412e60769067481dbc14dd0083842b800b406a2104900018427c0fca07e103f180e641f521043078c808c404720285016480a4c030e0083013b82eb41e4210f704e382f8c00ee004b00268048c0242026f013881eb402d20175020783bb40e4600f5045a81c3420a607188207c09c40fca074303f081f8c10ae0fa9040782a0406be06c3034c819340d5e037504cf8212c0eea083d039082c440fda0b71017e83dbc0e1d017581cc80d4417c60187042b841240fc207e3022383be4049a0175018d8103c0a69) (ReplayFast.packedGroup 3 0x55837d81bdc1e3206bd02e681bd4088e032b00288015418e206a882e6c05fc1ec500558164808940dfe066b03cf83b940df606f7032381a440dc20f19035e81d0c062210bf00c58015206230285011c81bec0dee0f63073c8078c163e06f50379806dc04a6017582238237a00ab06ff033581e7c1dca06fb037b8191c0d2206e103ee81d0c089a017f037a801440d520d73010881bcc07a60019049182acc06c60da50128803541d7202b88028c1f940fc207e3002a8253a005b0003084f81f840fc61043042b80e641e32002d01a88412400a206c5077381c9c04060175018883c8421ee06b105f181e64031a00c5001a83f2c1eee072901218218c0a4a0f4b060e80e7c075e))
def a6 : List (Nat × Nat) := [(22,0x3c01c00c806082a413208804001c4092028), (40,0x7f03e01e00e006c035c1900b805782a414409e04b022010e07f03401840ac028), (42,0x1fc0f807803801aa0c805c02a414409e04c824011008704001fc0e20680280120050020), (65,0x7f03e01cc0e006c035c18c0b604b02000fe07903b01a00c205802b014006a020), (94,0x5e01f00b605a02000f206802b8124082034), (95,0x5e01fe0f807b835c16808003c81a00b0019), (160,0x3fc1aa0c105482641220880438184050021), (162,0xff07c03b01aa0c105c02c014009904381f00f004c), (180,0x6f036c1ae0d5063026412c056), (186,0xf606f035c1aa0cf04c825810e056), (247,0xb405802801220880438138098034), (268,0xe006682c0140091044021c0c004e), (293,0x2e00fe07c03c01dc0e006082a4140099044021c10007f03881bc0d006102600a0042011), (329,0x170078030417a0b8054828012208804382000e20680308140060028), (381,0xe00580280122088043818009c04c), (392,0x2e20f807803801aa0c804c825810e08003f81c40d0058028012006a020), (451,0x17007e03c01600ae051028012208804382000e20680308140060010), (459,0x1fa0d50500274128091), (519,0x17807c03c01c00d606082e01680ae054828012208804382000fe07903881a00c205802a01400840380140084032010), (625,0x1fa0d50500274132091), (666,0x3f81c00d6067032012408a04001f80f20680308124040011), (734,0x3f81600ae050024411007e03881bc098010), (735,0x5c01e00e0058028012208804382000fe07103401800a0011), (738,0xe006082f40f8060), (742,0x3e01c008003f81e40d006102b814006a020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7001a8062c0282031703a783ee4185200f501814062e2086109f01cc8215c1f520003002a814ac05da02e10173805bc123e03c304308212406ea07ef022580d24049a094b075182cf40cf203f500c54093601da072080b7c410c08960003017380b8405da015901cc8215c1f52109f002a814ac0fca07dd03f081f8c06aa035101a680d3c01e2067906f881e7c000a074f00b783a8c06e2095f04a7813cc09e2084d042482114107a036501b18398c0d6e0bc7056c82a841f060bc30704405be10ae1043084f80e641f520003002a814ac05da02e1007880d3c069a035101aa8062c0e42032b00b74062e213e0159000180b840cf2079f03f280e6410ae0fa906f08106c025a00910112837c4000a02ed0821801540a5607dd03f081f8c02fa0915009182fcc01fa010d008183664031601ff84288213c10ba0aeb060b4062e0e2e07e103f18410c10ae039901e28245c15b203b3035b8114c08fa018b01ba807ee109a01e78425823da031707eb01b282c6c095a017f85d48088a02df109f01a880d5402b2000301708215c2086039907d4801540a5602ed0078819e40f3e07e506f08106c025a01ed06f880014069e034d022580b9c0fba07e103f1839f41ea2049b024e812ec178e0b2300b88048c17e6012101ec8366401fa08a700b9805bc020601e7038b81184162a0d9a80b9c0d3c06a2044b05fd82a3408160411020b80fac109e0ad880b8c112c0312017d007682f7a01e3034f01a681f840fc60863025f82aa401df0823056c403b6089607e103f18215c073204d1085483d440fe6041d01ba810fc109200ad823d82b6200ab07e5042b80e641bb2002d077381cac059a02db016981ca40e4e0863025f8112c123e0cdd05a780d5406a20afb0382811940f3e000503e8803d413da0c788016c0b8405ce02d7039b81cd4188e091e8001c427c0fba0399042b83ea420860003001681bdc0df6005501a8803b4015a00ef07cc82584137e07ef042482f8c0b5a0cb88077c0e6406a21007037d83c640d7a07e503f081f8c10ae0fa9082180344175a10f705f18062c018a0fcb037e83d2c075e04e30594402b610ae039907d48427c0fba002d037b8015406a200ed08038000c0df607e503f081f8c208606ff0327800b40dfe085701cc83ea4213e07dd037b8015406a200ed000181bec1e3206bd005681fa40656032903f781bd40d9e037500bf802e41bca0845041e81aa41a960bc101c0403b61dca0f8c8056c3c64005a06bd000181bec20860399002a80d4417c600c5037b8062c0dfe109f080381b840fba085707ce83f2c0dfa08630056801d400ee0f2101e381aa41bca0211036783694162603a3014282c7c1502040f01298111c049a0ac7047981bca015b06f70188839e418de0cc6802ac000c005a06fb037b81a440dc20f19035e8427c0fca07dd03f081f8c0732085707d48410c0cd60ee503cf802b400aa060d006883a8c1af2096100fd807fc137e094f036781fbc06ca084903ba81aa401720be306cf832e40196018b03d28181c165a01f50078803b401d600ef05f58078c17e20e5f05a8835ac0dea0013077c807141382023b0539403462086060d03cf81bec1e3206bd042b80e6401a20be3057180cac0fde0321036781bd412be0375005c805fc10960fcb037e82eac165100d183cf81bec031600c507e581bf410c6052507a5832e4123a09c501d983b54045e02430637830740de100558056800b40cd6079f07728000c0df606f7084f81f940fba07e103f180e6410ae0fa9082181bfc00aa0ea306bc82584137e094f036781fbc0fe6036501b1821240d520251054c8193200ab002d037f802b40cd6079f07728000c0df606f7078c81af4213e0399042b83ea4208600d1019580ca4064206f503678203c00aa017f005c82c7c170e028503e881154162500d1837f819ac0f3e0ee5037d81bdc1e3206bd05f1801d40316005502e680c441cf206f50589831bc0de603d3010981bc409020cbe8056c00b40cd6079f07728000c0df606f7078c81af4213e07e503ee81f840fc60399042b83ea42086035501a680d3c00aa02570751835e412c201fb00ff826fc129e06cf03f781fac0fe6036501b18213410920845041e81aa401720d9f0379811340d320171005681bd404aa027301418078403c60d6b006881f3c169202210378826f4163500d185e581bf2015b0ee5036781af40df600b900b881e7c0dee0647034881b84088e047f012a809cc0506027d00f082fac03c6017300d682a1c015a0f830068802540a4a06fd03e78066c0413022101048343208ff047f03f281f840fc60a8d021d82adc08260975041282c9c09c10171837d81bdc0472028500f1835ac04e6025500b881bd20d3307e103f18090c047e0eae8226c1b3c0d7a07e503f081f8c089a017f037a82a34156e0413041282c9c111604e1847083df204af039908218215c1f52109f0001800b406aa034d002a80d3c0cd6079f077281bec0dee0f19035e81384050a0257019580ca40dea06cf0343c02e4155d04e183f081f8c132a021f037e81e4c04df086305984095e07321043042b83ea4213e0003001680d54069a005501a7819ac1dca06fb037b83c640d7a07e103f1808e4050a025700c58031403c2099f013781bf404860525023282b0a04af0285011c8089407321043042b83ea4213e0003001680d54069a005501a7819ac0f3e0ee5037d81bdc0c8e0691037083c640d7a074306af81a1c0d520d73000c81bcc04ea01e3058f835ac02e206f5012a8095c10be06ce80b8c111c02e203d30572409d60df607e503ee81f840fc6044d00bf82f7c0dea047f01e982adc0882043b049182094083204130270813941b4a085d005c809d4047e06fd05df83a720d0f07e503f081f8c06b20bcf04a780c1c1246083d044a8352a00ab066b03cf83b940df606f703f281f740fc207e3037f801540c9f0ea306bc82584129e06cf03f781fcc06ca036303548094401aa064d8724838fc0dea063b80db83bba00ab06ff033583b9400a9) (ReplayFast.packedGroup 2 0x3082180e6410ae0fa9084f801540a5607e503f081f8c05da02e10173805bc1f2e073301a680d3c04af0863046880f1414f2039f0452824f403170a8f0554405be000602e101768056420860399042b83ea4213e0055029583c6402de03c305b18247c19920849042780ecc1be206cb035b82cbc1296037503b881e641d4607ef01b282f8c0312))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb7f050580c0e140e0acc816dc112c1e3206c5077381dc40fca07e103f180e6410ae0fa9038d839f41ea200ed024d8127409860cc1082e800d4074a027d861881b5a02df) (ReplayFast.packedGroup 0 0x41b07a9037280f14122e039f01d281ac40dae020d03bb830c41442))))
def a7 : List (Nat × Nat) := [(1,0x1e00e0064030415209904402000e2028), (22,0xfe06082e016008704081c40c2040), (42,0x7f03c01c00d506082a414409904382040e2049), (86,0x8003fc1be0d706082f016009c04c8248114040), (104,0x1fe0f807803201820a9050026411008704001c40d00610280120050011), (118,0x10007f83e41ae0d506082a413809904b025411008703c0158080028), (119,0x4001fe0c105e02ec16009c04c8248114040), (120,0x8003fc1fa0f906a83041600a104c821c0f8040), (183,0x3c01c00c806082a41320880388184092028), (184,0x2000ff07c835c1aa0c10548270132096044021c0f006102c8124080028), (185,0x8003fc1f20f507803b01c00d706a83341900c606203041600a104c825812408a02b0140098040), (191,0xb804b81e00ae03881b80d005001f00c005e026), (197,0x2000ff07e83a81cc0d506102e814409e04e024811407c), (243,0x3b01b80cf066831014a04c), (253,0x1b80cf066831014a04c), (255,0x3c01c00d506683201880c105e827813809204802280a004c), (260,0x2e00f004001c80e206c03301900b405002100e806002f011007803800a), (262,0x63509a04001fe0e006103041780b805a02c00fa07103781a80c004001a80ac048014), (294,0x2000ff07e03e41aa0c1054827013209604a822010e07c03c0158080028), (299,0x2000ff07e83541840c105c02c01520a204f027012408a04401f0080028), (311,0x1fe0fd076035418209e04e024811407c), (314,0x5e01fe0f806a833c1900c1054828813c09c04c825811c08804382000d006102c812006a018), (318,0x2680e005b02d00e806001e00d4048014), (365,0x26810007f83e41c00d506082a413c09c04c825811008703f01e00de06002b0100078028), (385,0x3811a241c0060), (550,0x1fe0e6072035419e0c806303041780b605a02a814409e04e026412c08703c81840b2048), (575,0x7f83901b00d706a833c18c0c105e02d81680aa0510278138096043815806e035), (797,0x1fc0f8073035c1aa0c605b026412c07f03b01840be056), (835,0x17807c02000f2068030815c06e035), (844,0x3fc1d80c8060827813808703c81d4090035)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e303f280e6410ae0fa906a18347c146a06f9002a81cbc0a5a0863025f82f6418260c2b085382d3c1126049f07cf81c1c08ca079305df82dac09960e6e802ac000c0e62109f03f081f740ca207e303f280e6410ae0fa906a18347c146a0351033a81d3c0df2000503928393c06aa1043022583c640d8e0771016780154093e037104af8253c0fde06b303cb8106c03da03c1008c803c601ea00ec802ac3c64000606c703d481cc40df2109f03f081f740ca207e303f280e6410ae0fa906a18347c146a0351033a800140e4a0e4f01a780d542086044b002a803c4066a032b019481fbc0e3a06d9057c805f41ba6084900f6807cc03ee0b53079a8307c122a0bf303cd81e5c098600fd038380f141dfa06b28078c000c0e6206f9084f81f840fba065103f181f940732085707d48350c1a3e0a3501a8819d4000a0725072780d5401e20055000181c9406a20675072780d3c2086044b078c81b1c213e07e103ee819440fc607e501cc8215c1f520d43068f828d40ee2071d016181e6c0f2e06b301ac82f3c129e084d042482114107a049b01e2831340822041701e981fb406fa0bf902208222c10e20873055c40f4e108a06b30398819d40e9e06f9000281f741246038101ec80f4c17ea040b025b8228407de041d852980492082f031f001a8330207df084b0426803d401fa03ef038340b0e204a0f19000181b1c0f520725039880b3c213e07e103ee819440fc607e501cc8215c1f520d43068f828d406a2067503a781be4000a0e4f01a780d3406aa1043022582e540e7e069d03738106c03da02c304268212c078200f5007e81d140e0e0c1700ce8114c14be01e50412828ec034e01b507bc40f06146a074f03b8829541f0e10c28188c03d401fa07070182c114c085d02c381a880d540e4a0675072781f940732085707d48350c083600eb004881c740e6202cf01a780d342086044b078c81b1c0fba07e103f182f3c12960375035981fcc06be036505fc81b6416460f71016180f1410ba0825055b81c4c05b7001705f740b0e0db201ed039281cc4059e034f01a680d540d3a0faf03ae8216c058601e100f183c3c033601b5073340b0e0d660731006a80284058606c703d480b3c0ca20d43068f828d406a2067503a780014069e0355022581dc403120bdf018f82954186200f5026181c1c09ee08a701338390c0e260b9b025480afc05720f5301458297c1ce10055800181cc40e4a0351033a8393c06aa109f03f081f740ca207e303f280e6410ae0fa906a18347c146a06f901dd801540fd2032b03f781c7415f20dd30422807b416a6079700b7c0e140d650055800181cc40df2109f03f081f740ca207e303f280e6410ae0fa906a18347c146a0351033a800140e4a0e4f01aa8015401e3017d06e9807b403ee0b5305838048c0f2e010d035980d641345005581e080eec00060725039880b3c06a20675072780d3c069a035508218112c213e07e501cc8215c1f520d43078c81b1c0df207e103f181c7400aa037104af82f94129e0845041e81fac0fe6036501b181b640d660bf9006a81e5c11160b27020d803c405860267072181c4c156e08250467813fc1146089f07b480af200ab0003038e80eec0e62072501a8819d41c9e034d01aa8410c0896109f03f280e6410ae0fa906a183c640d8e06f9027680154108a036b007881e5c0d66038503f680c1411e607128078c212c109a071d039280b3c0df207e103ee819440fc60d1f051a819d4000a0771020d807b401460cc100c483e1c1a6e00ed807e8306c0e0d00a380f681c94059e067503a781be4000a031f052a803d401fa0707060b80674083201e500db82f4200ab04ed038e80f0407760f19036381ea40e4a0731016780d440cea0e4f01a780d3406aa1043022581f840fba065103f181f940732085707d48350c1a3e0a3503b881a74179e0375035981fcc06be079705fc810f4087606d9020d82c8c164e041100db8035403da02c300508209403c601e503ae8210c0312019300cd8399c119e0bdf00098298409fe031f053b80af40146009c8001c427c2086085701cc8000c00aa06f7017680bbc05c202e7001681bf40df600f1048f401560006109f03f081f8c0732085707d48410c00aa052b00b7803b40e4e0203078e81ca410c60e9f01a680d3c03ff0b29046880dc4109a0a788076c05bc00061043042b80e64089601ff0111803b41d460371060982124139207288111c3c7405d210848076c07fc2086044b00b78000c0732085707d48427c00aa052b03f281f840fc600ed03948218c097e0f4b05a780856073e03af046b403b610ae01ff08248410c08960f1900b781b14213e0ee703b88000c07320fa9002a814ac0fca07e103f180b3405c609c907a782d8c10a208490427821840d620ad705978252c06ea049b024e81fbc17c60349001a803b4030a0223018b83ee401ea00fd038282dd408a6071101f68085410ee03df0438812cc19ad0223833983ee401ea00fd086d81c1201db00ed038d407fe2086044b084f805bc1dce000301cc8215c1f520055029581f940fba07e103f180d54069a034f04f682bec0f3e000503a78088c03fe0ea301b88257c129e04f30609813c4109a08490422820f406ca036306ac81ac41542072905e383e0c05c60c29056c82f0c0e2101ff842b8410c213e000301cc83ea400aa016f011182bec0f3e0ee704f680d4406aa0b53009680014069e034d029581f840fc601ff019581fbc0e36095f01ba82454109a08490425803d401fa070508538305c0e520453017182b620447052b078e80ba401e2072880ffc0d3c069a10430225805bc00060399042b83ea4213e0055029581f940fc207e300ff81ca4097e0c1305ec82ed4196901ff881280e6410ae0fa901a6805bc0d36034f05658277413c60afb03cf8427c1dce09ed01a880d5416a6012d0050808940e9e0005078c81b140ee200030821801540a5607e503f081f8c0f9e02cd017181ea404460a65016d8245401ea00fd03a281c1403fe020d83e3808340d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x417008c82d4c160e0797035980d64179e094f01838126c07a5011980018427c0fc207dd032881f8c0fca0399042b83ea41a860d1f051a81be40cea000503a783c640d8e077108218105c18c200f50383803f40e4a01ed0050804b418360c31009182cbc0db203d90559401560006072501a8819d41c9e034f01a68410c0896109f03f081f740ca2) (ReplayFast.packedGroup 0 0x2c383f181f940732085707d48350c1a3e0a3501a8819d4000a0e4f01aa81dc42086))))
def a8 : List (Nat × Nat) := [(1,0xf007003201820a904c82200e2028), (42,0x7f03e41e00e006403041520a104c82200f0028), (81,0x2220f607803b01c00d806a832013209604a824011808403f81f40e00560280090040005), (118,0x16007803801aa0c8052824010007003081600a004c0248114040005), (120,0xb003c01c00d5064029412008003801840b00500248114040005), (140,0x2220f0070035c1900c1054826412008804001d00d005802800f0050020), (183,0x7802f81600aa05302380e002e), (255,0x10007f83f41f00f006a83201820bc05c02c015209e04e024811408804381f00d0028), (262,0x18d426810007f83801840c105e02e01680b003e81c40de06002000ac048014), (266,0x7f83f41ba0d506082fc12408a), (273,0x3e41e00e006082e01600a004081e40e2060), (353,0x1fc0f907803801ae0c806082a414209904b022811008704202000e807003401840b004901e00d405000a), (365,0x12e05701fc09e03701800bc04c011), (386,0x7a036c1b00d50690334188054), (392,0x3d01e00db06c03541a407002a012408a005), (480,0x15502220d806a83041320960480228110084028011006a0300100044014008), (489,0xfe07803981c00d706402c014c0a504b024011c08804381c00d00500170090028005), (523,0xd706a82e013208804380d402a005), (526,0x6402100d0050024811808802400a0030010005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77042b801541f7e109f037c80e640a4e01f90821818340fca0fa906a18106c03da0be300c482c141ad607e103ee819440fc60d1f051a83c640d8e044b000280f0401fa00f501a480c6c025a012300f8805c4020601a500d680434167a0ddb00b9407c60e3a00a381ec8265a00ef0857000181c9400aa0fbf08218112c1e3206c7084f81f840fba065103f181f9407320fa906a18347c146a0771037c81cc401460fbb033a83c8421ee049f035982f8c03120007001a80fbc0e0e0ec3082982a140fda0b2f017c81c4c109201b1010d807c400ee03c3027680b3c020603ff80a480536029a01228167c1c4c0e6208f3038e407c60e620857033a8414c0e26021b0392806c41d8607ed054280b3c03e2010304888374a07df00f507f3407c60e3a0857033a843dc0e62072507618414c165e02f903898212411e601b1010d82a6409ba08c68051c000c0e4a073101678215c00aa0fbf078c81b1c213e07e103ee819440fc607e501cc83ea41a860d1f051a81dc40df21043000281d3c0146049f01b88257c17ca094f03f781fcc06ca06d9035982f8c0f2e0189001a801d401e201f1038982dd40e0e09af007a8065403ef0a5704ab407c60d6607970392806c4004201e300f882fba01e30725003a81be4031207e103ee819440fc60d1f051a8106c1f0e01ed00784028e213e07e103ee8000c0ca207e303f280e6410ae0fa906a18347c146a074f037c800140e620725002a83efc2086044b078c81b1c0ee200a300fb801d416b6098b04ae831240fd2032d03f781b640e3a031f057c8098c02fa01ab06308212c01ea0319038380ffc1212071280fbc1be4000a072501678215c1f7e02c7038e805f41ba601f705f98048c0e0e010301e9c2dd40e2502c783a781be4000a0857039283efc0ee20399019582374082e01890630803d40e0e0b750389806c403c601ed00fb8048c0b620021001881e5c0d66029781ac82ffa00430021000b82ac20147109f03f081f740006065103f181f940732085707d48350c1a3e0a3503a781be4000a0725039880b3c00aa0fbf08218112c1e3206c703b881a74014600750031801bc00f2098b05f182574189206d903f780c840e3a031f018d82be402fa01ab0630821341092084b007a803f4078e0707060b80364033a045300f482094058e075d046580a2c1ccd00a3800181be4213e07e103ee819440fc607e501cc8215c1f520d43068f828d4000a0725039880b3c00aa0fbf08218112c1e3206c7014b81e6c0f2e06b301ac82f3c129e084904228126c078603c705bd813b4075a06d900518374c04c601ab00f680b1c05720b0705fa80c1e060e03808051c212c109a06b3037c800140e62072507df81dc40fba071d019583be4082e03d3005180c1c160d0297884f81f840fba0003032881f8c0fca0399042b83ea41a860d1f051a81d3c0df20005039280b3c1e3206c703d4801541f7e1043022581dc40d3a041b00f68374c0e3a032b077c825740782031b00c4803d401fa0b0500f083c3c0232070700da8066c052e0c1b073382994179e011b83bb81aca00ab109f03f081f740006065103f181f940732085707d48350c1a3e0a35037c81c942086035501a880d34069e067507278001400aa052700fc8046c0e5e0863025f8234419ba0cb5049f81c1c0f2604650161c03d418f1011b884f8000c0df2035101aa81c940cea0e4f03f280e6410ae0fa906a1801540a4e01f9020d802840fc207dd032881f8c1a3e0a3500028410c08960f19036381dc40f52011b024f8257c17ca0af303f781b64025f0f3301e04046e1e320003036381ea4213e06f901a880d540e4a0675072781f940732085707d48350c00aa052700fc8106c025a00a100f681f840fba065103f18347c146a000501a780d342086044b03b88046c02fa0171048a83ba4160a07f1019481fbc01fa0745038380694035a01a900b981b6412be0af9038983c741862049d04268211409860e80808dc3c64000606c703d48427c0df2035101aa81c940cea0e4f03f280e6410ae0fa906a1801540a4e01f9020d802840fc207dd032881f8c1a3e0a3503b88410c0e3a032b020b8046c025e01fb811f830c203f3079b03cb81acc179e01a384248245a02e30003039281be402fa0f19036381ea4213e07e103ee819440fc607e501cc8215c1f520d43068f828d40cea074f000281a742086041b0774807b40122012d01e081c1c160a0123007e81d14034a0d6b00d6806a4021a071300b98068c14be0e6703ae8209408a601fb03898215c07320b2f05e7805c406e90173800181c4c0e4a109f037c81f940732085707d48350c083601ed0582835ac0e0e0091034e81f840fc6104300f08306c03360b2f05e780dd41cce0171855982c6c0d66036503bb81b64095a0e508097c01540a4e109f03f081f740006065103f181f940732085707d48350c1a3e0a3501a8819d40e9e06f9000281c941c9e034f01aa8410c08960f19036381dc40e3a0e7d07a88105c0936049d025d8130c1116011b061880284025e0a5105a9803d401fa079b0383805c4114e012301ec805ca02370399036c80d7c01db03a50577401560006072501a8819d41c9e034f01a680d54213e07e103ee819440fc607e501cc8215c1f520d43068f828d40df21043039880154030e02d5007681cbc0a5a0863025f833740e0e00f5008d8078403da01f9055f82d4a01db0003039881c9400aa02d5037c8061c213e07e103ee819440fc607e501cc8215c1f520d43068f828d406a2067500028393c06aa1043022583c640d8e02c3078d80dc412be094f03f781acc0f2e041b05a5807b401da03c081bec03f4183502c3802a8000c0e62072501a8819d41c9e0355084f81f8c0fca0399042b83ea41a860d1f078c80cd40e3a032b016140cd60d8e023f03d481c9405aa06f900c381f840fba0651051a819d4000a0db706e981c4c03da01f300fb82c1c02460f3506a681b6205870f19000181b1c00aa023f03d481cc40e4a02d5037c8061c213e07e103ee819440585) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x725030683c640d8e07a9042b83efc0fca0fa906a181be4083600eb00b880ca40fde06d9057c821241972095906ed802d419550171884f8000c0df20399003b8149c03f21043002a81c940c1a085707df81f941f520d43020d802841e3206c703d48112c0fc207dd032881f8c1a3e0a3503b882f8c006a0171024f82f9415e60ffc80b8c000c0e4a) (ReplayFast.packedGroup 1 0x5ce093e0fb901f7803f40e0e045301f680f7c10ea0b23025d80c4202e30399084f8000c00ee052700fc8410c00aa))))
def a9 : List (Nat × Nat) := [(16,0x3c018c0a904b0244110087038013c02200f), (42,0x1f20f007003201820a90508264110028), (59,0x3f81f20f007003201820a904c82200fa028), (81,0xff07c83781b00d704b021c0ac047), (118,0xff07c835c1820b805b8298132036), (120,0x15f81e00e006a832014a09004382000e005001a80c0032011), (141,0xf005701c007602b), (151,0x55409a04441b00d506082d0132096048022811008403a014007803701a80c00480200088028010005), (166,0xa783200d0058028012408c008), (184,0x7c83c01c00c806082a413209004401f4050011), (185,0x1f20f007603a41b60d806a83201840a905102300e005802a014009202400a0044010005), (209,0x4001fe0c105c02bc14a040), (248,0x1fe0f907803781b009604381c00ac047), (251,0xcc04201b00b804d02481100480140088030010005), (252,0x8003fc1e00c105c02a411008703800c4050011), (253,0x13405a01f40f203c01b80d4048014), (331,0x31815e0a904b0244110087), (353,0x6602400d805c02801340920300100044010005), (355,0xf007003601ae0d506403041520a004c824411008704001fc0e006801a8080022005), (359,0x3f81ec0f0070036019c0c604f02580e0056), (387,0x7702c015e0aa053021c05c00f), (410,0xaa80f007003201680a904c824011008703f81f40f2070034015c0a0020), (446,0x16007803801aa0cd064029412008003081600a004c0248114040005), (489,0xf006682c0140091044021c0e004e), (503,0x19006802c014009a0490120050010005), (511,0x6703200dc06802f01600a004f024811801c008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93905c540c461b660d39069a401561b82000900ae81e7c06a6091d022483a6c1a8a012306bd83bec120603fd06cb8083c020601070589836cc044a022f02388119c16a6005504e640b1e063a031b029880d4c0892018d00c2836cc01e2021b06c283d44083e0968810dc0b64059a01af863d8355a01e3018506d98013c0012015d03cf80d4c123a044906a2835ec1df60457048180ff412b6047102338365c1b0a020f058980894045e0b53058382734001e0055842e836241049005186e0829ec0012015d03cf80d4c10ae039902fe8062400ea0c7b04ce8355c10a2084f0170826541d360d4501128048c1af60b5305838386c0e960d8903f34000e0732085707d483c64213e07e303f081f740fca0003039281be40d8e065106a18347c146a005503968061c00a20fbf0078806bc0656032903f7843dc0e3a06d904af82be4000a00b90102821241f6e0ca9071780692035f00f1042b8000c0e4a005107df81be400aa072d00c383c640d8e109f03f081f740ca207e303f280e641f520d43068f828d40ee2104305f18001c006a01af0102835e406e2095f07dd8253c0db2084903f980d9406c6074f02d6801d40d660fb7065c81cc41c8a01ff03898293416ea01b1807a81c1a035f0f19000181b1c00aa072d082180e6400a20be300628427c0fc207dd032881f8c0fca085707d48350c1a3e0a35001a81be4000e00f1039283efc030e077101f7804640e0e072f05ba801ac10c608ad022f81c4c1f6e0e950398806c4035e0f21076181acc0fda02f9054c8086c11b60253012780b3c05070447038e406be10ae072507df81cb400ea05cd038e8111c058d00f1842b8000c0e4a005107df81be400aa072d00c38427c0fc207dd032881f8c0fca039907d48350c1a3e0a35078c81b1c208606750002803c40fd2032b03f880ca40fde071d036c8257c15f200b90102821341092084b041e83edc09420ca90606838bc17820713014180a040e0e0b1b0090806bc01fa0c1900f4403c600060675042b81c9400a20fbf002a81cb4213e07e501cc83ea41a860f19036381be40fc207e3082182f8c0622020501b88253c109206b307db81e5c01e10311878c8000c0d8e005503968410c0732005105f1803140cea0725003a8427c0fc207dd032881f8c0fca085707d48350c1a3e0a35001a81be4000a0fbf00c381dc41f7203ef007e81c1c00d6011903978218c115a045f074a8305c10960bcf01ba81acc0fe6035f01b181e5c03fe02d580f68106a023307a9016f808fc150500518001801540e5a0f19036381be40e4a109f082180e6406aa035101a680d3c0cea0d67008c81cbc00a2032b03f781c7412be0205059481cc404e702d502e6401460006011903978218c0e4a0351033a8359c069e034d01aa81be400aa072d00c38427c0fca0399042b83ea41a8607dd03f081f8c208600510102835e406e2095f04a7821340fe60363035981e5c083601ed0598807fe0db2072d039281cc405aa025100f1806dc035601f5877781c7200a30003008c81cbc10c6034f01a680d4406aa0055084f81f840fc60399042b83ea4208600510292807fa00a306f903f081f740ca207e303f28350c1a3e0a35033a800140e4a0d6703968061c1e3206c7039880b540b9a071d0223801440d66079704a48106c0e2601ed013c8078c163e0483012982f3202330003037c8427c0fc207dd032881f8c0fca0399042b83ea41a860d1f051a80d440cea000503928359c06aa005503968061c1e3206c703b88410c0f5202df011f807d402320329036c80956017201f9860581d14150501f5833a81cb41e3206c703f081f740ca207e303f28350c1a3e0a3503b881be4040a0d7904a781b640d6600b903cb8106c04f200a10139830c404aa0171820b81c7202330003002a81cb40e4a02df037c8427c0fc207dd032881f8c0fca0399042b83ea41a860d1f051a80d440cea000506b380d54030e0f190363805c40232071d06db81c4c035a041b00f6809e4025a0c410582406b60f2e01f9035980eec06b20c8e808cc3c64000606c7002a81cb4047e0725016f81ea406a2067506b380d540df20187084f81f840fba065103f181f940732085707d48350c1a3e0a3503b88410c082e0119054182d4c017201f9036c80eec1b1d0171878c8000c0d8e00550396808fc0e4a02df03d480d440cea0d6701a680d540df20187084f81f840fba065103f181f940732085707d48350c1a3e0a35082181cc4066a071d022380144023206b3003bc1e5c16a50055878c8000c0d8e109f03f081f740ca207e303f280e6410ae0fa906a18347c146a0771037c81c942086005507df801dc0e5e052d0431833740e0e00f503aa805c41f760675087b8127c17c601890003805ce006a0c6080b8c427c0fc207dd0001819440fc607e501cc8215c1f520d43068f828d4208600770397814b410c60cdd038381d540df200f5002a8247c0e4a0fbf022583c640d8e077101fa81e6c028205d702d68304c12ba0c49024f81c74063e017d07dc405060fc207dd03f18347c146a000503b88106c1f0e0a550098c0c7c18910077842b8000c0e4a005507df8410c08960f1903638427c0fc207dd032881f8c0fca039907d48350c1a3e0a3503b881be40f52007700b883eec0cea0f21087b8127c028206b305f180624000e003501f781c1c1d861053059781c4c10920f37065c81b641bb607950596807d402620b050091835ac035201f080b8c01dc0a4e0f19000181b1c0f5208570392801541f7e104302258427c0fc207dd032881f8c0fca039907d48350c1a3e0a3503b881be40c1a000503a7807e402e20173019580ca40fde071d036c8257c15f2017d024f821241972095906ed816b4016a03b301d58312401d206b3018f803ac07de0b5900d2c0f4c0e0d0173800181be4213e07e103ee819440fc607e501cc8215c1f520d43068f828d4000a05270392801541f7e1043022583c640d8e077105f180d240312003502d6816d406360cb905b1821441092084f056b805cc1295) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x900ae81e7c10ae039901a9814c4123a0449002a801cc00ce005b063d826741aae0851042782174132a0231009080cd41d2200fd06bd8115c1c3603ed03fd81f9a066b0dc1053d805740f3e0d5704ca808c4024602ad011281f3c066a0d8907608041c02160d7b06cb832c41b65033586ab8387c0fce068d032180c4402160103070a8365c0536) (ReplayFast.packedGroup 1 0x103037500408126c06cd035186e08057408920e9b06a28048c1af6045707078256c1b9d033580288370414f6))))
def a10 : List (Nat × Nat) := [(1,0x7803801900c10548264110028), (40,0x7c83c01c20c806082a4144099049024010c08403881a00c2019), (42,0x8003c01c20d506403041700b004e0264124090043021010007f03881a00c005801a8080032011), (59,0x8802400a00490178080022005), (64,0x1f20e905c02d81600ae054829014408804300dc05e028), (120,0x2000f007083541820b80580270132092048021810808003881a00c005902480d4032011), (140,0x3e016807d03c81a00c205801c00d4048014), (152,0x6c03541700a004c821c030015), (160,0x57e06c03541700a004c824010e050024811006a030010004401800a), (184,0x3c01aa0b804c822010e07002b00d402a005), (185,0x6401a00b0050024811006a02400c8030010005), (210,0xf0058028012208804381c009c04c), (214,0xff078033c1820b8054828411008703800c4050011), (215,0xe106082e01600a004302100f8040), (216,0x1e00cc038012408a005), (250,0xfe07c03c01cc0de06a831816c09904b01d80e0056), (252,0x7c032016808003c81d00d0058028012407803801a8090010005), (255,0x5801fc0f807803981c00d506302d813209603801600a0020), (269,0x1c20c105c02c014008604202040fe071), (298,0x7c032016808003c81d00d0058028012407803701a8090010005), (313,0x1f00e003f81e40d006102b814006a020), (321,0x1e00d906a82640e0056), (355,0x7c83c01c20d506082e016009904a824812008603881a00c005902480d4032011), (362,0x2bf05841200870280124060020), (392,0x3841b00c305d027012c0920450218108056), (410,0x1f20f007083541900c1054828813809904b024812008604202000fe071034016006a019), (424,0x8003fc1f20f007083541900a004c824010c08404001c40d006002c0080022008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xedb0135813da09db081503fb8208416a60dd506c4836b41c4e000102558104e1c9a0b06819ac0d4c0669017b8430821740a620353022481f9c09c209550259824bc1fd20323041383c0c09560bbb030c824b20047102500ae81e7c06ce086308218000c0102005104248213c10ba03a506ab82654059202ad011a808c4045e022d011281f3c1e320f23070f80e6410ae0371024e8126c06ea0861042381e4410a2053101a9811241afe0fa906c28008c0fee0637032280c9c16c60e290209801b401ba0061051d83864053602bb07158117402f60495025cc11cc1b650413878c83c8c1baa0f7101b0c36b415260d548193c19140ff6082106c28355c1e46038d06aa83c0c1dae0aa301bc841fc21060137844181eec09960413025c80a3c0a05002380ae814c406a6044903f381384125e036100708037400460323019280c9c1aaa0db3049882ef20047015d03cf814c406a6044904128244c1d160b8b024a83e8c1b2e0ed9023681d4c041e014900a58008c026e09a481b0c1e7c08920f7106aa80c8c06ae03610489836b411f20df88270c20a4071a0825048983554092a092502338320a074b015d029880e6406a6044906bf81f7c063a0bc5056f8318c1d1600090489820a4064a0b63064e835141d360e0481b3c014401020003029880d4c2086044901cc8215c1f52036706e083dcc1076097100f58126c2016037481b3c1e7c00a200810001814c406a61043042b80e641e32015d00f583c8c123a046104ca808bc139a015d03cf8410c000600510040807ac08c20995015681f3c1e320f23029880e6406a6085701e4820a408920d7f0631826ec06ce03a501cf812cc1dae0969022c81174083e0b5f07a8412ce12aa04a984898125208c3053101a98355c08b20cdd074540d9e204a008100288057403d60d8508218000c18c6031f01a980e6413760857029883c641e46091d070f80f241052099d006d81e7c08920d7f07d481f3c132a022b011680ab406ce006d00708018414760461031b81914148e0e1904ef827941d7a073f025481dd4012e04c3011f8335409ee0e2b01c88099c1aa904a9842b80e6400060353029883c6403d60f23048e82674079200db08218112406e2037506b28126c071a0ff906aa83c0c1dae029d01ae80cc40986023f00558099c09ed046181158215c0a620f23048e80f241052099d006d83ea40fce0865043f821ac087a037503ba8025c098604610123810ba08c302ad011981f3c0f3e0457049c8244c08b20d7b04ab80a6c073a00f50709410f6071a0d550781824941d0a0c8302288230a06cf022f01128215c0732000301a9814c41e32008100ae807ac1e46091d04ce80f2401b6079f0821811241afe0fa9007483dc401860d5501c880e34074204f701ba836b4083e084d0425837541d160b8b03f3836041c3501eb8001814c407320353042b80f241052099d0821811241afe0fa903ef80c741ee6083b05e28318c0936037507458178c071a091301ce80d9a00a300810001814c4073203530821811241afe085707d48014405da02e1016b83e8418f60b63032d837cc10920861037781cdc1052037101ba8126c1ef5005180408000c0a62039901a98410c08920d7f042b83ea41e320051079c829ec0cc6066b03348199c0c5e065f018e83dcc10760bc5048e8056418c6049b024e80dd40cda003f0307817f403120fc503e88267416c6067904278217410c20f8b06418065415be0ecb04128244c19ea0e750519836f412ed005180408000c0a62039901a98410c08920d7f0028837040c9206e103488191c0e82031d05e28318c0de205fd003a83d7c133a0b63068f8218410520f108028c02040006053101cc80d4c2086044906bf8215c1f520f1900288318c1376031d0791810f403d600790585832841992084901b880dd409360f0280f5c215c073203530298824741c9e079f02248118410a2084f042e8218c1aae0fc303e782c64044a0231011c80ab416a60483075d836240fce04810432821ac20aa03250413807ac12ee0db30217806a409220f148241c061c03b2017d04bb8418208c3085701cc80d4c0a62091d072781e7c133a03c9079b818ac0bc2082901d58355412360dad05ec82cb419160d568028c393c073203530224835fc0bfa018900288002400ea099d041d83a6c20b60120821ec40941c9e079f00408000c0a62039901a98410c08920d7f042b83ea418c609bb018f80c741b0a0461021e8018c00de00790585828ec18f6084906ab83f0c06e20375058c8126c055a02c9083784132087b085701cc8000c06a60531048e8393c0f3e00810821811241afe0fa9021e821441092084f042e8218c06ea0d5707e481f3c163202250118808e4055a0b53075d836240fce0481082a80c941bae01ea8240c1f9c1226086504358415408f709770217410f610ae039901a9814c4123a0e4f03cf8410c08920d7f07d4826740792043d0315835540722038d01d082f6409ee037506d68355c0986084d042582c641ae20225082a8423208c30d85042b80e6406a60531048e8393c0f3e10430224835fc1f52018700ec805f403be0db3019783554087a085104238212410ba086301b880dd41aae049b024e82c641ae20f03011780b2409860f71027b82d8c086e04dd02658036406f2037705c4824b42105043d8298826741ee2022f0734831bc1aae03df866e835ea01030003029880d4c2086044901cc8215c1f520f1905f180d24063e031d07918370414f6091d03cf802041d46020301b88257c13b204f30609821240eea0d5704ce80f241392007301ecc036c071e102a8040c410c0006035301cc811240692031d05f1835fc10ae0fa900288020406a3021b06c280b1c1092086301b880dd41aae049b017180cd619420fd88163c086c1b0a053104e480f241aae0c2f028b832b201030399042b8410c000603530224835fc17c60349078c80c741e460dc107d4829ec00a202c7000480c6c0a62033506c280d4400e6099d06508332410920d5506d68020406e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37504318218410ba084f03c881e7c00a20081000180d4c2086044906bf83ea41e32015d01d283c8c1aae09950112808b4046a02ad0011805ec066a03b902768038401ba007306ab81f3c02ba053101a98112407320c6301358334409a6035706d9836b41b920e8b022e8107c16be04f68135c11241aaa0f03076b80d74066209690268802ac083e) (ReplayFast.packedGroup 1 0x2387d481e7c06ce084904278218410c6037101ba8126c00460dc1037e8402c063a0bc5056f81f3c132a06f10745808cc0ea60e528011c0e6410ae0367042480dc40936))))
def a11 : List (Nat × Nat) := [(17,0x2000f907803841b00d506403041700b0054828013209004402181000710340180050011), (40,0xf907803201820a904c824011008603881a00c2028), (64,0x7c83c01900c1054826412c09004402180e2028), (155,0x7f03f01f20f407983681ae0d505d02c80fe07d), (189,0xff07c83c01cc0e106a83201820bd054829c14409904b824812008a04302100c0050), (245,0x3e41e00c806082f015209904b824011008604281800a0028), (355,0x1f20e106c03541820bc05c02c014008604202040e2060), (403,0x17c07f03f01f20ec07303901aa0bf05d02d01540a7051025c12408b043021010006c), (410,0x3fc1f20e607083041700a704c8218108040), (424,0xf907083601aa0c105c02c01520a004c822010c08404081c40c0028), (432,0x1600a9052026411008604200d805c028), (492,0x7b830417e0b4053821810808003a01040780350180090040014), (495,0x10007e83e41aa0bc04302100f804c), (521,0x2200ce04802181080500100044010007), (542,0x2000e607083601aa0c105f82f01700a7050027012e0920450218108060), (560,0x1f20f007083541900c105e026412008604201f00c0050), (573,0x17c07c83701b00d5069031010007d03601700a803c), (576,0xbe03e41d80e106c03541740a204f024811808a043021010007d03601840a803c), (577,0x17c07f83e41c20d806a830417008604202000fa06c030816409203c), (596,0x4001c20de06c03541740a004f0248114060), (601,0x8003fc1c20d806a82e814009e04e0248114060), (604,0x1c20df04302100be056), (624,0x4001c20d806a82fc1740a7050027012e0920450218108060), (630,0x8803fc17c0a90520270124090045821810805002480c0040011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49501998119c042f0b8d04124061606020fb080a5c0e6406a6085701e4811241afe0f3903f3821fc1fbe043c8066c0e6406a603f1042b83ea408920d7f079c81f9c0192087f029883c641e46091d05b680d24063606010060806140792084904278217410c60acf01ba824d402960d57020081684009600e9010b820bc05fe049506d683c0c083e00cd06e54085e089204b301878361415260bd306aa406161e320f23006080e6410ae0fa901a9835fc1e7207e7043f8247401b600e900258052c102e039d01cd83c0c06ea084b049a80c540b42040101874032610ae0f3902988267416c60849042782b3c06ea09350013c10041f65002588218000c0102002301f880d441b820f19079180e6406a6044906bf8215c1f52079f00ae8009c10a2084704248213c10ba0861043180dc406ea0d57024d81274132a022d011880ab40592018502d680ee40b8e0c6305b680c7c0b4e002503fb80c6417ce040106bd8365c0ea6000106c481dc4000a01ba8000c0004020e000f052c400960b4e05c702eb8370402ba079f06ab82654055a02350119808c4045a07cf01a9814c4123a0e1f022481f9c1fa608850346800941af603230192820ac104e07530670835541e060db3024a824a4016a05c9049c8107c1db6040101bf80a6c027a04f7011e809141b2e021702ec81f240baa0103025b802ac14d605dd0064831fa030b0d5703e783c8c0a6203530224835fc16c6033500c280c9c09c1018586c28355c0f9e0dc100ae80d4c0a62091d0224835fc16da034900048170c0b5205ab00a5820840fee0815032280c6408020d9704da8083c030a0495022e8107c0832029b027b83c2c0b82038f009180ae41aaa004307ad406160b8605b9015c8121c0b8205b704c0813da02970dc103f380c44030a0123008183f541b2d002788218000c0046008101f88370402ba079f042b80e6406a60531078c83c8c123a03510224835fc133a03c902d68175c01b60c6305b6826ec063e05a704148009c104207f703fa8207c0ff207fd031b819142032031905f38277408020d7b06cb81f440ea60c9f0115808b4045e0233015680b24029607750531814ac1b0a020f02588125408b20d57067080e420a57053101a980f2410520449079b8246c1caa0503820f813da07230d97041480c7c01b605d703cf83c8c1c3e053101a9811241b0a020f02588125408ba041f014d813dc051a0289070b80e440baa0a1b07d780ae41ee205c903b3813fe00da0d088258c36140bae0f2302e780ae4090e05d50197813dc09570d550248c130c1861043783ba83c8c06d6038d04ec83f8a0297102504148169c01b605d7078c83c8c1c3e0399042b83ea406e20375024d8171c071a0d550781802d4075600e900558361400da006102ea828ec148e0bd9027b8277c1aae04c304f28385c0539002782988215c0792082904ce83c8c123a0fa903f3821fc087a037504268212c0eea002705628355a004f064303468036c1b82015d03cf83c8c1c3e07cf04ca808a40456022f0118808d4055a002501cf80e7407360d8506d683554165a0211005a830c400da0027003080274048a008b003f80294026b0ced0715400960f9e086b04328172c1b82015d0298812cc104a091306c283e8c1716049502178365c1db205cf0233825dc041e014b0560836cc026a0025048a40fc60a62039901a9811241afe085703ef80c74107607ff063180d2406ea003f01d2816b416de0317020081684104e0c75018780f241526085d043080d9c066503a582988267416c6085d04308320c1052036784128244c1185008180118000c06a61043042b80e6400a2026b00408370204d702ed0170806ba01030159042b80e6406a60531078c8410c00a20f23048e811241afe0fa9004083ce4201a07e703e88219410d6026b043182b3c1aae0491083880654055a0977062c810ba04d71043002880e6410ae0fa901a9811241afe0f3903f38219c10d6087f0432840340a620f19079182474133a03c903ce818840bfa0c6f063182db41376022b011680c7c1052026b01ba8212c0eea0315018b81004092205a5021780c3c09860fe48135c178401b6061701c68320c1aaa0f030311802d41d0a00ab0233818a408850081842b80e6406a60531078c8410c00a20f23048e811241afe0fa903cf8177c0b7605d105b6831ec133a0b6306ab82144108e0849042782174105207cf04ca80dc406ea02ad024d81274090203350193401460a620353042b80e640fbe031d041d81ffc18c6037502fe816ec16c60b6f018b810040b460c748011c000c0a62039901a98410c08920d7f042b83ea41e320081001183a8c06e2095f04d583dcc109a08490422820f41e460dc104ce80f24123a0203006d820a4071a04f302788304c1aaa0899025d8355c016a0f0303e7827240756035d01ce80de41b0a108301338191409ce09130492810dc015604950151818840901002380408000c0a62039901a98410c08920d7f042b83ea400a2002301a881f7c063a0f73041d82f14093603750135819b40cd6015300f583a2c10ba08630489819e41f1603668135c410c00060051001180d44063a0bc503ef802040a62039901a9811241afe026b03788055c03d60e8b042e8218c122606fd041480d9e05c60b6281a8c0d4c0892085701cc80d4204d7015d00118014401020003029880e6406a610430224835fc0fbe031d041d82f1403d60c6307458213c10ba086300048244c08ba0adf041482d8c05c600e70376835bc0e1607d107894008e00a200810001814c4073203530821811241afe085707d483c6400460f39053d8198c0cd6066703178197c0e82031d07b9820ec178a091d06318126c06ea066d00a981f4403d60e8b04238213c10ba086304898117415be067907c580c8c064a082b041382d8c1d920665033882ccc1fd2079d02f2806140be2021f01bf808c4046602ad0164812ac096203f105fb825b40536067b0576833fc0f6207c900994008e00a20003029880d4c2086044901cc8215c0045) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44906bf8215c1f52008101f88370406a20025079c840340fce015303e8803240f3a021f0117808c4046a00cd00a58213c10ba08610567824d40802082706cb8244c0966082500c2812541b0a0ed9023683d7202970399042b83ea406a6044906bf83ce40fce03c904148052c06ea084b049a80c5408020d9700c280c3c0742039d06aa8244c124a) (ReplayFast.packedGroup 1 0x40c12ec1aaa0f0301d580ea4073a037901bb83614210603170133819140ba205ad02738244c1ff60b6c8012c008c0006053101cc80d4c2086))))
def a12 : List (Nat × Nat) := [(0,0xb8821809e0490130058022007), (17,0x3e41e00c806082a413209004402180e2028), (18,0x3e41e00c806082a413208804301c40d0028), (19,0xe106882fc14e091047822810c084), (40,0x7c83841aa0c1054826412208804302140c2028), (64,0x4001f80f907b83d41d80e607203841b00d506082fc16c0b0055029c1440a004c824812208c0440218108041), (154,0x3f81e008003f81f40ec07103701b00cc064028010807c030011007803800a), (165,0x4001c20d506082f015209904b82441100860420180050010), (194,0x12208f043021009e00f), (267,0x3841b80da06a82f017409e04c824811808a), (309,0x1c20c105c02c014008604202040e2061), (435,0x8003841b00d706a82e814009e04e0248114060), (466,0x7c83841b00d506082e01520a7050025c12408a0430180080016), (504,0x7c83841aa0c1054826412208804302140c0028), (539,0x13408003e41c20d505f82e01680a9053829412e08604201e0078014), (584,0x2680f907a835416803c01b80d4048014), (597,0x9a03e41ea0d505b02d010c08401e00d4048014), (639,0x5501a80b404101d00b8056022010807802200a), (641,0x10007c83d81ba0d806a82e012a078), (661,0x7f83e41c20d506082f01700b004c825c12a09204301e00c0016)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x459025f837fa0113015d01188112406a6053103f080c0401b60597004483ebc1046075d0199834a41dda06b90391824541d0600f5038c81c3408ae0b8a8199c1e9c0f9e015d0116808940f3e07dd03f080ccc16ae063d035d81a8c0d860d1f020d8084404c60a3505db80384194600ab03a78334a0667102503d381f3c02ba02c90156808cc0456079f03f2814c40666006d00708018414760097004e8130c047e024503b7813dc148e09df007c8111417160477022b811741342029b06ee8279c143a0a150236c099c16c904458243806fc0386070e807cc277c055a02330116812541206045d04d080a6c1bba028b04f38287418a60a15006481cfc00fe0c9a8044c1e9c02ba023101158112406a6053103f080c0401b6058302bf8152c0aca0589062680e7408a208b7074582e2c092a086f0438821cc08da056702ca802241a520eed036681b7c1fae0915007c830c4079a04058261810ba0113056d03d3805740592022b02ba81e7c11ea03e901998022401c20ae081f4c1aec0d8206c301d4c083c15d9008982c8815c40af207a702b78150c0592022d0115815040fba07e102cf815dc0ab20555019980384012e04c301238163409ee042f02b980fa4079a056902af802241d4a000507fb402260af6059b02ad8155c0a8a0a950133803240b1e02b900448154c0a6d03338117808940fba07e105a983dc41d49021f806681e7c003e002303f08000c0a62039901a98410c08920d7f042b83ea41e320be301a481804063602ff01998257c06ea084901e480c04043e06ff016c81114193e06a9037880ea41df610a70202826540df9021f82988215c079207e503f08087c074203a301cd8244c104a0b8b024a8119c1afa035186c58248a0667060103f0814c406a60449042b80e6406b203510354811140dfe030101e4821740665044583cf80b6404220c9f058980e460de20163077d40d4606b2035f03f0814c402ba021f042e8218c07720325017180b640e6e033384aa80c9e166a04b28192c1e7c1626099500e783b3406470c0304814087e0fca07e102988215c0792021f04e480b64184a030181cf80ebc0965021f81e48036c02ba007303cf8327c043e099503bd81e3416a600eb04e6843f401d102ff803981f840a62085707d4808bc05fe0375042480f24060206bd048e80c8c139902ff8117801cc0f3e07dd03f0814c410ae0359017f80f24060206bd06d281aa4123a0b2d0191c272405b206fd037f80c3e1d260c2e8180c08bc044a079f00ae80024174a0b53020d800ac0ef60b5703c582724139902ff81ac80d7c045e007303cf81f740f22085d043180bfc0d7a0da5037e81aa405c60b2c817fc08bc044a007303cf81f740fc2015d000482d4c0836008b0752837c416ae0903005a82f4c12aa0eec8066c007c004607e10001814c4073203530821811241afe085707d483c6418f6099d05b18212410ba086105e78252c06ea049b03f780d7c17c60349003280ebc106203b1024a82ccc1206045d020f8106402c600cd00e7808de046e06fd0126c0b340dfd02378004808dc1be206cb038581d3c01ea07d100ee408de0f9e02cd077681c340d9a074f007a8077616d2095680e7c1e7c193e01a784ca81c2a019b036501af81fcc0fde07dd0116803340d7a0da5037f802dc169a10f48066c08b4044a079f00048022c0082004d00278069c0dbe06dd016680332034f00ab0064813dc088a0bf100bbc09440e4500cd83ee81f841d4a0e9103684032601560267026e813341601008b83ee81f8416a6007185d28358200cb04b307d74007e0046000301a98410c10ae0399000f83a8c06e2095f042481fbc133a05fd05f14007e2052002303f281f840006053101cc80d4c2086044906bf8215c1f520f1900648198c0cd60cf307a084354123a001f03ce80bb40bfa0c6304dd8262c17c6095d018f819940fd2032d03f780c8406ea084d042481dd40792006504ca82b141d8d0065806d8198c016a067103158197c0cce0afd0298808ac045e02370164830c4013a00e902618024c03aa00710032813dc147a06290524805dc13c209e7051282b9c073e07b3015e819ea003f085701cc8000c06a60531078c803240cc6091d082183ea4004604490335843540c5e0f4103a1835fc18f6099d05b1819e41092085d043080b84165e0bcf01ba83b3c0cc207ef03f980d7c06ca099505f180d240cca02290115808b4046202c902f580c7c016e0e5f006681d6c075e0831033d8398416ee021103388022c011e043b03bf8184c15fe0b89071f80104003e01cf00d3829741a1d00cd8814819940cce0cf303f28197c17aa073f0317819ac0cc607dd03f083b2c104a0faf067a842b4146a0c5d03b88048c1862010905bf40326004607e10001814c4073203530821811241afe0857078c81e7c1c9e03f5006480bb40bfa09bb04c582f8c0fde032101ba82134109203c9006d8033418de021f04ca81e34158a06dd03bd81bf40d9600b5077982d4a019b0399042b80f2401b603f503ee81f841f520f190112808bc115e0b53020d83a9416ae00b507b640326208600230001814c406a603f5072781e7c0fba03990224835fc10ae0fa9078c831ec133a0b6303c88212410ba0861059782f3c06ea07ef03f980d7c06ca0be301a48183c0c2a05eb018f80324019a0b1900ee800b41be206fd03658398c049a000705a9802dc00720c768066c1e7c0fba0b13010f826541d8a061103c7837c40dfa0dc3076681adc137200070614403260bd6079f03f281f84044a02290118825cc004a0691050781bf40d520b510009802041a3e0b0d01d78349416ee021108278023c147a077f0860402061a8e0bed059c400960462097301128351c045607dd03a181f8416a6018900048106c1be20ea5009082f5c00560b57005b818240f0e009d004b81dbc048a0cf08011c000c0a62039901a98410c08920d7f042b83ea400460025075180dc412be09ab07b98213410920845041e83704133a03c90101813cc09e20c1301c7822640101) (ReplayFast.packedGroup 3 0x1130399042b8000c06a600cd00118087c0fde037504248410c08920d7f029881f84003e03c9018080c8412be084d0199806e401b60775024d8153c0fe2056303f4814fc0652032b019681e7c0fca0fa9078c815440456022d011780b2405fe0549063180c7c011206bd037081a440c8e0a0f07a381bfc0d9e06fd048e8098c016a0f710618802ac015e006d00308091401260a3b05f483a140d520211029dc01fc09630ced015f406e6139200df816c81cda0113102500ae80b240456044901a9835fc0a6207e101e480c040fca053b00448251413fa06ed036581a840dba0721039b801b401c20061006f830041476009d039f8024c18a6075f00dc83a1415da0477810881ada0667))
def a13 : List (Nat × Nat) := [(15,0x3e41e00c806082a413209004401c40c2028), (17,0x1f20f0064030415209904402180e2028), (18,0x5c41f80e106402d81680a204e026412409004381a00c205402801240780300100064028011), (50,0x2000e106c035417e0ba05b02b814009e04e0248114060), (56,0x88033012409004502100920300100044010004), (64,0xaa811004802280a00300178080032011), (68,0x15f42e20f907803201820a904e026412008803881a0050011), (69,0x440198092048021c0a00490180080022008), (100,0x4d81fc0f907b839816c03e01c00dc04c016), (102,0xf907803201820a904c82401100710340100050011), (111,0x1fc0fc04081f00e2041), (124,0x5d32d385c42000fe07e03e41ee0e607083781b00d506102d815c0a205002000fe07d03601900c005001f00f0074038011007802c011), (187,0x1fc0d603c81dc0ac037), (211,0x2e00fc07803301000710340140098030), (220,0x1fc0fc06082f01700b005002040e2041), (231,0x17007e03c019808003881a00a0011), (238,0x6602540d805c02681240880350088030010005), (271,0xf907803201820a904c825812008803881a0050011), (283,0x7f03f01980c805a025410e0810388170032011), (294,0x1fc0c804081f40e2048), (383,0x2e20f907083601aa0c806082e01680a90500270124090044021c0e206002080a0032011), (384,0x8003fc1c20d806a830417e0a004e0248114060), (391,0x8003fc1fa0f907083541820bf04e024811407c), (401,0x4001c20d806783341740a004e0248114060), (402,0x2e010007e03c01c20d805d02b814009c049022810007103401800a0011), (403,0x4001fe0e106f03601aa0be05d029c14009c049022810e060), (409,0x8003f41f20ec07483841aa0bc0548278138087), (424,0x3a41ac0ce064030814c096047022010e049), (456,0x8003841aa0c805002640e20600288130090011), (468,0x2fc0fe04001fc0e205e02b813c082037), (500,0xbf03f81ac0ce05b02d010007f0388178082034), (514,0x7c83701b00d506903100ea054), (546,0x3f81be0da06b033813c07f), (566,0x2fc0fe07b82000fe07102f00f806e02f), (571,0x1f80ae03f81f00e206f), (600,0x5f81fc08003f81f40ec06e033019008403e011007803800a), (669,0x17e07f02000fe07d03b01b80c804201f00dc05e027011007803800a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69002e80294048a053a8025c1e741cba022f018f802cc00960df1036581cdc0e16000707b8802ee009e03ee8059c1f740fc20ea5036881d54046d004b83d381f3c0f3a0e5d0156808c4045e022d0114818040fca0743029881124017600e90025801a400ba004f02bf8260c02420123005981db40f8a038b025bc30f41dd9038b82f681e9c0eba082301c5811741db6029b03e981ef405160289058781cfc18a5038b8300817f40a620353022481254088a05f90852803fe189604f68059c1e741d5200b28020c410c0006044901a980e641afe0531001181f8410ae001f002182bc4079210f705b6826740bfa0301006d818040f3a0349018f83ea40fca0bad024e8126c1d460b45079081f741e320b2f01ba80c5c11c60ee301af80d940eae0401072e808a4045a022f011980ab41d5204b701c581af40dc2069106d281bfc0de206f30354803041ee2020f072f82ddc0082004b0034801740156025f012e803fc1cae091d03e88338201ff07dd03a18342c1c7200ff068640e2e0f3a0e5d01c5808da096f053101a981164097e060505b040e2e0f3a0e5d011483aa4055a02310117808b40fca07dd03a1802cc1be2070b035b83b34000e00f5071c402ce0176079d03e781e9c01d200410025801a400ba004f0064802ac0166098300908048c09ee076f03ec81f0c097604c3044580a74166e07b903d18342c01f700fb0686408de0fba07e1035d83a940da207710003806ea0087001f00118000c06a6085701cc8010c1d46037104af80226109207ef0743826720087000300118007c008a07e1029880e6406a610430224835fc10ae0fa9078c8010c0b5a0c6305b68262c11ba031f03f480cb40fde032105f38257c06ea049b0426821241096084503ba80f240666031901808100402c601b902a280b2401120f47037f803e60d9e0fdd0379402260462053103f080c040fba03250044837c40e16000503a7806ea0113053103f080c04059201bd01198036c0bae079f03f281f3c046e0065041181d74088a0495022e8107c011204f702ea803e2037b06c101f4806f40d8500f983d380ab4092a0edb0117808b4048a00b507b8802bc00da006103b7815fc01f20a46811bc14c40fc20301006d81f74189a039d02e4811440702049502e9812dc0b9e07b9044180e2c046d032583f0834a41dda070d070581c8a046f07a703e780b24045605d703cf80fa4057202bb02ea80a1c051a04f70261830c40132068b032083a9419ca0a6d05be4010e00060023000f801140fc2053101cc80d4c2086044906bf8215c1f520f19063d8267416c6079104248213c10ba0301059782f3c1296037506f180c64093607ef01af8100402c60b6d01a4801940b8605ab018f81d6c10620495022e8107c083204f7011b80d9406be07f303f781e7c0fba07e10192808a4045a0233015683aa40b3e05a70021836940dfe06a9016d81bca0b4f079f035b83b340b470c39038b4010e0e8607cf04d080a6c01120043077681c640e1a074f02d0c03d415b9004383e780a2c051a0043034481afc1bee0e1482cfc019c2141059b87a4840920b2b0edd08144163618a2102482c1c2b2c2049057f851d840920af70a390812415b6148a102682adc287c2041054f85138408209230a13080e40cae19e610288194c2864203d030f85088407205ff0a17080f40606147e10248044c1f740fc20ea506fb81b42008700b7006482d3400860441038183a442161004581a98215c073205d102dd8267403020b6c800fc008c0fca07e10001814c4073203530821811241afe085707d483c64003e0045075180dc412be094304a7821240fde036501b183b3c133a03c905f180d2401b60601018f80c6c13b204f302788304c060205ff025d8107c037204e704608125408e605f3004483cfc1c7e067a8044c215c1d4603710424826740a6207e101e480c04037200db07d481f94129e0ecf03ba8250c12be07dd003980bfc04c607a7004483f3c0d7900898767806e40f9e022103df8080401110263842b81b2c1f260e628044c01cc03720ecf03e781e9c0442094d05a9803ac139a10fd04e240116003e0003029880d4c2086008903358157c008a045b003583a2a008b102908218000c06a60531000f802240cd6055f03338197c004607e501cc8215c1f52044906bf833cc17aa073f078c8198c123a07e102a781e74061e0491019680cac065207ef0190819c40cca095f01ba802d4109a084903ba80f24066600db0180819e40cf609950131808ac045a022f0164802ac01d202bf061880114063e0c62815fc19ec04c60245066a80ae4057e01bf064d8125400fe045107428198209230399042b8410c000603530224835fc004607e100448007c0cd6054f018781e740a62055f03f283ea417c604910300826540ab5055f80a98057c1df6066c82adc14c40cf20459043183082061f0531017180b640cf2067b018783d2a092310290164808bc0456035301cc811240692031f078c8198c17c600c1030081e740cce065f03f28215c1f520d7f067982f540e7e0531048e81f840922095f01ba821341092077501e48025c01b603010261803a40cf604f70025801a4009e05ff077b8156c106205fb019980ae419aa067882adc19ac06a6044905998240c0be603ef033641246045e022d01158198c0182060101cc80d7c06b20365033281984165a00cb0020801a401560ef702ff81dc4092204f682a7c3c640cc607e1029880e6406a610430224835fc10ae0c7b04ce82d8c0cf20849042e80c04165e0bcf01ba819ec1d9e066103f781fcc06be0365016683eac1cb60be301a4819941f5e022d005b820c4169a049503388087e083204408044c008c00061043042b80e64043e07ef01ba82124109600890066c116c171900898001814c407320353042b8008c043e07ef01ba821240792084d04af80c84019a079f000f81f842086044906bf80c04066601b900448327c0a8a015d01c8415160f3e01cf0589826541df6073701fe814fe041e07168044c02242049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfa9078c8010c21ee0b4505d682db4093a0af104ce80f240bfa0ef5030080c0400d200a500208212c06d60987002e817cc0095005d82fe814c406a6044901d180e6c12260825002e8125410de042e8052c26740a62085701718308c0371004b81cc8215c0046000301a98007c008610f7082182bc4133a0ef5029880f240fc20fa90224835fc0fca0bad024e8126c1d46034905b682d141e420f190020821341096077504c380c5c080207ed017c80bf40666004a8034c1f940fba05ed01e7401760bd204bb027583d9a0097079d072e80b24045e022b01148112406a6053103f0817f4060200db018f80194009606bd037081a440c8e06ff036781bf40de606a9048e803041ee2009d06188083c17de) (ReplayFast.packedGroup 1 0x11c0574047e0995081880a141aaa0d3108094007e00061043000f8008c08b6031b04308369a0047001f001181f940fc20003029880e6406a610430224835fc10ae))))
def a14 : List (Nat × Nat) := [(15,0xf907803201820a904c82200e2028), (17,0x3e01e00b404c825c10c08404001fc0fa07903881a009203c01a80c0028011), (34,0x3e41c20c105482641220880438184050011), (52,0xe4066032018a0c104c821c082019), (68,0x7c83841820a90538294140099048822010e011), (82,0x3f81f20e106c03541840c105e02e01520a205002040f0071), (89,0xb8833016c0b4051027012408702480d8032014), (93,0x6402640d0050026812404802100c8050010005), (102,0x1c20d505e027413208c), (124,0x5f81fc0ce06402d810007f038815c090041), (125,0x7203501980b4049022810807402200f0070014005), (127,0x2000f907a03841b80d806b83541880b805001e00c0054), (192,0x5a804e0260038018), (222,0x5f81fc0d606702d816808003f81c4082034), (271,0xde06e83601ae0d5063025812a056), (305,0x2000fc06082e01680a9053828010808003e01d008203e0180090040014), (351,0xe0617e08003f81c20d806a83041780b8050027012409004502000fa07503881800ae03e01b80d404e010), (383,0x18d0168034), (391,0x1830150028), (402,0xa403f81ac0cc064024810e07e0340140092011), (404,0x18d016c036), (405,0x2bf0248120010), (584,0x183015c02e), (603,0x1fc0cc04381f8092045), (671,0x1f80ce03f81f00e206f), (674,0x5c02000fe07e03c01c20d5050026410007103401800a0011), (679,0x65e06002e808003a), (685,0x197017403a), (687,0x4001c20d505002641200710300144092010), (694,0x5d0051027804401e), (701,0x1698130018), (703,0x169813801c), (705,0x5d00510278138022), (710,0x19801c20dc06c02c015e0a60510280132094044021c08203f01b8088038018), (714,0x15f81d20c905a82c0140099049022010a010), (717,0x1bb81840a204e01f40ba05502100e804401e), (719,0xb882700b803c00e8064028011), (720,0x14c06601b00b804f0268124018005), (721,0x4b81f80ce05701f00dc03e01800bc04c011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed081b5c1ea4047e00c504e04021e0f3e099501428089402ca01b903f08007c10ae0399078c82f3c1296037504e380d7c06c60f1702508223410aa075706578267c0d7606cd076881a8a00cf016503cf806e40fca07dd03f08007c0732000301a98410c08920d7f042b83ea41e3206fb04ed81b240dd6069f032a831940e66015d0004830040f520d1f03e7826540e7e0a350112808ac055a02c9039e81d3c006a077105be82d4c005e09f906578292c00ce005b0026827d40d2a0e91007e80274141a0457003581e840afe0c5305f48092410a20849042782f3c11ee06b5038a8021c1d050249839981f3c12820cb9062681cd40d6a0211014582a640536023783d780aea02cb01b9000f80e64000603530821811241afe085704dd82f8c15c607e903f780c8412be037507518212402ca053304e483b4c078604c5039940596073201b908218000c06a60be303f78257c1d46001f042b80dd4107a04a105e0821f40eea08490426811241892031f019081fa40fc20d7f07d481f9412ba0ae304dd83c64046e0165029781164079204c503168124c02c6036b01244131610ae03750424814bc0792045904af820f409420bc1043e82114109a09c703f082ca40a1e090f042d814041f5e087301c08186c0929036b829781f840c5a07a7018080dac0dfe06bd0367808fc20610249842b814bc079200db022c83a8c138e079f03f081b240db6071f03d28092416520ccd028781314121e085b07b28140400f208d88124c11640a5e062d04ca82e2c092a0301016481c540c4a03a9039a405961e320399042b8410c1f520003022480d4c1afe001f00dc826ec15c607e103f28257417c607e903f783124063e037504af83a8c107a04a105e0808dc0eea016500ae81af40d9e06fd037a816dc0df50165878c80e6410ae104307d48000c0892035306bf8007c037209bb057181f840fca095d05f181fa40fde0c49018f80dd412be0ea3041e8128417820237043e81dd4109207dd00b2809240d7a06cf037e81bd40b6f0ad303d2816d6047e10388124c3c6407321043042b83ea40006044901a9835fc003e01b903f081f740fca09bb0571825741892031f05f181fbc12be0ea301ba821240eea083d0250821f40fd20bc1011b805940642079f02d5814a407920301056b80eac07ea018702358114419b60499058c83b14162603fd0766405960f3e06fb04ed81b240dd6069f032a831940e6606db038f830040f4a0d1f04ca802d40e7e0a3505db84014044a022b01188025c0e7a0b53004e82454049209f9003680184012600fd007a827d40afe070905068314c08ae0be90217805940829023783ba821240f3e0c7b04a0832e4046e015d035e81bfc0d9e06fd02d881bea046f077504228212c109a079f011b816ac0d7a06ff036781bf40b63023f081e416ae108a036b039081b2c0dba073700c1802e41bca05a981c081ada06d7077503cf81f740fc209950115808c4050a036b05ab818f40d860d1f00c1828d4176e095307dc822d401fa06c1035f8109e1096084d071b40dae0f52023f06188109c0dbd023783cf81f940fba07e1037d81b240caa0c650399840ec0db6071f03d48347c0f9e0995051a82edc0456023103a782454186200fd007a809240e12045701f6810bc11ee0875038a831341d1a06b480dcc007c0732000301a98410c08920d7f042b806e40eb2045b018d8218406960b83042983dfc213101b9811b81e74003e0399000180d4c2086044906bf8215c1f520f1900dc83ce414f606770331819ac063a0f73041d8030c05d2020301a182f14138e037500c6819b4112e0153025083f2c10f2088f044683ffc0cf101b9811b8007c0732000301a98410c08920d7f042b80dac0bfa01b9017180b6405d20657039981cd41e96039f02d3c2554195901b98001808dc06d605fd000f80e6406a610430224835fc10ae0f1900dc814bc08b20863030280f2409260b8b02f9810340bde08ad060e83fd4098a07f503ef81fec0cae0649031f8352407da0f7f006180634079a0c0a80dcc0dac003e0399000180d4c2086044906bf8215c1e3201b881c6c0bf40941036b811b81e74003e000301a98410c0892085701cc83c640686031d07918361c0f4a102f006180f3c10c61043000183c640732001f011b81e7406a6044901a180c741e4607a5042b8361c205e00c301e7811640a5e0dc100ae83dfc063e0be301e480dac06e2095f042681dd4071a0d55027583e142062103900c380e6c1b09036b811b80e6400060353042b83c642086001f03ce811240686031d079181e941b0e102f006180f3c0a5e03c9006d811641b82015d07bf80c7c17c60d7f07d4834b40fce07f703fa81fe41aee036b06c282a5c1ed60ed706d68256c16160ef306ea40dae1b0e0f7f0791821540eea083d01b58128417820fef010882c4c0456053b804b813ae0486023f028540f3e06a6044901a180c741b82015d06c383dfc1e460d57001181f3c132a023f07e5814a4055a018700c183b6c0737095b06d9408de003e0399000180d4c2086044906bf8215c1f520f19063d808dc14f606770331819ac06560679018e83dcc10760bc5016e8080c19c607cf01a180dd402a6018d080b8225c1cb2038b825081174111e02f9844881092046f000301a98215c07320c7b000f8410c1e32023704248213c06e2037507518225c094202f9017e8361c205e0040817ec1d04124102f981a9831ec08920343018e8361c205e00230294832841e7a0b62811bc000c06a6085701cc831ec003e10430224835fc1e3203c3065c814cc004601b9802081d04063a0f73041d82f141d460375044b81284124207570025c012c02ba005d80ab81bc20097079f00e7808940462028506578010c0d7a06fd04cf81bea0087079f0657801040fbe00090017800ac0242012303a681d2c009a07ab06b7828cc1a3e0c6707e582d5a0083079f0791837041efe0d8706ab80574031a00c507e54008e0f3e0be301a180c7c063a0f2306e083dfc1b0e0d5706c281ea40045) (ReplayFast.packedGroup 2 0xe62800cc05940f3e01b903ee81f84003e0399000180d4c2086044906bf83c64132a0225011580a14010e0775041e80d6412be0d4b044a816e416ae063d035e81b341a3e041b000480634146a004d03a7809c4005e0251035d8270c00320ab282dcc1ea4047e00c504cf816de0092009681acc1fbc06be035901a480dac0d7a06bb036681a8c031a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x503a7800d40ee2018d00628405c1eee0e9107dc8090c0e1600fd022b801ac085e004d04268212c084e03ed038b821d41b220c4d035b401360fba0bcf01ba81adc1bca) (ReplayFast.packedGroup 0 0x1981cc83c6400320df1037e81b2c0e6e))))
def a15 : List (Nat × Nat) := [(12,0x1fc0fc07c03c01c20d806a83201820bf05e02c0152099048022010e08003c81c40d005001800a0032011), (17,0xfe07e03e01e00d806a83201700b4050026411008604001c4030011), (32,0x3f01f00f006402d010c08404001c4032011), (33,0x5202200fc07c03c01900b404c824812008604001c40d0050024806402200c), (37,0x7e03e01e00cc06402d01320920480218100071034006402200c), (38,0x3f01f00f005c02c01520a4044021c10007f03e01e40e206802c0140070028), (46,0x1980c80388144090011), (51,0x3f01e00c806082a413209004402000f00710340100050011), (178,0x3c01900c1054826412008803880a0030011), (220,0x1e00c806082a413209004402180e2028), (283,0x17e07f02000fe07a03701740b603e), (292,0x5f82f80fc07c03841b40c105e02e01600a004e021c100078038816c08003c), (380,0x7a03a41ca0dc06c0354128054), (382,0x1ca0d504c8230110085), (428,0x2680fe07c03c01b00c805c02d01520a7050026411008704001f40f20710340140048019), (437,0x9a02d012a07d03c80d4048019), (453,0x7c03c01d20e607083601aa0c804a01a00ba054), (454,0x3e01e00e90730354190099046022010a068), (461,0x2000ff070837014009904302100c0056), (487,0x3f01f00f007083541900c105c02d013208804302000e203c01c00c0030011), (531,0x3841aa0cf066831014a04c), (610,0x3f41f00f007083601aa0c806082e016c0a9053028013c09c049023811008703e01a0082028), (629,0x8003f41d80dc05e01e40ea035), (669,0x13408003f41d80dc05e02d00f203c01c00d4048014), (723,0x3fc1fa0e106c03541740a004e0248114060), (724,0x7e03b81600aa05302380f802e), (725,0xfe07e03e01e00ee07083581aa0c805b02d01600a6052824811c08704001e40e20680280124028011), (728,0x3f01f00f005a02000fe07d03c81c40d003701a80c0048014), (730,0xf805a02000fa079034015c07803801b80d4048014), (731,0x2680b404c81d00b203c01c00d4048019), (732,0xbc04d01f00b404c82000fa07903400d4048019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cb03858001c0ee2018d01f74055e1dc6040705978054e1096031480a8c3c640732085707d48000c06a610430224835fc003e015f000483ce4000a0b45001181f941e4210f705f182eb41d460349018f800a406360af100a881af4200e07a9011f803140092099506b880764045600d104e081bfc0eea0771081882a741d490151878c8063400920b57031e83cec0d7e0d1f03cc828d418ba00f50029c38cc02410049811f803141eee0781062f400a60df606c9032a831940e660709035a8347c02a60799051a83174132a075503b8806ea0047085705a283ce41f520f2306e083dfc1b0e0d5706bd81f9c0f52023f00a98219410f608890435834b41a9e04c701b8826ac10920315018b810041b2e0185063a824ac07920fe10247810ba0013015f00028007c0732000301a98410c08920d7f042b83c640012052f063d8116410c605db01e4817440b5a0493006d82e2c092a09bb05f18100c02c6031304188008c15c607ef04af83a8c0989002382e881e7c06a60f2306e083dfc1b0e0d9706bd8247401860c9f0117808c4059200e90014822d41b66095b06c28426c1c39000983cf8057c000a001f01cc8000c06a610430224835fc10ae0fa9078c8008c0fc207e50114816b4049e0031000483f341d460fad04df825840406094f042481dd40fde07eb0354832e406920be7037f80dac0de2021101158329a00130f190004837c40dfa06cb001a81dc4031a0fb90748816bc0562070a8018c057402ae01510663400260f9e07e103cf83c64132a0225011580a14055a0009035e81b840d22064703d480314047e0b5f02dc8267c053a0b3703ba81e1c0ee2004f00248014c179e0de306b0800c411a606a900cf81e8c19dd000983cf82654050a023103f083c640012018d00908267c0b5e0b57031e8347c146a0e91035f80ac61bc6027f84268316a049f00050114816b41e320399042b8410c0006001f00af8008c0fca07e103cf80d4c08920d7f07d481bec0e66015d03e78093c13260221075180dc4129e0849035a832e404e30211039a4093e1e3206c903f0819540fca0c65068f828d40ee2003503a781bec001201b905258378c080604570401816cc0b5e097a8114c3c640732085708218000c003e015f001181f84000a03530224835fc1f5209bb05f182b8c11ba0c4903f481fbc063e0be704af80dd41d460849042581dd4107a031902508058c178201cf0115806e4043a05ab0068817441971021d835e81bf40d9e01fb83d4807ea037307e503f081bec0caa0c6503848347c0ea60a3505db806ea0047004100114057e000a001f08218215c0732074107b9820ec0ffe09210751836720047079f01a98112406860023018e814a41e460d87048e80f3c029f00c3005c832841aa90005800f80e64000603530821811241afe085700dc81f84000a067700a78029c02b302e9063d4053e073208570002806e40fba001f000180d4c0cee0f99033581f842086044906bf800cc18f6001904dd82f8c15c6016503f481fbc064204c48019c3c640cc6067703f080e6406a610430224835fc10ae067903e7808fc02ca00c500c68267c1cb2027b022e800cc1f960b3f00ac8057c029e015304c68125c0cde066d033d811a408ea006b01088084c104a066101ce820fc12f90033878c8198c0cee00c503c083b3c06d60c5f05e7800d4006609b1077b405961e32066303d4819dc047e07e503f080e641afe085707d482f8c15c60c4904ae81fbc0cca031f033880dd401720775081c40016037207e1000f80e64000603530821811241afe085700b280064000a00a780538031e05c602e903994029e0a6603c305b182184014e0733017380b4c060207368053c14cc05c202cd016e80c040e69000581cc8215c2086000301a9811241afe01b903f0805940032079f03f281f74003e0fa9078c800141f9a0ea307d681ea406e2095f04a7821240eea07ef03f581fcc06c60349018f80c6c018e05fd003980344014e015d037d83694047e0abd07b2403460a52030101e44031e0eea084907e68215c12820cb900538057402c6021d00ab805440df60da5035481bfc0de206f301b58036404a20c43016282322014f077503e783f340f3e00a7010180dac0d5206ff011583202014f077503cf81bec0caa0c6506d881ad40e6a0009068f8384404220a35038a808840e9e0a4b007e803d4084e0708800cc0d4c0892052f063d8116410c6060502fe8124c07920b8b02f98103400d60ff48002c05940f3e01b9000f8000c06a61043022480e6410ae0fa9078c800640bfa007300028057402c6015700a881af40dfa06fb037881bcc0f4a00c1011f81f3c08ae09cb04c6824ec0dea06ff04cf82cfc049e027f05ce80276056200e88002c01cc0f3e07dd00338031c01a20df1037e81b2c000a003503b88063416a607a506658027400b2027900758179c00ae0b1f007480cb4014e05ff006d81b741cc603928068c1e7c132a0225011580a1401a206bd07e5816e40f0e0cae8068c06340836099f05ab4019e0fca06fb063281ccc004b0dc7020d400660372001f00018410c10ae0399000c821441092084f04a580dd406c604a104488009402ba016300ab830440de1002580dc80e6410ae001904248252c003e037501b18128411220bcf04278214400ce016503cf8000c2086002506f881bf40d6e000503a7806341b220e91038b838dc0e15002588218000c06a603990224806e410ae0019042480dd40fde0349018f80d7c179e086103c88019c02ca079f03f08007c1afe0fa9078c826540452052905b180c0407ea060f0012803420453079f04ca80a1404560229011280d9406be035903be81e1c195e099f036681a8c219206ba8047c0354011d00198033805940f3e01b903f08007c0732000301a98410c08920d7f042b83c6412820cb9000c805741ace016300ab805440d7a06fd037f81bc40de6023f006281f3c08ae006b04eb8125c12760c03059f80e74010f021103544006602ca079f00dc8007c2086000302248215c0031) (ReplayFast.packedGroup 3 0x3c065415be0f128002c0e64000603530821811241afe0857000f8001402be000700048029c18f60459043180bb405b202e9039a803440eb2031b040080d2a001307e108178195a000f015f00028007c0732000301a98410c08920d7f042b83ea400120f390003814bc18f60459043180f24004e07e5087b82eb417c6034907518271c1aee060502fe80c6c0a1e050b074a812540c06085b04398058e097a05008013c3ce41f520f7f06c381f9c1a5a0d4f04d580c54004e031680a8c31d40047018506cb4001e00060353042b8001400120b45079c8057c003e03990821811241afe0fa9078c8008c0fca0f21087b82eb417c60349075180c7c0052015700a8837c40dfa))
def a16 : List (Nat × Nat) := [(2,0x7803201820a904c82200e2028), (3,0x6a83301900a404c824011808804281f40d8068030814009a0490100044010007), (4,0x1f00e106082e01600a00458210102071), (12,0xfd07803841aa0c806082e01600990490240114019), (17,0x19c091047821810800f), (18,0x2bf03c012008704001f40e20680280124060020), (20,0x1f80f807803301900c205a02b8144092045021010007803881a0032014), (24,0xc8058028012208804381c40a2011), (25,0x7e03e01e00e106082a4132090044021c1000710340124050010), (36,0xf807802d010007d03c81c40d005802800d4032014), (41,0x78032010007d03881a00b00500248110060008), (51,0x1f80f8078032014409004382000f00710340140060020), (67,0x1900ae03f81c40de048), (71,0x12e05701fc0dc03701800bc054026), (78,0x28008003f81ec0de04101e00e0060020), (83,0xfc07c03841b00d506082e01600a00490228102071), (99,0xfc07c02040e2041), (104,0xff07083601aa0c105e02e01600a004e0248114060), (167,0xff070830413208604201e4072035), (168,0x6702fc14e091047822810c084), (169,0x3401600a50500244110010), (171,0x3841700b005482801220880438144050010), (172,0xfd07083041700b005002040f2071), (177,0xfe07e83ec1ea0ea06d035417407a), (178,0x7c03601aa0c10548280132090044021c10007d03400a0030010), (220,0xb883e01980c8051024810e08403c0090028011), (253,0x9a02d00fa07901b80d4048014), (270,0x13407e032016c0b403c8120048014), (312,0x1fc0f803c01c40de02f), (319,0x3841aa0cd062029412204c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x493003582184171a0801000cc1be40cea005902064005e05be02eb08194001e10ae0399000180d4c1e3200050363801140a66091d0821811241afe06e907d48350c1a3e0651032981be4000e0017062e800640e8607dd059281dc4006a0021080783eec168a0af1087b8127c093a070704ce80d241dea0069007a81d5401c6060102fe80c6c14a2003f00688025c0e3a0731026180b4401fe0057822c81cba004310430001800140ca606e9000380064002e0353042b80e64004205ad024f84042003f084901b840066073203530224835fc10ae0fa9000f81f9a002f000700028000c06a61043042b80e6418c60be3002b80c7421ee0d3c8003c215c0732000301a983c64000a06c70022814cc123a06e907d48350c0ca606f90821811241afe0675002b800640e5e0007005082674002e0849024f80dc2014306c703288194c1a3e07430592800d40cea074f03b880d4c0a66005903748112401ca00e30073818040bfa05f7016882d4c028207310050817b401ea009703838130c08ae0903027b803fc085e046b0264817d408290017878c800140d8e0675002b819440ca60399000180d4c2086044906bf81ba410ae0fa906a18347c0032072f000381d0c164a003503a781dc40fba06f90022814cc00b20bb704ce8005c1092070705e7803d407de06b3052a81e5c195d005788218000c06a60005037c801140a6600590329819440732044906bf81ba410ae0fa906a18347c176e0f1903638318c13760be304ae80c7c063a071d069e828d40fde032103b881d3c12be0af9024f821341092084b001f826740666072f017280344027d004581cc8000c06a610430224835fc000a06e9042b83ea41a860d1f03288194c1e3206c7037c8015c0a5e0c7b022c8218c008a072d00618033c00320c5d02d6806340bfa100f07dd82d1417160205038381c4c1aee0b550275825fa019f0005002281cb400ae086301cc8000c06a60857029780f2418f606f90821811241afe09bb05f180d0c1052031d069e8033c15c607ef03f48257c040a04c48022c015c10c60399000180d4c10ae052f01e48410c08b20c7b000281ba40ca6044906bf83ea4008a04bf0617830dc169e085b04268214c127a08a9030080dd4171a0a7f05f182f842029005781cc8000c06a610430224835fc000a06e9042b83ea41a860d1f03288194c1e3206c7037c81cbc008a072d011f8033c063a0f73041d8015c068602050804819d418ba018d006282ebc181500cf878c800140d8e00450396808fc0f520399000180d4c2086044906bf81ba410ae0fa906a18347c0ca20653037c834f4146a0771005b8081402560d7904af81b640fde07f304db802e417c600c181a48330c138100b783638194c1afe06e906a18347c0ca20a3503b881cb40112003500c683e6a011306c70329835fc0dd20d43068f81944146a0771069e81cb406860ae304ae80c7c2081005780028194c0ca20399000180d4c2086044906bf81ba410ae0fa906a18347c0df20bb70397801140e5a0f19036380c741ee6083b01a182f14040a037500c6826bc112e0e5907e380e2a008b0f19000281b1c0f52000301a98215c07320007002b80114093e037104af802241f750045878c800140d8e0651032980e64000603530821811241afe06e9042b83ea41a860d1f03a182c940ee207dd029881be40042100f05a2843dc1e420af1038382db40d66099d01e481d54182a00f5062e800d4019e0e65006083184009e00e88010c3c64000a06c703288194c0732000301a98410c08920d7f03748215c1f520d43068f81d0c164a077103ee814c40df20bb703a780164008a0091001a816b4133a0b6304248213c10c20301059782f3c06ea0de3018c81cc40d6607ef03f980d7c06ca0707020081e5c0db200f503898293c00420bee8048c1f740df2035302248318c16da08dd018f81fa40e3a0be700d8800fa00af0f19000281b1c0ca2065301cc8000c06a610430224835fc0dd2085707d48350c1a3e000703a182c940ee2053103d481be40cea0059002b8127c06e2095f05f28253c15e6084903f781b640d66099d01e482f8c01ae07970039800d41ec9005980ad8055200af0f19000281b1c0ca2065301cc8000c06a610430224835fc0dd2085707d48350c1a3e000703a182c940f52015f001a819d40e9e06f905db81dc40fba00570383826bc01ea03ef052b804ec0312045d07454015e02be0005033a819440ca60399000180d4c2086044906bf81ba410ae0fa906a18347c0e860b25029883c640d8e06f900358005c0f3605fd0060801cc12060b5300758273401d20849042e80dd412aa0d92800bc410c00d600030298800140ca6039901a9811241afe085704ce82d8c1092085d05e780dd406be003903058005a00730903041880192002f0f19000281b1c10ae0399042480dd406be06d9005b819d4179e06b303cb80d940fde084f04288410c0006045703288194c06a6044906bf81ba41f520d43068f81d0c164a003503a781be4176e053101fa8062416a60141002c80244025a00fd002b8048c07d608f7001c812340e2601f1000b8058617de073080afc00140ca2065301cc8000c06a610430224835fc0dd2085707d48350c1a3e07430592819d40e9e06f905db83c640d8e077103ee814c418c609bb04c582f8c12ba031f036c80c840fde071d057c821341092084b04ce80f24016a00db001380344027e003f00aac058402aa0efb0383404fe0e62071d007e803d40e0e0051822b8240c171601bf065e8121a007f0a53048a4009e0f3603f5077982e7a000f000503748194c0732000301a98410c08920d7f042b83ea40fce001f0003819d2003f005101f84001e000a06f9037480e6410ae0fa903298000c06a610430224835fc0fce031d05e281c1c02aa09af06a18347c0ca20c63062e820ec06ea0f73024f80d241466000703cd817f4193a0ba50745807ac027e045d04278333a000f0155018e8318c06a60399022480d24007e0bc5041d835fc133a03a50427801d4000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x33901aa8112c1aa60399077f8348c02ba0e1f06d180bd405ee0857029380eec1b0a0dd306d98001c120a08c504598258c09de000d0009808441c2a029d014d806741ea60021863981092000f0d53082f80016033a09ac8001c410c10ae039900018112406a60d7f00028194c008a0533000381cb4206a0731081b80ebc073e0913000b80c041716) (ReplayFast.packedGroup 1 0x6986ba80fec1b2d004586ab8387c085a042502088130c15aa0825059b836b40eba0cee801ac3c6405e602f107918355c0f5207cf06e680d340676))))
def a17 : List (Nat × Nat) := [(1,0x3c01900c10548264110028), (2,0x6c035418609403e81840ba054), (3,0xb003801b00d5061825812808604202000fe07d02a0140092020), (11,0x1e00e106082e01600a004081e40e0061), (12,0x8003c01c20d506883381980c80500264120070), (15,0x3a017a0b805802a4110028), (16,0x2900f406e03601aa0cd06402500d005802a0140092008), (19,0x8003541820a9050026412008804382000c204902080f80780380140044018008), (26,0x2fc17c0b005202020fc07c83801aa0cd06403041520a104c824811408904001c40d0054014007001e004), (28,0x2000e106c035419a0bf05d02d815c0a004e0248114060), (31,0x6402100d0057028012408802400a0030010005), (34,0x5f01f80f906e03601ae0d5062030417e09e04e025012408a043021010006c02a00f004401c008803c014004), (40,0x8003f81d80e106c03581aa0cd062028013c08c03f81800ae04c), (43,0x1e00e106e83540f8070), (44,0x2000f007083541400990380144092011), (52,0xde068032818c0ae04f0240114086042013805e011), (68,0x1f00f006c03541820b805a0288140099044021010007403801a0078018), (72,0x7c83c01c20d506403041700b004c824411008703801a00a002400c0030010005), (91,0x1f00f006c03541820b805a0288140099044021010007403801a009203c), (96,0x1f00d805c02d014009904b022010007903b01d00b003c01c00d4048019), (159,0x8003f81e00ec07083601ac0d50500278118070030012408a005), (170,0x4001e00e106a82801320700300144092011), (176,0x4b81fc0f005701c009e03701800bc04c00e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x399040280cdc063e031b06e68241403e200fb06bd82ee40ea60195009e803cc01ea097706b880a6c210207c9011e834d402fa0b5d00918081602120d06807dc01e410d6086506ab834f40f3e0e4b0156805741f8607a903e78112c01f60527065c82cec10a2084f056b8415408a6047a807dc408c00de0a3d0031821ac10ca0d57069e81e7c1c9602ad0118805741f8607a903e78112c1c3e0d8501028093c085e04c30274825dc053a0b3706f78075c050e028d01448245416ba0123070a8042401f5024f8444821ec110a07a903e7824e408a60d71014d808f4048a028d014480a2c12d6104f0516827c40453073f05d8408161b0a006f0031821ac110a087f04328355c1a7a079f072580ab41f8607a903e78112c1c3e0b0b059d82144109e085d082a825dc1ae2029b02178091419da045301058209415aa04b50416820c407620dad0741824b203e3087b043f8355c1aa60d3d03cf8392c055a023901158089402ba0f2307e181ea40f9e044b001581d5c0f0e01b506c28418c0986106b0618821441e6e0d5480dac21ac10ca0f2303d48354c20be0dd300ce836cc1bde042f026d812aa0027104302258000c05e202f306a9834f41e320f2301cc83bfc1a4608570009818e40c8a01b5017780b9c05c202d706ab8197410c60c1305ec80dbc093604c905df83592036b063901a780cec06aa044b017880bcc1a7a0da3017a80bdc0732108900da8218c0a5a01eb00e2c3514038a03de80f5c3a8c04060c1280e2c18cc0fea0d53069e81e7c1a8a0e4b06bd822b4211d01b586a9834f41aae07a900c683a8c040601fd0100806d4023a064a80dac355c0f520d3d03e7819140ff207f7031c8354c02ba079f042b806d40a4e0c890579813cc09820aa100df80ab4053e022106ea8129c18da0dac80dfc229c0f7207fb03fc81fd40532029d00ce8065409f60d690251406d61aae07a9069e81f3c203209dd04f1819140ff20633040f820840c720d5300ae81e7c1c3e085706c28067c07760af30278813cc019e00e7025d81304055a0db301108135c0426104b08414067e1b0a0d3d06ab81f3c203209dd04f1819140ff20633040f81fd40fee0821031c8354c02ba079f070f838a404420225011c80ab41baa0dd30067836b4070a0db3026180dfc06b61075075f8226c115608e880c6c34f41aae07cf032281fe40c6607f7031c805740f3e0e1f042b835141d360e4b06bd80894055a0b0705a9800ac1baa0d8903a8836b416ba074b000583aec0afe0db300928061c079a015f070c819741cfa036d05484057e053a029b0261841120027034f01a680d542086044b000180bc405e60d5301cc83bfc1a460d3d00ae80bd410ae0013017780bb405ce02e1016b8355c1b0a0863025f8304c17b20b17026783374078a0ea30264836b41aea040906bd80e7c0a3a0513064682aa4124e0bdb033e82efa00270003019d80d542086044b017880bcc1aa60d3d078c83c8c05ea02f701cc83bfc1a460013033e8422401260ea301018304c0d06015f008e81a0202bf0f19000180bcc05e20f23000980e6420860d3d069183bfc05ee02f506a98112c06aa033b033e8422401260ea301018304c0d0607a903e78080403fa034f01a68368c0b0609dd04f18406c0cfe0631040480ce402ba079f042b83afc097604c102618038c09e600e50550832941cfa04cf06d9805f4024f012b009380f34085a019d06dd825da024f0d5300be8229c02b60d9706cd813ec053a02a7014f8049c16a6010b8085828da02b7017d00d48040c025b0c3f0582404ae108a0841007ec3c0c06e500e7806780aac1ba500e5869e81a0c0f9e101b033f818c41036081d033e8354c02ba079f070f81a141e0e00cf015680aac053e02210635823341ba60f8901098365c1b660dad026b8222c108208a704784038e0a4e0685069e81a0c0f9e067f04048206c103a044b06a98387c098604e9006780ab405560c6b06e98365c1b661091006bc0f6c087d00cf814e82cdc0143028d064d828840e7e0bb28049c406c0c620809069e835141af6009303418025e10c607788049c34f41a8a0d7b00ae83a6c0f3e07cf03d48392c044a02ad058382d4c146e074b009280f3400d3042d021480116033a09768009c000c0676033901aa8410c089602f101798354c07320eff0691834f402ba0f1907918215c00260ea30101823141826108904828355c135a07cf03d4824e4208e02ab0003807841b0a017d001ac35741b650013800180cec06aa1043022580bc405e60d5301cc83bfc1a460d3d00ae81e7c1e320f23017a80bdc10ae0d4506bd8004c10c604bf0296830741c9610870112824dc005608b904824004e000602f3017880bd407320eff01aa834f405ee0d4506bd81e7c1a46015d06b183a6c1b9a034f01a680cec0672034108218112c1aa60f1907918368c10ae0d5707e181f3c0f520e4b0112808bc055a02c9058382d4c0056075703a8800d4208e0905056d820d4008a001301de8258c165a0f088022c34f41a8a0d7b00ae83a6c10a2085d01da8209412c6045306ca8305c1b2e03cd048a804941b6603d5055b4004e106e083504198112c1aae0d3d00ae81e7c1aa60f2307e181f3c0f520e4b01568411c044a002b03a881d5c16a60b0706a2835ec1ac60e9b01e28215400260d8500348374c030e0b5f06d980484033a03cd00224004e1a7a015d03cf8354c1c960225001581d440efe078705a982c1c1e4607a903e78358c19960e1f01d580e7c15ae03b306da836b41c22075f00068004c1b2e0cef06808341408fa009306758299c01320291070983a3c03ca017d00e2401a61a7a015d03cf8354c1aae0e4b0112800ac0ea2078705a982c1c055a0f2303d481f3c1a8a0d7b06b18332c1d36044b06c28374c1b6608b3006c801a4033a045300f280a6c15aa01b50709401a61b0a00d9069e81e7c1aae0e4b015683c8c0f5207cf00ae83f0c1c3e004501e680f9c07ca012503a58341419d60c310261813dc08560ac90133810d408660ad505c2801a41b59) (ReplayFast.packedGroup 2 0xd3d0100807f41aae07cf00ae81e7c1c3e105f011c807b4055608cd058382d4c00560e2d014d4024e05e602f107918355c0f520d3d03e78112c1aa6015d03cf80bd405ee039907e18392c055a00f30823824141a5e00750049403ce05e202f306ab8354c1a7a079f072580ab40466023100ae83c8c1f8607a903e78112c1c3e0da3017a80bdc10ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c3007d80a74055602a1014f8263c036900fb851e8290c13be09e504f5827bc0e7209f7014380a2419da096b03ad828bc145209fb050181cec1046099104f882c3201e7) (ReplayFast.packedGroup 0 0x36b))))
def a18 : List (Nat × Nat) := [(9,0xf907803801900c10548284132028), (26,0x3fc1b00c304b0218108056), (34,0x2f80f907a83741aa08003e81b00c203c), (52,0x17c07c83601aa0d2062025010007d03601840a803c), (73,0x1f80f907803801aa0c806082d01520a2050026411408904001a0092011), (75,0x1fa0f906a833418207c), (80,0x18d41b40c205d01fc0fa07b03301900b4042), (103,0x18d42f80fc06d030817408003f81f40e806c033019008403c), (107,0x7b03601ae0d2067831c12c056), (113,0xc6a10107e03e41ea0f0070035418209904b024c10c08404001980c805002480f0060020), (114,0x31a83f81f80f907b83c81e00e40700334126090045021810808003a01980c804901e0080022008), (115,0x31a83f01c00da06102e810007f03e81d00d806603201840ae0500248108078020), (121,0x7e03c01c00d8061825812008604202000fe06902e01240780220100044014008), (125,0x57f07903a81cc0e405102700fe07d03d81980c805a021008803800a), (126,0x3a01cc0b805b02c015c0a90520218108028), (133,0x57e0450218108057024811c014004), (147,0x2bf03fc1f80f907a83ac1d00e607003601aa0d206683201700b605802a4128090045021810808003e81d00d806102c015c0a805002480f00600280100044014008), (149,0x3ac1d00e605c02d81600ab0548218108028), (150,0x7003200fa06102f01600a00490230110040008), (173,0x38019007d030815c0a004f0248110040008), (175,0x2f80fc07c83601aa0c404a02000fa07a03601840a803c), (198,0x1f80f907803601aa0c806082e015209c04a02401160890430210100068030815009203c0110080022008), (207,0xfe07e03e41e00e006c035419a0c805f02c0152094048022c10c08404001980c805402480f0040011), (218,0x15fc1f80f907a83c81d40e607203801b00d506182d014409c04b024010c08404001fc0fa06c03301900b4054028012408403c018008804001c00a0044014008), (223,0x17c07f83f01e00eb070033419009004582000fa07403601840a003c), (226,0x2000fd07c83c01c00d506402f012008b04302101000710340080022008), (245,0x1fa0f906c03541820b805481c40d2049), (258,0x1c80d406402b812408e042011002800c004), (276,0x3811a241b405a), (295,0x16a42f80fc07803741aa0cd061828810007f03e81c40d005001a80c004401e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29b00f2842740516028d03b5804960e920d0a808ac36cc1a7a0d4506bd81e7c02ba0b5306a98387c1d760123073c8039419fa0d9703da80f540229010f817880bcc1aae0d53069e81e7c1c9602ad0119808c4044a068f033e818d411020835079181ea40f9e044b00ae8387c1b4602f5017b8215c0732033f019b80c7c06360125003c8043c0a4e0db5059e8332419720b3b06d6835d410a2084f056b838440ebe0d970103835ec1772075300ca804f4181e00f5014d81f2407c20e008103c365c08fa0d5703d48354c1a7a045300e8835c4032a01d706398305a03a30d9702938130c047e01b707a88146c1b660907058d406de0986023f027b4043e1aa6006f00318355c1a7a079f072580ab40462022b079181ea40896015d070f83614021e0d710080806541af5010f86c28354c00de006306ab834f40f3e0e4b016480ab4047202310116808940c6a0837041a81ea40f9e015d070f8215c0732023d01228043c0416020f01088084c040e01f306768365c1b5a002f014d841f40706077f00c982594073a03a1068683d541aa9010187e1818d4107207a903e7835c412ce0b3700ca8075c050e028d0090834641a2e03cd00808044601320c310672404060ee6077100804043e1b0a068f031a820e4106a0d5703d4834f40f9e0d53070f8091401aa0123078780744053601e90146833b4035601b706898043c022207c506d98339c087608b3026d83d6a03a30d8500e680a4413a202c106aa8137c1d5500d586c2818d4110e0881041b820d41a7a0d5703e78387c02fa01d100eb836cc053608b306768097c057200d9006a822f41b59028f845d80e12024b031f06ab8354c1a7a079f0725808c40456022500ae83c8c1f86068f033e818d4106a07a902258387c1a8a0b530015835ec0f0e012506da830c404b704c3011f809141ea200e500d4c05f41b650125869e805740f3e0d5706a98392c044a002b03a881e1c1a8a0d7b05a982c1c0636031f016480ab404720231011583c8c1f86063503d481f3c08960e1f06c28374c1b6608b306188091401ca01f307a9806a4053601e501e8810640512028b014681dac036e0441071083464022201010092407ce106e083501088084c1b5a08bf07f7406a61aae0d53069e8057404720d8506e9836cc0f3e022505a980b24055a067d031a820dc106a07cf070f83d4c053608ed00f280a2c051a028f06cb81dac036e02b3067783714172608bf00a3c2b54070900e5875d8048401c703cd06784034e1e320003017980bc41e460d5703d4834f40f9e001308218112c1aa60399077f8348c02ba079f017a80bdc10ae009307518080c01a600e3003c801d41a5e034704828219410d60867009383614028e0f45062c83cc4055a02ab014f80dcc0442090b042480394035601b70585810c41b6604e902214051e1a7a07cf022581e7c135a1047015680a7c01ca02208093c39f4194a0b3d07824039610d2086706a9834f40f3e0c6b01088084c1b2e0dad0072810241af603f903a98239a01cb039900358114c035100e380698000c05e202f3069e8348c1e32104301cc83bfc00260093010183a8c1e460d5703d481f3c08960d5300ae81e7c05ea02f70843803cc01c6006b033f826b4208e0939022980ab4055602a5014f8088403c201e50583805f40312014706d98365c17020e7d06aa836141ee201a88071c000c1a460399077f80bd405e202f306ab83c64208600130049803cc1a7a0d5307918112c210e00d30100807f404060ea303d481f3c02ba079f06d180bdc10ae090504098202c100e080903188406c1a5e058300c48277413c60ebf025d81304098600e302798039409a204d3026782a84024e0db28079c354c1a7a011d06bd4034e000602f10179834f41a460f19082180e641dfe001300498080c1d460d5702258354c02ba0f23040280cdc120a00d3062c8108c05560c89048583614036e01ab069a4034e00060805048280bc405e60d3d069183c6420860399077f8004c0126020100fe8080c1d460f2306ab81ea40f9e044b06a9805740f3e02f5017b8215c01e600790031801bc01a60527065282cf419920b3b0279835541b5a0d75028e8146c1c22092c8069c2014120a1023018d828f410d2086b0444821ec110a087f04328373405e202f3069e8355c0f9e044b06a98387c1b46039906c2833b403e6042f026180a74055a02ab01658088418d608cd06cb828c40352073f03af820641046073d052482c340a0a09f904f0827c4089e09f504f382644036e047904f9828940e760db304fd805f4145201e905178065412d60d7b04ea8096c162a03f3015e8034c1c5101f3840282414063602f10179834f41aae07cf06a980bd407320939014d80ab404420c6b01098365c035204530436810241c4501a98108836b410ae0ad504958211c10ba107d0412403ce0ae61043018f8150c0006033702a380cfc0a920805048283734063602f10179834f41a460f1901cc83bfc00260093010183a8c1e460d5703d481f3c0b2e044b06a9805740f3e0da3017a80bdc01e6059906c28149c19120e7d065282bcc083e0db306aa8162c02fa01f10110807b403c201e300ca806a41b2e04ad06bd8000c05e202f306a980e641dfe0d23069e805741d46020308218112c1cfa0db300be8078c1ad601a904968161c1b2e056b02be815a417d605270279813540b1e0f190791832941aaa0a9502bc8155c0aea086902b38219c0ac6086b02b8821940ac2087f02c8816140b3a001302a5815dc0b02056f017a8150405ee053902b2816240ab2085702aa8154418360373078180d740532037b01d5815340b26030d02a9815740a7a053680f6c07b403e601b4814cc000c05ea0399077f8348c05e202f3069e8057413aa040b06a9805f410fe086508218215c03c60c1b06b5806a406e61065049683c0c06160fea80f8c0894045601b587e8800aa01e7102304358222410f60885043f821941a7a020100fe83c8c1aae07a903e78354c02ba079f070f803cc033a019300cd806d4085d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1100068096e15220dac80f2c35ec1c3e025a80c9c1e7c1c96022f03d48435c10a209cc80c4c34f402ba079f06ab8354c1c960225001581d4416a60b07016480ab404720231079183f0c0c6a07a903e78112c1c3e0d8506e9807cc1b6608b3008a80624068e0b8101988079403260f5304b3807c4051a0ceb06828002c1a2101e58156808e40f52) (ReplayFast.packedGroup 1 0x9983e78112c1c3e0d45058382d4c0056075703c381d440312052700c98079412ce00110682833ec19d601f1004c81f6c0f460ce48008c20dc106a))))
def a19 : List (Nat × Nat) := [(8,0x7f82c0146086042004401e007), (76,0x17c0b8852026811007e03e41e00e006a83201820b805a02c81600a30500264128092048022810c08404001f40e206803081500a004901e00d40600220100044014008), (105,0x7e03e41e00e006403041520a204c8228100028), (106,0x2fc17c07f03f01f20f0058028c13208604202000dc064030816409203c011008403c01c), (113,0x35419a06402a013008a042011002800c004), (114,0xa404401aa0cd06402400d006402c01500a004c02481080440200088028010004), (121,0x780380198090043021010007d0348124040011), (128,0xbe05202680fc078035419a0c805a028c10007f03e81d00e2068030814009204201a80c004402100f0070028008), (135,0x3f01f20f007003541900c105a02a41460a004c825411408904001a0092011), (136,0x9a04c81680b203a01c807803a01a8090044014), (138,0x14808803c01c00d5064024010c08404001fc0d005802b01500920220100044014008), (146,0xb404201d009c04401e00e003c014004), (147,0x1fe0f907403601820b8058028012e09204302100f0040), (163,0x3681820b005782a814c09c049023811402e), (196,0x7f03f01f20f007003541900b805a02c01460a004c825012008604202000d00490110080022008), (212,0x1ac08604201840b2049), (218,0x26811005a02400e805001e00dc06a0300100050022008), (219,0x10007c83d81b00d505c01f40ea035), (232,0x7f83e41cc0de06c035419a0c8061030417e0b8047021810807d03a8138092035), (242,0x5202200ff07c83601aa0c806082e012008604201f40ea06803081500a004c02480d40440200088028010004), (246,0x16105a02400e805001e00dc06a0300100050022008), (248,0x17105a02400e805001e00dc06a0300100050022008), (249,0xb0051821810807f03881bc02200f), (259,0x5201fe0fc07c83c01d80e6070036c1b00d506683201840c105f82e012008e0460218108080034014009c04901a80c0042008), (301,0x7f82c01540a6047021810802e), (327,0x7f03c01de0ea07302f81600af05502980dc02e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f5017b8410c10ae0d530005834fc1a8202e700c38004c1aae0863004c80d5400f20075003180f1c19720d85000e81fdc0ff2009f04c982c4c0f26021101098359406d20fee804fc1fd41a7a015d0112808c4024601210760835ec08be08ad074b40076030e0d3d0173805740f3e0f23070f8027c022a0285013c809ec05020993058982e440246012103c481e340f1e021106cb800bc1b5a074d03a580c340742001d06aa83ccc19ed0115858f822c41a620f0d084d8094c1aaa0805019e803161bde0d5a804fc061c1a7a02e700ae81e7c1c3e009f011d8090401720285013c80a0413260b1305c8823340246078f03e0808441b2e090d0017836b40e9a074b04e9402e6163e0a8101288426c04a60db306aa8111c1bde0d2f06ad4026610c60d5300c3834f405ce015d03cf835141d360d6307478078c1af6012300908119400d608ad01e68306c182e0d6503ab800ac044a0279058982c7c056a014300b5836141b2e0db30292813941ad603d5025683d0c21220e93028f4004e1aa60187069e80b9c02ba079f03d483f2c1c96023f079280314017200c30112808c4050a0d55009180484163e0d8d00098218c196e0d85084d834c41b66044706f78026406aa0b0b01e382dec1a5e0507028480e9c1b5a0e8306ad8365c0fea0ec1082c402661a7a015d03cf8351c0229001386a9834f40f3e0e4b0156808e40462022503e7805741c3e0d71014e80674032a0d7b01e68004c06aa0f1f004ac2144109e0c168009c1f5c0f860ebb00f18351c16a60d0300b580abc04d1000b800180bc405e60d53069e8215c07320013000583e8405c2102c8005c004c2086044b000180bc405e60d53069e80bd405ee0399077f8348c10ae009900058218c123e052d00f5801e40389000b804c81fec0fea001308218112c000602f101798354c1a7a0f19079180bdc07320eff06918215c1aae07a90005801e4012a052705bc8332419720b3b042882124031a01ab07518080c09e60373026783c0a03570d57069e805740f3e0e4b0118835c4033a019500eb835ec18e603ec80c6c19140ff606390579806dc0936049d02648144c0a3600a985c78222a012b063901cc8000c1dfe006306d182054101a006f02bf8291c13be09e5075e81cfc00ea0f19017980bc41e460d5703d4834f40f9e101904ee8278c0c8a07f903198207c0fee082108218112c1a46015d03cf8387c05ea02f7042b836141c32010907518080c03fa020100c680884119a02110109838a419aa0b0f06d683fbc019e03ad01d080d74059602a3015080a7c1aaa0095012e8232c01520db300cf80cc41862031f01a34067e0c66078703b8800bc0e8e0d8880c6c36141aae07a903e780ab40592029d082680a6c09860cd505bf80dcc039a04f503dc820f4058204cd026c8222a021302f301788355c1b460e1f0031836141c3207a9069e81f3c0896015d03cf80bdc07320fc30725808c4055a02c9014e84134053604c3066a80654039a0d7b0160827440576019306aa80cdc074e0dde8005c0bcc05e20f2306ab81ea41a7a07cf0322818cc101a081503fb820840c72044b06a9805740f3e0da3017a80bdc10ae039908438034c1d46020300fe8080401e601b500058149c19120e7d065282bcc09e604bb026083b5c099e088b01a3806fc055a02a5014f80884139a0dd50253821241b5a03ab07134002e1a7a0d5306ab8421c0f5207cf080c8277413c6064503fc818cc101a0815040f81fdc1042063900ae81e7c1c3e085706c28067c021202210635823340422021306d683fbc075a03a101b480d7406b6018d06aa806ac019e02a3014f82c1c16a6002b06c481d440e8e000b02bf8291c13be09e5075e83dd40e7d01b5817a80bc405e60d5706a980e641a7a0f2302258421c01a600f30100807f404060ea303d4819140ff607f5031c805740f3e0da3017b80c7c036a05270644839f4194a0af30279812ec0982041f0210836cc1aaa01ed02678222c02fa08a700f080796032a03ec80dac3c8c1aae07a9069e81f3c203209dd04f1819140ff2081f03fb820841aa6015d03cf8387c10ae0d8500848088418d602110109838a41b5a0fef01d080da406b60d5500c6806ac019e02a1014f806d20357064503fc81fd40c7204c30579813d4076e04cb042a839fc172d018d86cb836140c8a081503fb820841aa60db300d5835441f79010986ab81ea4203209dd04f1819140c66080d040a8207c1042063906a98387c044a0239015682c1c16a6002b06e98033c1b12075106d98130c047a000b02bf813d4148e04d702658277c12d609e5075e81cfc145603cb04558331201a702f3017883c8c1aae07a9069e81f3c0c8a07fd031982034102a06390225805740f3e0e1f06d180bd405ee039900c68392c1a8a0e9b019b80c7c044a02ad06ea82c1c16a6002b06d6836240f0e075105ae8002c1d76057f06d98291c13be09e5075e81cfc01a601f100f2836141c3210b7014d4034e1aaa0357061d402660026104302258000c05e202f306a980e641dfe0d3d03cf80bd405ee0d23042b8026410c6091f0296807ac00f20d4506bd822b419ba06050734834bc044a0b9f03ab822e421260904804cc004c2086044b000180bc405e60d5301cc83bfc1a460d3d00ae81e7c1e320f2306d180bd405ee085706ab81f3c0f5200d30440819f40d1e08c507518392c0456022d0118808e4055a02c900878026400f200750031801bc068e00d5029382cf416f20cc9065c82cec1aaa0dad06ba82144109e0861056b8324c1c220207048d835ec036e010180ca835c201ab0d57069e8354c1e460fc3031a81ea40f9e0e1f06c2803541ae20967059b8065403ae028d06bd804841a22010103a2833aa01ab0d5702258354c09860245006a8065403260d7a806ac36140c6a0d5703d4834f40f9e0d53070f80a6c19da020b006a8048c03d207c50084836cc065e105704594064e033a01d70010402661aae0d53069e81e7c1c9602ad0118808ac044a015d079183f0c0cfa0635041c81ea40131) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xebb067780f34146e0e1506d68406c002a0d9701fe823dc09320851023483a1200270d8500ae81e7c0056075105a982c1c1a8e0d7b06ab81f3c0a620e1f0122806dc01ca017d00e9807641b66029b026e8136c051602890146838841aaa0cef010583dc41b5a02b901d682d8a00170399000183bfc1a4602f10179834f402ba079f078c83c8c1b46) (ReplayFast.packedGroup 1 0x2702c90156808bc1f860e9b03e7814c41c3e0d850009835c4053a0b3700ec80a340242))))
def a20 : List (Nat × Nat) := [(5,0x3c01c00c806082a4132028), (9,0xb884401fc0fc07c83c01c20dc06c035419a0c806082e014009c048023011408604202000fa07103401840a004c02480f006a03001100800380110078028010004), (14,0xf807803541900c105f82e01680a004c824011408904302100fe079034018409202200f0060022008), (74,0x1e00e006e03341900c405e82400a004c), (76,0x3f41f00f007003541900c1058026412008604201e40d004901a8080022008), (79,0xb883f41e00e006a832012008b043021010006802c0124022008), (84,0xfa07903b81cc0e4065030817a0a2), (92,0x2f00f806a82e0140099045021810808003f81e40d006102c00e006a018), (98,0x3d81b00b805b825812408a04302100ac036), (105,0x1f80f907803541900c105a02a413208b04482000d006102a0124040011), (106,0xbf05f02c014809b04d01fc0fc07c83c01c00d506402d01600a304c825c12808604202000d005002480c004402100f0070030008), (128,0x7e03c010007d03a01c40d00610280134078030), (132,0xe065a707f03f01f20f006a83201840c1054828813209204482000d006102480d4042011), (138,0x5e01f00d505c028013208a044821810808003f81e40e806802c012406a018), (198,0x10007f83e41b00d505f82f41700a904581f40ea035), (201,0xa403d01b00d5066832012807d03401840ba0540280124042008), (207,0x44012008b042014006a030012805c022008), (242,0xec06e03341940c404601f40c205d)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f10179834f40f3e015d06ab82654055a023103e78215c0732035302988247408920da3017a80bdc1b0a01c706b880a74166e0edb03b080a341d160b8b024a8016c00e600610697837341a3a0d1b00b5832cc02ce012080b5c06840c3e0139048a8063c0241005b86c28365c0386006b03b08215c073203530298824741aae07cf015683b6c166e029d0164808d40462044900ae8267416c60851042782174106201c9002d81edc0ee60a6901e6832cc027203ed03fd82094020b080506f64016e1b0a0d970107815fc02ba0e1f002d820940c720645083b838640e7e0763064d804140291005b80ae818c41a5e005b0027805ac024501c984278214408ce087106d982454079a013901f64071e05e602f106c2834f40f3e015d06ab82654059202ad0119808940f9e085701cc80d4c0a62091d02248387c1b4602f5017b8130c048e023d012282bcc036e036d024d803dc00e6006d006e801841a5e0dcd00d5835ec1d160753022e83384005e029b009d80a3419da00f506858082c04c2074b03a4829aa03570d85070f8115c12060b8b06cb8083c038602bb015c8098419d900f786c2834f40f3e015d06ab82654059202ad0119808940f9e085701cc80d4c0a62091d02248387c133a0b63058e8217410c200cb041081fdc102a063303fd81ff401b20d7b074581d4c08ba0ce1001780a6c0276013d0144803d41b12074b03a480034001e0dad07f7804cc07420213053883d5c1aa900d986c28115c12060b8b02228365c08e604dd026d8083c057200d906aa4032e1b0a0d3d03cf805741aae09950156808cc0462022503e7814c406a60449005a835ec1d16075302288117419c2002f014d804ec0ec60289007b803d40196016d8402803ae101204288065c34f40f3e015d0112800bc0e9a0d850164808b41c3e0825056a80e8c106203b106d6835541c22021105b38099c1a020d07015c801fc038e0f5b00b6829aa016b045704818325c106208250233821bc1b66042f01e68245200eb00630005814c406a61043022480e6400060eff069180bc405e60d3d00ae81e7c05ea02f7042b801d418f604590431812fc03d60933074582e2c092a046104ca801ac115a0d97079581814044a051106ca8304c1a5e0b530439836b406de1069054f401d600c6085701cc8002c06a60f19000180bcc05e20f2302988247420860449077f8348c1a7a015d03cf8387c1b4602f5017b8355c00de0ea30101807f404020af30279801d41d160b8b024a8365c01d60d85070681474194a04cf028c8389416c6095906aa8211c109200b501b983c0c06fe00cb05d3403ae0f9e015d03cf8067418d1007583e78115c1db60d7b014f8313a00df0d5701a9814c4123a0449069e805740f3e0d4504ca835ec044a02ad0164801ac1df6090301fe8351c160e0b5300158365c0ea20d950007800541b5a0e3d051b8406c00de0e0d0664811ac1fe5006f86ab81f3c1c3e0d85070a8083c0386029d04e880b04036e04df06aa4018e10ae0399000580d4c1e320003017980bc41e460531048e8410c08920d3d070f8368c05ea02f7077f8348c01d60079003a8077c03b601d50031801bc16160b3b063d834bc10920d5706e681f3c021a0ea30101807f4040204f1027980dcc12ee089901c780b2c038a0f0306aa83614075a026700cdc33b40579010d869e8355c0f9e0861042e8213c10a2053100ae81e7c1f860e4b06b8808c4046602ad01648091415e601b7009180a6c0936016b026880ebc0756018d028e8146c1b6604810412836b41aea010d008181a3c1b2e01d101fb835ec07c2019583a9804f202d70e1f06c2833b4041607c3015c80364074e0d548075c002c0a620353082181124000602f10179834f405ea02f701cc83bfc1a4608570075831ec10c6062d00f58337420cd00eb842b80e6400160353078c8000c05e602f10791814c4123a1043022483bfc1a460d3d00ae81e7c05ea02f706ab81f3c00360ea30101807f4040208c5027882bcc09e604c100cd839f4194a04cf06aa806ac044201c502fe802d40c4e01c9007581fd40ff60ed701a380c7c083e042107f68065420d900eb81cc80bc405e60353029880724089201c502fe834bc0c420857046283c641e46091d017a80bdc1dfe090500758211c1092084f01dc80dcc20aa0f0304bb8186c053e037f02d282c1a01d7085701cc80d4c0a62091d022480f2402d6039f01d7803ac054a0eb102404072610ae084d042880dcc1e7a03c880e2c0d4c10ae039904ce80cd4037f084901b9406ae1aaa04cf06ab83c641e46039902988112415e60857046281f3c06a6091d03cf80894045e02ad00f882c1c02d60c59076d80c7c109209ad01b982a841e06033502528186c075605a505dd4066e098204bb017880bcc1a7a0d5703e78215c0732035302988247402ba079f070f8368c05ea02f706c28067404420c6b04668084404260d9706d68066c104207f7040f818cc0ff207fb0322840641c52038104ee80e8406b609e306aa8222c210600cf044e82e3c054a0f7104ce4066e05e602f106c28355c0f9e053101a9811241c3e0da300d580a7c12ee0edb00ca8066c1af6006b01fe815fc093209d50520811a4120a09dd040d806d6019e09e280d5c0bcc05e20d8506ab81f3c0a6203530224805740f3e0e1f06d180bd405ee039906a382c1c16a6002b062781d441af60e21022b80ff4053a049904ea82dcc059601c90482836cc1a5e026502fe80af40bd60b6280cec0894055a0d47058382d4c0056029d03a8805f605120e20800dc0bc405e60d3d06ab81f3c10ae039901a983c8c0a62091d0224805740f3e0da3017a80bdc1a8a0e9b07e18034c1c960d7b0112808bc055a045700358351c160e0b53001581d5c00260483009083aec079a0a37080d805ac10a20847070d823dc120a0697041a836540036025a80b5c215c07320353029882474133a03c9079b8036c01d20143805a8355200270d3d00ae81e7c1aae0e4b0112800ac0ea2075705a982c1c1a8e0d4506bd8115c0025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd7b074581d4c01ea045d0670800bc0536013d03e4802ac0076003d071e8341c1a16075d03d18244c01620cdf003f836b2015700ab005781d241f290167829880d4c0892045700358240c1c1e0e0d06e4811ac0a3a051906cb838941c4d00b5829882bcc048e04c304ce82d8c10ba086100c680c04016a08050404819fc02430d7b04d4810a200b7) (ReplayFast.packedGroup 1 0xf61b4602f5017b8130c047e023d012282bcc036e0f5101b78134c09aa0db306aa82454016a00e10039801b401ba006106978373402ce))))
def a21 : List (Nat × Nat) := [(9,0x1fc0fc07c83c01c20d806a83201820b8050027012008a043021010006803081240780350110080022008), (13,0xfc07c83c01c20d506403041680a904c82241000680308124040011), (30,0x2f814e0a6052026c11008003fc1f80f907803841b00d506403041700a9050026411208604202000fa07503881b00d0060028012408403c01a80c0042011), (45,0x1fc0fc07c83c01c20d5064030415209904482000d006002480d4042011), (49,0xf907803201820a904c82000c2028), (55,0xfc07c83c01c20d506082e0160099048021810808003401800920350110080022008), (58,0xf907803201820a904c8200050020), (85,0x9b02d80ec05a02100f807003701a808803c01c00b003c014004), (90,0x2900ff07c83841b00d506403041700a9050021810807d03a81a00c0050024810006a008), (101,0x7f03f01f20f707a03c01cc0e106a83201820bf05d0270132090045021810808003901a00c806002a01240780350110084022008), (108,0x2fc10007f03e41ee0e106d03601aa0cd05f828013c08604202000e2060), (117,0x3d01b00d50620250126054), (123,0x1fc0fc07c83dc1e80f007303841aa0c806082a414c099048021810808003901a00c806002a01240800350110084022008), (130,0x1b80d806a8310126054), (134,0x3f01f20f007083601aa0c806082fc17a0b8054824812008604202000d006102f01700b004901e00d404401e00e0044014008), (144,0xf407483601aa0d2066032018409404302100a8049), (161,0x16c0860420104072035), (179,0xa703fc1f20f7070835419a0c105482901320920480218108071030015c092011), (182,0x1e80d806a8310126054), (190,0x3f81f40f6066032010804401c008803c014004), (202,0xa603300d805c0280134094011), (205,0x5f81fc08003f81f40ec066032017808403e011007803800a), (206,0x5c41f809004001fc0fa07403601980c805002481080780300110080022008), (213,0x17e08003f81ee0e106c035419a0a0043021010007d03881900c003e011007803800a), (218,0x18342f80fc06d030817408003f81f40e806c033019008403c), (223,0x3a017a0b805802a414c028), (226,0x7f83e41d00e607083041520990430210080028), (228,0xa403841be0dc06d835419a0c805e821810806802e8140092008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x231014280ab41b9a045d014e82cdc00b6000f02948256c1716001586d9822d41b2d000f822e834f40f3e015d04ca80a14044a0399022480d4c1a5e023f070f8361411620d3106aa836cc1702032f000780c6c0ec2057f000a8272c08de0d7b069981d4c00f70e190039c1d8c005d001582bf80a141b0a0d3106d980a34059202350112805740f3e0e1f042b8365c002a020f024a801cc08e204670031838640c8a0ff2803ac34ac1189001586c280a34050a0d310164808d4044a015d03cf8365c041e0073003180efc01c20ae9000a401ce1b2e0d5506c2807040ec6002b00178052404a6074f0083837bc1c7a0d5a8031c345400f5002b80e081d940571001586d9832541aaa0e1f01ca837bc06ae0e1906d681d941d05000f869e81e7c02ba099501128387c1a8a0b0705a9800ac1af6075104e58365c002a000f070a4016e06a60d3d00ae81e7c030e01db079483aec1c820b53071e83554022a0ca106c24013e0016035308218112407320003077f8348c05e202f3069e805740f3e02f5042b814c400c6004f022c8218c097e01eb049983a2c092a046104ca822b410620f2b01648144417b20513043980362009f007500318215c0732000b01a983c64000602f3017883c8c0a62091d0821811241dfe0d23069e8057405ea0d5703e7800f41d4602030462813c415e604f30027839f4194a04cf06d98071400e60d2f002d801fc1d16045b020f838d41dae00d100bd806fa00ff053101a9811241a7a045704818383c1c1a051d028c8365c1c4a0c35063e836b200b70d3d03e7814c406a6044900ae8215c046a02ad076d83a2c092a0167028e8212412b1004f81cc8000c05e202f3069e8348c20860eff078c83c8c00160063003a800f404060531022483a8c09e60d570579813c4040201fd03e78215c06a6091d00ae81e7c1c3e0da3017a80bdc1b0a004f0039801b401ba006106978373419da029d015680b2c053e022100d58083c0422021306bd83a2c1b2e0dad03a98114408b6041f0017838d4061a0c7d01d082b541aaa07fb076b8099c1c3a043901fb4013e000602f301788361420860d3d069180e641dfe0f1907918002c00c60075001e8080c0a6204490751813c4098204bb02798355c15e60857046281f3c06a6091d00ae81e7c05ea099d05b182c7410a20849042e80dcc1132038f078183554075a037901bb8099c09ce004f06bd83a2c0ea60451022e83b6c055a02cb015480884119a0e1d009e8083c1fd2092d044580f8c20f5004f86c2811241a7a045704818275c1c3a0d970164831a2007b02f10179834f41aae07cf042b80e6406a60531048e8112402ba079f017a80bdc132a0231011a80ab400b6003d06b883b6c1d160b8b024a8256c00d60e0d06cb811ac1b660103048a837240246013901e6836b4009e03ab0664834bc12b20ff304288213c1cd9003d802d80bc405e60d3d03cf805741aae09950156808d4046602310116808940f9e085701cc80d4c0a62091d02248387c0079) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x44901cc8000c1dfe0d23017880bcc1a7a015d078c83c8c1b4602f5017b8215c009e0d3f06a0801d4001e052f063d8116410c603c9006d8016c00da0b8b024a8124c1b2e040d04568251c09d60079003fc145c1b090079869e8083c1626028504588355407420ff08036c030c1a7a015d00c3801e41daa0d45012180186183a0d7a802dc0d4c18f6052f043180f2401b600c3048e8116408920d3d00ae81e7c1c3e062d0302826541f960b8b024a8124c1a5e022f01648060c1b2e040d0312820c401d20db30035801b400c2095b0233815fc1b0a0ff30107819141c3202ba8007c34fc06a60449017880bcc1a7a015d03cf83c8c1b4602f5017b80e641aae004103e781ea4047e09950697835c4044a) (ReplayFast.packedGroup 2 0xd80998003400fa011300c88296c02460037001d8063a005f090106bd81d4c1716045d0112808cc005e0c0f009d81d3401ea0e3d051b8406c0965007583cf837f200db04c3012382bcc036e018d024e81474096609030402820240cfe005b86bd8269c0851004f800580d4c2086))))
def a22 : List (Nat × Nat) := [(6,0xa404441b00ca064031c10c07803501a00c005a02a014009c04b024810806e02f0088028010007), (7,0x7e03e01e00e106a83201820b4054828813208904001a0092011), (10,0x5201ac0ce06402181080790340140092008), (21,0x17e07f02000fe076037013c04201f), (23,0x2e210007f83841b00d506782e814009e04e024010c08403601800a004901800bc022008), (30,0xfc07c83c01c20d5064030415209904482000d006002480d4042011), (39,0x3c01900c10548264100028), (45,0xf407203601aa0d2066032018409404302100a8049), (48,0x10007e83d01aa0bc04302100f804c), (49,0x14006002d010007402100f007003000a), (54,0x2000ff07c83841b00d506402fc17a0ba05c02a414009e04e021810807d03a8180092035), (57,0x110048014006002100f8044018008), (58,0x7802b812007103601a00a004f01f00bc022008), (61,0x169c2200c2051024812008604201fc0fa07b02801080600220108044018008), (63,0x1f60df05f821810807e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2177 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2177 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2177 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2177 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2177 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2177 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 45, outRef (384+i.val) < 2177 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 429) : outRef (i) < 2177 ∧ newAt (outRef (i)) = (i) := by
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
  · by_cases hp3_5 : i < 320
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 429 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 429 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 429 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 429 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 429 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 429 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 429 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 429 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 429 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 429 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 429 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 429 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 429 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 429 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 429 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 429 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 429 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 429 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 429 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 429 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 429 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 429 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 429 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 429 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 429 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 429 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 429 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 429 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 429 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 429 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 429 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 429 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 429 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 429 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 1, newAt (2176+i.val) < 429 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2177) : newAt (i) < 429 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 6618
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6618 < 429 := by omega
    have rr := routeEq (i-6618) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6618+(i-6618) by omega]
    change Replay.Sat f (wantedMask (i-6618))
    rw [ne]
    exact good _
