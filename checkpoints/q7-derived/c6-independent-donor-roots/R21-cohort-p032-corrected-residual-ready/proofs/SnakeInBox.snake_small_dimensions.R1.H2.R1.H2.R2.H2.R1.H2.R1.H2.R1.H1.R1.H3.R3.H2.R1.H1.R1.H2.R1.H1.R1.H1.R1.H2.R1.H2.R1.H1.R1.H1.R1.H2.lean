import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xba88df11d837d1c68e102e817348c05c4a2c6fe25b12d4f624d826b92c0fb84da26c92c44746ff3091980cc66790b4059c2ca6650b1184cc3e0b805b985416c61105986843441a518506cc50e2861d509f477c14c1db0ec474a1470a2050c51428204084c825e12d else 0x1318975ba21837090605c22180704b82009adef066b780194dd9064b761baf77fbb25d5101eb16439a1d19d2c7f676aa59868a883ef326951ac1f3f2aa45854a8364c2a3183c74839c2e3ce6ec1c3a12e016ff77eba9a3f4c7f75246517b0bac5db597acb9654b29) else (if page < 3 then 0x8931ef1ecf0777adc1d2220ebd3b69e09d6c76c75a1df1d52ea7757c365d5d0667531945c4579dbc15d61b8e6032fd98a202f0162de16dcb4a5a4750168dd3c5ac2cc3a48b645a074b96adc023e81f3b866f363401a08d4068c2e3bc8de02eeb7556e209484a8255 else 0x87330f21c52e662643963f12bd5d22ef1746bba5d12eb97717b7bd02be24112455532ac554afd2761bb09d7eebe760bb02f617acbd45e7ef29784bbbdd690aefde42ca1a50c485c440bff61f287f7fc3fe50fd1498a6bf25f8d0dd7e04489eda7b883e9ee9ebaf5c)) else (if page < 6 then (if page < 5 then 0x6b84701ae51c36c3c72e544d748e236263991d1991df02f7f7babd1ddeeebccd4669333d99acf08a845459eb152bdf5ef2f737abbd15e5ef0f77abaeb2a5962cac99d327622b2bfbdddee2f6b7b2bd55e86f2d78ebc35de6ed175c87631e58eac71636b21e5d0c4f else 0x49b24ce8aa935aead1512695d4a29d74d107561a83555eab67d93d551b4d926eb3659b5cda34873cb1e4690952ea419e6690d4853c9d4ae905529345551cd0f44aa249a22a89543a2454c4c086303175024c5f52ca04519090c4891d00e84547488a40cff686ed6b) else (if page < 7 then 0x773bb92d3569973fda1dc5cdfc6fdb7fecef59169c3525a78d95acc365ab32d98b24d65d9fecf7ac433e6c1558367e58c6b0b606b205822c5f5675ff2fe57f954daee5532bb754bb0f553aa26b48529297d5755d8a7cd75e9f15d64b325d92cf48aa45d72e912908 else (if page < 8 then 0x878440eae556b88155beadd571ab855b617d0ce85fc32e1830ebb6b5a2ada9527830413a0af04f828c24612753ca9dd9ea121679807c086dab01eb68db41fdf007806544ad2b00ba87daa6a236a77da3e91f4d501b4e5a129bef4e7943ce1e54f307bc3ddddaaed6 else 0x9494ac256b6cbb66db26e456ceb655c8ee5f72191a493a4a360d92a584ed8360fb8e5846d7f72b90bd79ebdb5e9af5d6563651ab8d4475a3af1dab61dbd628713f8abdae2ddd6ec88ed5f62716ac89dd60626b57cb57c4deafd6e0b55c4eadbf6aa89cdbe6d5b106)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x32d54a0c0d504a778e928fc272be15f26f953d6b2ad966cb565b9e0cef67773c8b28dc16ca1652b29dccec913869c14e0672b396b1dcc7a63931b996cb8a5c12ef976d8cec712eeb1a5bbede571fb9ccb1e5852c39634b6adc76e2b735b96dc973795c585e531295 else 0x2c41614b085822c095ecaf24ce26613049563f49e95d26e8b743ba14b2a54373291d4816e137048a25c0223d6f4879c35edbb065b67c056d84ff57dbda95ea969876c5a3ecfee07b36373da9b64d66d58f2c5cc0cb135869651602537a5e6ba490bacb21c8ddf542) else (if page < 12 then 0x952ca8e48f1c18414201eeaf747b73d7debcd886c335f9af8d796b9b5c5adcd6d6b635a9ad0d676b0b575ab4d586aa3539876932498a4b12549273c61e20f0e7853bf9df4eee7653b11d84ebc75d3ae1d6ceae7523a89c2ce1068033f99f8cd46263129890c44589 else 0x51728b1456a2098446cd17c8bd45e22e91735c54642de116b35e98045edd0b51e5b5d46d18c46d23591a08c045f22d114489a44321e90d086442b2058c126b830397f8c0a2ee2ff81f8bf45f82fb7420be69a23095f9ada05ea2f4a6623146114c818392805d92aa)) else (if page < 15 then (if page < 14 then 0x84cc0d2065031814c091f2ef957c9be21efaf0c784bc1de02ef67783ba9c98e4a7243909c80e3a71ab8c677f38a6decc82368db882f36d9b64db074436b57bebde5ed2f4d7a2bcc5e5af2978eb625b0ad816b4b595ac2d596a6b505bd2d3d696a3f51f28f5468a31 else 0x6daae5196ab3764cacd8ad45692a829f245ccbe1b3a39c6bcb1c471a8746be8e250f284d4228e847283091688b03f30f307927b388b3278fde7bd1781ed4f603681ac82305f42eb0a5852429013309602e43200da0b6e00affd34397ccbde2d51678b142aa14d0a3) else (if page < 16 then 0xae0d702b134f6aa555269e9535a72529a9a74d0a905476b1d4cba8d55e6995519abb547ea39517a8b501a809402a69533e98f4c6a2b512e887440a05500e7c1457a23d0f2827410a03d0067d6b3c5a0407657cf737b7c7b2450f7190f4875c4d1f7960c892037113 else (if page < 17 then 0xb6e588ee71736b595cc2bfb5ffb51dcb2bbb5e0aefda3ae3b5d0b3f56dab9366bae459aae5b669b8f5c6ecd1717b89dc42d3f6fcb50dbead416d7b33d99accb664b2555eac7d5f9b20d7eac415e3a6d53b2c994eaae8d39eb9f4e8afe573abf75f7ae6d046b875c2 else 0x4b007a65013a34b0d3b4f0904d492b4d1f44fa11ad99eccba48b650ae5541ccee6f2cf9cab14be88c080e676ca474dbaadf7347f8cdbcb404c83f8448db507b5bc66d86b2b56afa1328c58e5e7365c617b6bdccc441ca5d2980ba514c46904d32849440a6570d625))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xe84b30776f4c25c8e2a0ea38c25e93f943e70123b1b712466b42ffba69aab04b4b13178b34dbeb0a86c5a5458c3a049c58b8db9bfc878e53297718abb5ea46db463632bcdf67aba07b6bde68ed26d8b7152e09759c2a5a0d866de6ae52d29821b4af15196c280a9 else 0x63eb1f1626b12878a84141e8714384898b96659302cb203507ce3e5a2b8f5a02201d03be3bac936493675b54da986b46ee21910d8323d49ea77ffbfe5fcafdf7eebf6dfaafd17e7bf1df8afbd7dcbeddf6afb37d8bebdf5afab7d4be9df4afa37cfbe75f340513d1) else (if page < 21 then 0x1f1a13c934df536941610906c841b57ce0a4c16426320da7e95672ad6eeb715b9668aa24da0c1032e4fb126f5ba49fc9bd52955f5c525914ab5b38601904bb34c36335262b6b142a0911bc8893668174df4edc8b6481282941632708784300b806303101a1b9cc57 else 0x5b381b4932f4493ecee8a42ca84668df9dee1d44af1fd97120241715694b6afb85d5be9d73c6ad7a3c77262e6a628f87610bf4c42008ffddf4ef9230b518d8cc819362eec9375bd824492e94249e77f5288d6ac64a52b7e18d127881331867c28ea68fd2de95eef2)) else (if page < 24 then (if page < 23 then 0xa341b58d996040b24ff83f88a645620212b82609fa0e0c9e696c0eb419c4ecdf9a6b9cfc3ce1f52750e0438cc54b211f1c18964ba6c468198abac376349e3e252060eae04144d23a5eb4a5a833f024691c827ed425d684ac254b7b0cf329c130c4d0fd066c396845 else 0xa4798050203131b2c631aac2311274c35a5d46f79a94663bf042602cb5225130a98d2054cacb8e5ce34f92143111d13c084cceac97e4c1e2da0fb7989b6836422313c2e7cf8421479cc125078a759469bd670e5d805e4c442ae24f785d2c9f9abfd0bf02b0e0c7c6) else (if page < 25 then 0xa074ffc2aa57f9a2bc40064be68b640d9d62bc90270bb65fa0ee11581d2156ec885cbab5d6003c62fb678dd428c9e12502a2a2d000380380300172510030002030163b681ea2c5a17c445dc4134e75ab4dc8e363a696c9f99b94de69d96783e21db0e252c4401603 else (if page < 26 then 0x3d41654b72c03521bc743b81151b508c05603a82563c00aec5737928b211dd3c58c4af151886cd2e2be68512f3a1b1cb9dd980972cb9450a2f2fb9ce8ebe8d8f2109ebc4d054ba92800440b74f224321570a3ce3c8a78ab83fc22a1160c757c74cd02842ea1f1392 else 0x9b8a94f927cd6e6369001127592c0cf823e8ff7654e84c8eeef07e0dbc0a81177c8809615b0c7811b8fdd78eba9b6c9a0a1022d6d2827e2ea3b47cc93b108051870b0c14b4d0af72885fc13925927052357e2212858520179ebce0b4bae43fa1b0787af6630226c)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0xa0e0cea0ad4d50a9be102a220441006357c419c023808ca16d3115bd2e695c21e0ab3085ed42a88233c609060be2498b2c2d416b5f383d9fba87977c17da298bdc01997d19bf41b39e905884719e32987ce6d4831826061988213c01482980e00a52da00c5b80f26 else 0x27b5765a293e454a908a6504fd5f93e79f3afb07d705dd6365571bd963824825e71c953ce7327c93a34ad88686d01f81d54ef16e029c6fa2cb46b0483f8a39a0ea926138d01636c02a82549ee83209d8471967593a64d338c7a645a61377e3908a309b41720e0479) else (if page < 30 then 0xd3c4002041e2239d3144431806ca0b9823611308d4748d04e5332304502241200eec58dfc227012283adfb81ba34f8c8a24aefc877885c42c1ea7053f610a424410d86ec49a6a942ac96d48223721d111848106a01f1351c3c19d2943f7c2f015227413960fc41e else (if page < 31 then 0x2030361e22be98373bd08f00e810f8654a5a6aa68e0220bc8a8626dc840bdc18f0f8025104c9579a585b0ffb5903ea173dd9303b16c035eb2494a4a5c0e8c3c411242904c8244d6093c0f2aba2ac05d029264c6182080dfcadab99727ad8dfb28d12fe20b49f8973 else 0xca7e6df03d93ccda66fb0fb875cd1e45f28f9bcc5f629b1f79a5cdd619b29d93fc93e263133851c92651b199909c24610f08d9b9c6266d710586dc3dc22e41740d0c7395a7ef1710bc84a1e32bc1050062d2ba0912f1201ab04f0d9f4a59574cf278e31cc8838006))) else (if page < 34 then (if page < 33 then 0xd7eeacf68fb4bda36ce74f59f3d1267c754ba91db1eb7f705b0ed50688f4b395dc31660f02d93bc1fe0cb1699a0c1b66872b197dc9460eb1c39b3cc9e50b35d8c1c8d66131bd88dcc365bb345910c766283237884c37e1bb3578b9c8a62db081841ce46717389972 else 0xdf16f7f84fbfee4b6e2b75bbc8e23f1ab88dcace2ef20f897ca7e3ff133861caae18f22f82fbfadf9eff7963b2dd6d6a17507a1bd39e86b57babcd53ebbb553b29cf5edcf471a7cd1d6d3751da8fd70ea5355ba92d2469cb6a1a7fd08677f693a4bd1fed2b6a99ff) else (if page < 35 then 0xe6f734fbd9cdde9973ff9bfd97e72f46faadce6e8bf577ab9ccce697463a97d7feaf7357a69ccae9c7503bf7d02ed7736fb5bd1aea1f593b53d2ce987697a5bde6eb9767fbb1d9aef9753bbddd51ef0747f943c9fe24eec37e1ca6e4672d771bbcee08703785bbc4 else (if page < 36 then 0xef2748bb87d1ee83f427bffd24e92f4cfb89d05e91f5bf9f9cf2e90f42bbc3ceee7bf3bfa6bd2be7874a7b4fd60eb8f36bb57d39ea474ebaefd4ae94754ba6dd7ae687757ae1d9ee6b751399fd59ece7587bcbde2ef4f7a3b05d3fe78f5b3aa7d49eb5f653a99ce7 else 0x1e01ec0761fb6bd00eb7775ba03d31e7df3e79e7d16e8af707adbddd))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x4889a0240a91c713c5d8c80342a858247374628310820ec7980284010c08c648250e63782389a114114cc0c10ca060130161ba1c00a02d7f226c088a613c16c098081b615c6a82f0369800806019a2580183a28c17820832 else 0x14227c440e20131641600001678c1e8da1445d848b841941645f07500c12c120438fc260728a804e34c5781f0a02e46b1292a40f80f0420242487207200e028070e810e0740e0d20661ec308564c824c110840c80dc458dc) else (if page < 3 then 0x37e0848a0df1a0150d38b316a63d248d918e0d42a83f0687a4180021701dc1505d18a1b85603b02e6405a0ae16c1f40a89911c0a01585a09429c5f8681880c41b0a32c23b68a8bd1b02406b87c1e872cd68205ae0b868867 else 0x124b408c1985fc590ad1480043c99f0b850006004032b481e1b840c160f0a121403847008f26e0346780f0f00a44a8c60e84c0b1901))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xb05a75d5a404e7e74291b2af4b0092ad0c82187999a9c69a631d28692a45be8460594e4d0b37d71ea31c9d1911571509c851cad977527b10536b2dd805acde78 else 0xe7e79e884ae7ddc7aa2f6cc32754e71ae7a6e7e7e7e7e79480e71f43e7314908e702a8db12986ed20e48b1bae7e7e75fe7e7e7e76a97e63d25e722e76858012c) else (if page < 3 then 0x956d8ce739e75eabe79fb7a1b8e1e73561a0e0a5e7363c649614e7df90737fcf7e13e7e716249c66e706c5e74656718acc9be7e44123e77d4f2be744e730e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e787e7e7e7e7e7e78ee7e7e7e750e7e765553b7ccecdbc261b400f74b48b895d0de7624c81bbc9e707e3e76f2938b3c4a793e7e720e7)) else (if page < 6 then (if page < 5 then 0xe7e7e7e7e7e7e7e7cbe7e7e7e7e7e7c2e7e7e7e7e7e75ce7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7bde7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7c0e7 else 0xe2e7e7e7e7e7e7e7e772e7e7e7e7e7e7e7e7e7e7e7e7e7e5e7e7e7e7c1e78fe7e7e7e7e7e7e7e7e7e7e7e7e7e75be7e7e7e7e7e7e7e7e7e7e703e7e7e7e7e7da) else (if page < 7 then 0xbfe7e7e7e733e7d4e7e7e7e7e7e7e7e7e7e785e7e7e7e7e7b9e7e7e7e7e7e7e7dce7e7e7e7e7e721e7e7e7e7e7e7e7a2b6e7e7e7e732e7e7e7e7e7e7e7e7e7e7 else (if page < 8 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7aee7e72ee7e776e7d1e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e786e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7d0e7e7e7e7e7e7e7e7e7e7e7d3e7e7e7e7e7e7)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e73ee7e7e747e7e7e70ae7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7b5e734e7e73fe7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7) else (if page < 12 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e783e7e7e7e7d6e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7)) else (if page < 15 then (if page < 14 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e770e7e7e7e7) else (if page < 16 then 0xe7e7e7e7e7e717e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else (if page < 17 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe767e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e77ae7e7e7e7e7e7e7e7e73ae7e7e7e7e7e7e7e7e7e7e7e7e7e7e7))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7) else (if page < 21 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e78de7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7)) else (if page < 24 then (if page < 23 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7) else (if page < 25 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else (if page < 26 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7) else (if page < 30 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else (if page < 31 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7))) else (if page < 34 then (if page < 33 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7) else (if page < 35 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else (if page < 36 then 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7 else 0xe7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7e7))))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4bc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d4e037013801e9c05e027003e701b80bc04fb80bc04e007c2041010804708104042019c202100c804608084032011c204101080770808403a0118202100e8046100e80640238408202100fe1010807c0230404201f008c201f00c80463005801c008003201600a0022640b202100ccc816403201599010806402f3209700c805e5c0ae03700bcb815c02e0079701b805c00f5c06e017003cb80dc03e017ae01f00b801e6412a01900aca815406a0159501a805400b5406a015002d501a807402b5403a015002d501a806402ba806402a00588024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a003001000440180089101080440138808402200991010804401f0804401e00991047804401f1e04f007801e3c05e011007cf017804401f7807c02200f8f008803c00f3c02200f003de011007801e881240220099201900880264804401200592019004801e48044012007c8044012007,0xdc30dad0d490ce50c810c1d0bb90b8a0b5b0b2d0b000ad20aa40a760a480a1a09ec09be099109630935090708da08760847081807e907ba078b075c072d06ff06d006a206730644061505e705b9058b055d053004cc0468040403a0033c030d02e002b102840255022601f701c9019c016d013f011200e400b60088005a002c0000) else (0x2900c803401600a00490230022900c803401600a00490220022c812408e045c7024811c00f8e057024811eb812408e007ce057024811e7812408e007ce04f024811eb813c092047a203100c80540260114084004ca055026811714092045002e28154092045aa04902280171409a049022cd024811400b9409a049022d5026812408b4109ad0423341088d0010004101f00f0070030010608204082031c102080c40438204101c80870410204101fe0810407e039c105f810407f7e07f01f80befc0fe03f01bdf80fc06e02ffc06e02f00fdf81fc07e03bfe03f01d80bff80fc076037fe04101f807ff810407e02ffe04101f80de080fc06e02ffe04101f80ee080fc07602f8203f01d80dfc8104072019f203901a8067c81040720358203901a8067c81040720378203901b8067c80e406e0358203901b80d66e1359b84466c0b603b00f8070037019009a6c0b603b00f8070037013005a6a1119a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803c01a80c80480149a02d00e803c01c00d4048014b301d80d4067cc076035019f301b80d4067d80dc06a033,0xd1a0cb60c520c240bf50bc60b980b6a0b3c0b0e0ae00a7c0a4e0a1f09f009c2099309650937090908f308dd08c708630834080507d607a707780749071a06eb06bc068f06600632060405d605a8057a054c051e04f004c2049404660438040a03dc03ae03800352033c032602c2025e024801e40180011c00b80089005b002d0000)) else (if page < 3 then (0x6e81f40c205dfa06102e8077e81840ba04dfa06102e8157081740aa04dfa05d02d8157e81840ba05bd903c8164093e40b204900cf90308164033b206102c812708164092019f206102c8127c81640aa019f205902a8127081640aa049f205902b8127c81840b2057c205902b8127c81640ae055b205702a8126ac0d603b01780b0057023005bb817c0ae047aa8526aa135aa8446a80d403a01700b00550290112a80d403a01700b00550290052a80d403a01700b00550220052e815408a015d302b81540a76c0ae055029e881840a2011e20610288047440a2049008f10288124023a2061028812708144092011e206102881270814409a011a204d02480470814409a049c205102780468813c092011c205102781268813c09a011a703380dc05e028013c094046be04f023803e7812c08e00fde04f025811e9a149a601b00b8050026812808800ca603300b8050026812808800ca603300d805c028013409400ca603300d805c028013408800ca503280d405a026012c08400aa4850692135a484be92111a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008,0xdbb0d8c0d5e0d300d020cd40ca60c780c490c1b0bed0bbe0b900b620b340b060ad80aaa0a7c0a4e0a2009f2098e0960094a0934091e08ba085607f207c4079507670738070a06db06ad067e0650062205f405c60598056a053c050e04e0047c044e042003f203dc0378031402b0024c01e801d201bc01a60190012c00c800640000) else (0x7b81e40ee057f207702b80dfc81dc0ce057f703f81e40effc0f207701bff03c81dc0affc0f2077033ff03c81dc0e7ea07502a80d7d40fa07501afd03a815406bea07903a80d7c81d40aa035f207503280d7e81e40ea035b88586e2149b802000e206e03601a00a0030f103881bc0d3e20ef03881bff81bc09e02ffe06f03580bf881bc09e02ffe071037813fa40f2069024f903881a4093e40d2065024f10348194093e40d2067024f1034819c093610aad8429f610a6d84293610a0d8426b61097d842236004001840bc05c02c01400416007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c2081030808784102061028f082040c2059e10308174043c206102e8147840c205f028e102f81740430207f030817f7c0fe06102fef81840be04ffe06102f813ff81840be057c205f02b813e040fa06102eee81f40ba04dfa05d0268077740fa05d02afd02e815403bba05d02a8137e81740aa04d,0xc1f0bf00bc20b940b650b370b090adb0aad0a7e0a4f0a2109f209c4099609680952093c08d808a9087a084c081e07f007c2079307650737070906db06ad06970681066b0655063f0629061305fd0599053504d1046d040903a503760347031802e902ba028b025d022e01ff01d001a201740146011700e800ba008b005d002e0000))) else (if page < 6 then (if page < 5 then (0x8103c8184083020790388186040fa061020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40c30207f03c8106040fe079030c081fc0fa0618103f81f40f37f0bedfc2f37f0b0dfc2937f097dfc2237e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee05f01fff03b81bc0bffc0f606f02fff03d81dc07ffc0f607702fdf42f37d0b8df42c37d0a6df42937d0a0df426b7d097df42237c04001f40f407403601700797c07e02000fa07a03a01b00797c07e02000fa0740360170079fa0fb03e81eff81f40f603bfe07d03d816ff81f40f6073bc85c6f2161bc855ef2155bc8536f2149bc8506f2137bc84d6f212fbc8466f2111bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f207703480e7e41ee07903bfb81fc0ee037,0xb900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d0917090108eb08d508bf08a9084507e1077d071906eb06bd068f06610633061d060705f105db05c505af05990583056d050904a50441041203e403b603880372035c03460330031a030402ee02d802c202ac02960280021c01b8015400f0008c005e002f0000) else (0x39c1520a7013d4829c10e027e7054829c10f6e0a9053809f9c16e0a9053db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7c10508264043c20c1050826704142099048e0828413a099c1050827c133bc0be050027c12c08e00f6e02f014009d04a0230039b00b8050026412c0940445c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20a104c82276413209500ccc8254112019d904c8254113b20a104c825684132095044ec826412e019d904c825c1134209904b82266412e09500cec826412e0959904b82541134209904b82575c13209700beb82dc1320979904b821c02fae09904b821edc132097043cf826412e017d704f826412f6e09f04c825e7c132097043ec8354132095d405a027012a09204200535413209500acc825410a015d504c825410b3a09904a80575413a09904ace826412a085d0058028012208e0460222c01400910470230110010d0058028012208c04400433815c090047822810c00ece057027811e08a043003aa4132089004e482a4132089a904c8244113520990448216a4132089043c081c40c2041,0xde20db30d840d550d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210acb0a750a1f09c90973091d08c708710842081307e407b507860757072806f906ca069b066c063d060e05df05b005810552052304f404c504960467043803e203b303840355032602f702c80272021c01c60170011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x6d833c19604bcf066832c097d60cf066832f6c19e0cd065f403601a00c90630220091be0d7067831f5c19e0c7023ea831410a045cd062821408baa0cd0628117941aa0cd062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820bc05c02c0140040c105e82840830106082f4143820bf0508106020c105f82870417e0bd020c041820bf05ee082fc17a0a1ff06082fc07f820bf04f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16f820b90548267d817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f705b829c12fee0bf05b829efc16e0a704bfb82dc1660a7b7059829c12fee0bf05b82cefc16e0b304bf902e816c0b40598288125e60b705980cef81600af055029811c02eee05f02c015e0aa04700bafc15e0a7017f782fc15e0a7bf057829c11fde0af055829ebc1560a7047df82bc1560a7b805802a414c0a404400a3a01700b00548298148028e805c02c01520a404400a3a41520a5044f482a414e089e9054829c14b520a705282279816c0ae053828810c026,0xe0f0de00db10d820d530cfd0cce0c9f0c700c410c120be30b8c0b360adf0a880a590a2909fa09ca099b096b093c090d08de08af08800851082207f307c4079507660737070806d906aa065405fe05a80579054a051b04ec04bd048e045f040903da0384032e02ff02d002a102720243021401be0168011200e300b4008500560000) else (if page < 8 then (0x7c03801b20d606a03200b1c20d904c8167e41c20d904cf08364192099d906a82640b3f20d906a8267841b20d504cfc83641ae099e106c835c133b20d706a8267781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056df06b834c0afee0df06b834f641ae0d3063ef83641ae0d3f406e03601aa0d20620253d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d50690310128054f506a83140abea0dd06a8157d41ba0d504afa83641aa095dd06c835418baa0d30628157d41aa0d3062ed03581a80d306102480a5e60d7069814fcc1b60d7069eb83541a6053f306b83541a7b60d706a834f801a20ce0660320120050f106882440a3e20e10688147c41c20d1048f883841a20c9f106883340a3e20d10668247c41c20d1066f8834419e091f1068833c19bdc0de068033c1940c60276f034019e0ca063023809ddc0de067832818c08e02777833c19608fdf068833c197a20cf065831fb01b80d0066832818808cec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c404601337419a0c5026e8833418a04dea06703301960c2045012ba81b40ce065830811404a,0xf8f0f390f0a0edb0eac0e7d0e4e0e1f0df00dc10d920d3c0ce60c900c3a0be40bb50b860b570b280ad20a7c0a2609d0097a092408f508c6089708680839080a07db07850756072706f806c9069a0644061505e605b705880559052a04fb04cc049d044703f1039b036c033d030e02b80262020c01b60160010a00db00ac00560000) else (0x2000f107603a01a00b00387883a41a20718083c41d20718083c41d20d18083c41da0d1f107683a41a30107883b41d30107883bc1a3e20ef0748346020f107783a6020f107783b7c41de0ed074ff03bc1d40e606702b80dde20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0afff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0ebf107482a40d3e20e906482a7e41e20e9054f883a41ca0a9f1074839c1530007083781b80d80680282000e106f03701b00a00304001c20de06e03401400608003841b80d806802800c1c20d90688187841ba0d1030f083741b2061e106e83641a3c20df06e8367f81c00df06d035813c05efe06f83681ac0ce04f017b7c1ae0cf02fef836c1ae0cfff070837c1afc20df06d835ff01c00dd06d035013805cfd06e833413bfa0dd06a8177f41ba0d5066fe83841ba05dfd070837413bc20dd0668177841ba0cd04efe83841ba0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cdfd06e836c0bbfa0dd06d8357741b60d5066f083741b605dfd07083741b7c20dd06d8337e81bc0dc06d834819405a,0xd520cfb0ccc0c9c0c6c0c3c0c0d0bdd0bad0b7e0b4e0b1e0aef0a990a6a0a3b0a0c09dd09ae097f0950092108f208c3089408650836080707d807a9075206fb06a4064d061e05ef05c005910562050c04b604870458042903fa03a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x19700b6541299500a6441218f04763c01d890446240110007f83f81fa0fc07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b40d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c806383110107883041030107883841830107c83c41830107e83c41830107f83c41830007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0f6077037817c07eff07b82fc0fffe0f707782fffc1ee0ef06fff83ec1be0bfff07d83bc17ffe0fb07b82fffc1f60f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83d41ba07dfd07d83740fb0007c83d81e80e806c02e2000f907b03d01d00b803c4001f20f607403601700788003e41e80e806c02e00f1f20f707a81e7f81f00f707903981ac076fe07c03dc1cc0d605b01dbfc1ee0d703bfb83cc1ae077f7079835c16ffe0f707982dfe41ee0d703bfc83dc1ae0b7f907b839c1affe0f907b835ffc1f20f7073ff83e41ee0f3fc07c03d41e40e405a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3f01f00f50720350168074fd07a83540ebfa0f50728357e41ea0e506afe83e41ea0d5fd07a83cc1abf20f50798357f41f20f5079fd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00b00384001e20ee0760340160070,0x13991383136d13571341132b131512ff12e910f10ef90d010cd10ca10c710c410c110bba0b630b0c0add0aae0a7f0a500a2109f209c3096c091508be08670838080907b2075b070406ad067e062805d205a305740545051604e704b80489045a042b03fc03a6035002fa02a402750246021701e801b9018a015b010500ae00570000) else (0x1fa0c104881f4082011f706082440ee041008f883041220710208047841820910308104023be0c1048817c082011cd060824409a041008e5830412204b0208047c41320910388064023c20990488184032011c104c8244082019008e0825412204100a8047f41f208f03e81e401f008203fe0fefe83f3f20f8fb83dbea074f881c3de0eef781bbd2068f08383be0deef817bba0dcee8173b20d8ec8163ae056ea8353aa054e9834ba6052e88343a2050e7813b9a0cce68133960cae5812b920c8e3831b8e046e283138a044e081037e0bedf80fb720b8db82db6e036da82d3660b2d980cb5e0aed780bb52028d3829b4e026d0828342020cc80632e096,0x7e5079c0753070a06c10678062f05e6059d0554050b04c204790462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 12 then (0xff07c83c40fe079038fe83e41e207d03c81c7f41f20ef03e81e40dff20f107081e40e2061f907883540f207102afc83bc1aa0790378157f41e20cd03e81c409bf20f106681e40e204df107083340e2061026fe835419a07d02a8137c41aa0cd038815409bfa0f906081f40f2041fd07b83040fa077020fe83c418207d0388107e41e20c103c81c4083ea0f106081d40e2041fd07083040fa061020fc83841820790308107dc1c20c103b8184083ea0e106081d40c2041f107083040e2061020f7838418206f0308107f41be0c103e817c083fa0d906081f40b2041fd06a83040fa055020f0835418206102a8107f419a0c103e8134083e20cd06081c409a041e106583040c204b020f083141820610228107f41820b703e810406ffa0f105381f40e2027f9078829c0f2071013f8833414e071026809ff41820a703e810404fc20c10538184082027f907882640f207100cfa83841320750308067c41c20990388184033f20df04c81e40be019fd06a82640fa05500cf0835413206102a806784196099030812c033c20c504c818408a019fd06082640fa04100cfd830413207b0208067d418209903a8104033e20c104c81c4082019ef06082640de04100cf0830413206102080675418209902a8104033960c104c812c082019c9060826409204100cf0829c13206101380670414e099020809c033fa0c104b81f4082017f1060825c0e204100bf0830412e061020805f0414e097020809c02ffa0c104a81f4082015f106082540e204100af0830412a061020805734182095026810402bfe0c104881fc082011,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x6702b809c02ecc057013005d900ae02400bad015c0340177c028c0f1c00a3030700180047ac056011ea01500479804c011e40120047860a3c3011da028c06968034011fe024c0f9f009303c70024c0c19009302461824ed0126034a3049c9808ff812007e0087e02400f8010f804801e0021c00900300043581200560086a02400a8010ce04801380219809002600432012004800848010c0216c09001b0042d012003400857024005c010900118043f80fc00bfc04581f3f00f800bf804581e3e00f000be00458183800c000bd40458153500a800bce027002f3009800bc804581232009000bc3045e1802ed8116036b404580d2d006800bae017002e8c11716023a3005c9822e4c0172008b008480040017fe0fd07881fc0fa071,0x8db08ac087d084e081f07fd07db07b90797077507530731071c070706e506c306a1067f065d063b0626060405ef05da05ab057c054d051e04ef04c0049104620433041103e203b3038403620340031e02fc02da02b80296027402520230020e01ec01ca01a80193017e015c013a011800f600e100cc00b700a2008d006b00490000))) else (if page < 15 then (if page < 14 then (0x3801ac06002b7f03500fc054fc06a01f00a9f00d403c0153801a806002a6b03500ac054fe06701f809df80ce03e013be019c0780277003380c004ed4067015009dfc0cc03f0133f019807c0267c03300f004ce00660180099ac0cc02b01335019805402667033009c04cfe06401f8091f80c803e0123e01900780247003200c0048d60640158091a80c802a01233819004e024660320098048fe06181fbf018607cfc03e010fe0186078e00618183800c0043d40618153500a8043ce027010f30098043c8061812320090043fe05b01f806df80b603e00dbe016c07801b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036c805b012006dfc0b403f00d3f016807c01a7c02d00f0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034b402180d2d816803601a7f02b80fc02efc05701f005df00ae03c00bb8015c0600176a02b80a802e,0xb0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a2067306440622060005de05bc059a057805560534051204f004ce04ac047d044e041f03f003c1039203630334030502d602a702780249021a01eb01bc018d015e013c011a00eb00bc008d005e002f0000) else (0x29810fe80f406bf408203df603b019fb01f80eff01d80cf880c402304062011c405e01182031017f681b6f407bb401bb404b28037680c71012ed015d600dac04b5602bd602f015f602f015d28097280d404ba809400b9808e5011df01f807ef807c01f0807c01f7404201ddb02ddd80ee7c03f3a01df802fb00efc03b1a00d9a011006c401a0059600bf005c7007801e7007801ee00f003ce009003f802400f1402a00587003c280163003f02377ec4358ff03f00fc07cfe07c01f80f1f80f803e01e3f81c007e0307e03800f8060f807001e00c1fc0d603f015bf01ac07c02b7c03580f0056,0x72e071a06f906d806b70696067606550634061405f305de05c905b505a1058e057a056705530540052d051804f704d704c204a10481046e045b043a041903f903d803c303ae039903840372035f034d0338031702f802e402d302b20292027302530235021401ff01ea01d701bf01a701780149011a00eb00bc008d005e002f0000)) else (if page < 16 then (0xa7051d2828f7c17e09fbf04f823f7c13e097bf04f825e7c12e08fdd04e82567412a08dda05d02781380920456d822eec117b6093bb049ed827e7c1173e093bb04ece822e741273e09dd3049d9824e5c1272a093cd04682167411a0859104682172c1175608b8f045c6822f1c14e087a704b821e9c11e08797047821f1412a0859504682170814409204502181098608793043c5821f0c10b4608593042c582161c10bcc0a6033f6073019f7039814fd81dc0e7f40da04dda065026fd0368197e81c40dbb40d604dfa06d035fb03681afb819c08fdc0de067f3039f581afd816c0a7ec0be05b,0x72c0717070206e006be069c067a06580636061405cb05b605a1058c05770562054d05380523050e04f904e404cf04ba04a50490046e044c042a0415040003eb03d603b403920370034e032c030a02c102ac02970282026d02580243022e021901f801d701b60195017401530132011100f000cf00ae008d006c0057004200210000) else (if page < 17 then (0x7d83cc1a7ea0f3059fd83d41e7ee0f5079f883b419bfa0f1076f5832c157f60eb055f783ac197f60ef075f3831c14fee0e7053f7839c14fde0e7063fb83bc1cfea0e5052fa839418be40ea07303901840a2f3051f9830fac147d60c3f3075f3830fcc1cfd60e7e5061f98397ac1cbce0e5db069832fec1be0dbdf06d832fec1ba0dbdd06d832f741b60d3d3061e5830f1c1878a0c3fd06082f70417a09dc105e82eeec1660abfb05f82eefc1760abbf05d82cf041620a9ec05e02c01540a4046768237b417b7a08ded052d28236f414b5608dbd055d58297ac1760abbb05782af941520a5a90528216cc147560a3,0x76f074d072b070906e706c506a30681065f063d061b05f905d705b505930571054f052d04e404cf04ba04a50490047b04660451043c0427041203fd03e803c603a403820360033e031c030702f202dd02c802a6028402620240021e01fc01da01b8016f015a01450130011b010600f100dc00c700b20090006e004c002a00150000) else (0x1d00c205c02bc1520a20490228110028e004802000fe06102c014009e0300178080022008fd07883a01a00c105801c2000ff07b03981c80de06102f815e0a204f027012408a03f7403081700b705802a41440920450220051bc0be050027c12c08ed606401e40b2019f406c030c128054c3054829c06e027f9078830417c0a90500103b81bc0c3047013b781a00c3047013bc41a00c300880365c11408401b805f2012e056024006002fe20e105002441180880085f01f808003e81d00b804d01e4001820b8058028007a035ea05982b81560a204500ab201820bf03f812007ff00c504281e0092045cc04e024011a08a0427703781a00cf06502b813c090045013805e011e106e835417409e049022af80fc04001f40f407402e44012006d02800c00400110047e83ec13c09c04902280f77c07e02000fa07a03601540796007002000fa06102f01540a0049e406a032018a0c204201540936007002000c205c02c015c0a004fc205482881320920450226000e106f036019a0a003076037019e0cd0620230099a807d030817407401e0030012c00e004001f40c20550280124041dd03e81565c11005702400dc05001800bc04c020008803ac00e004001840aa0500268124041fa0f907a83a81cc0c20514001820bc05c02bc08003fc804801a00b005002481100600200088030011e40f107783901840af0515f410007103701b00d005001852019006803081540a004d02480222009002800fc06001f008803280080030810407c03c01c00c00337807c02000f206802a80e006a019bc03e010007903401600aa03801acd016807401c00d4064014fa05f02f01760b20555f81fc08003f81d80dc06102780fbf81c008003f81d80dc06102c014009e03e0107402e01600a30147e83841ba0ba04f0248115a80b404e025412408402a80d7041600a304c80a001300070836c1b00d00500182900c803c81a00ae05002781240110007883b01d00e106482c00e10007883a01c20cd05801c2e01600a90530290132028004de01f008003f81e40e806801b80d7ec1e60b3,0x17bd1740169c1646158714fd14b41478143c140013aa136e133212f612ba1271121b11b71160110a10c11078102f0f980f420eeb0e870e310dcd0d5c0cf90c880c320bdb0b850b220ab10a8e09f60985092f08d8084107eb0787071606b2064105d0055f050804bf044e03b7037b032502c20279022201b1014d00f6009300220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x5a808c04400300110007c83a01c20d505c01e00eba80ce057015002200fdc068030c0994008003041780b8058028010003c01a80640232e05701b806e03001780a801d7c07e02000fe07d03a016c0ab2e05701fc09e03e01800bc05400ea004001820bc05c02c014008001e00e0032011a0020008203e01e00e0040011c105f82d006c0340174d016809503a00f007003501200667411a0860087083541700a004e8264110018c8054829c090037013ec02dc1520a004c822010e018aa03500fa07402c015409a04900a67032018e0c2053821809e049be03f00fa079036015409a041dc06c035418609402a7402e015208d04400a2f00f804001f40f206802a81240714c06601b00b805502681240233a07d021c001fe0f107603a01a00cf0584401e20e1058028012208c04401400600200088030011f20f106082f014009902053019807d028010c0237807c02000fa079034016006a019f9078838419a0a90387c035010007d0340184086038aa03500fa079030810f581a262009002800c004a0200088022000f1074034017a070e805c02dc15e0a905200a22009904801640a004100c8044019de0da067032c18408a0257083341780a004e8252980cc03e81840a0043a483e010007903a01a00b0038be03e41ea0d504001f40d805c01e5801c008003e81840aa0500100067f41c20a004e825011801ce106a82f014009d042f883b01c20dc0620230098043f107603841b80cd0620230099d80ea06e036819a0c4061023011404c0256a03300e805c02c01540a004d021d3019805c0280134094044b80518264122028f907882e0146028fd07d03d01d80e105e01f3a01700a90530220051b00d706a83081700a2050026412408a0440063601ae0c105c027c13208800c5f01f807d03c81b00b8055020ff83841be0ba04e0248115d40ba05702ac14408aa082400a003001000440180088003c41dc0ec07083241600a9f107082c014009104702301110007883b81d80e807083341614806401a00b00500268124022005,0x1743170516a1165816291591152d14c9145813c0135c131312a21273121011c7116410f31090102c0fe30f9a0f290ec50ea30e3f0d8d0d370ced0c7c0c330bd00b860b6e0b0a0ac00a6a09f909a3095a091008ac083b07ca0774072b06c8066505db056b051404d8049c044603fd03660303029f02490200019c013800d500710000) else (0x77439105c00e3b81c782e0071c80d9c160030e386ca0b001845a21883600b1b30cf415402ad906760aa01567831305000833a188828004130092e0ec0366282d504b025002c014c485aa09600b6242d504a00527513041e8074c4811c08c0440038018008ba85a9051027804401eba45a7051027804401eba05a7051008ad415fc13801cafc08a04302100140060025540450210014004aa808a043002800dc0c1d40e607201a80cc064cc063705d00eb2f18d417403acc20c80610120085a28cc20c202168832f8308085b68d8a0d602b6ef0700183771b141b405adb60da02d6b306a0153591a2419804cd160cc0266da359eb2345e5e31be38308e36307e34306e102eae0e2e9e0c2e8da82c0da62bfcc024cc9822ec9622dc5c21ac5a219c34206c32205c30204c0c1f2c0a1f1c081f0fc43bbf807739e0c573a189e202d5aa808604200180093ac200080,0xa670a360a0509d409a309710940090f08de08ad087b083007ff07ce079c074406f806ac067a064805ef05b00571051804e604b404750443041103df03ba03880363033e030c02e702cf02b7029f0287026f0257023f0227020f01f701df01c701af0197017f0167014f0137011f010700ef00d700c000a90092007b006400250000)) else (if page < 21 then (0x3381680ae04780d001f6007002000c205c02c013c041a00bd0500244110010e106a031416809c04a8248108061022eb83541700b704c8250110018f406e036c1b00d706a82500a96007002000fe079030815c09a020d805c026412608800c7c038010007f03c81a00c205702680e0041f40ee07603ac1940aafd06d83601ae0d506202500a97807c02000f2068030815c070037b00380100079030815c0a004f0107e83c41980c8050026412207902400e7f41e20c105c02c0140040b805802a414c08804280a3381900ae04f023c10c048ff07e83ec1e20ef0720308145fe0fd07d83981c80c20517f83e41ee0ea07203081457907f02000fe07a03b017807d7e07f02000fe07602f013c06e02fd705c02801320940440063e01c008003f81e40e806102e01600a004f01c00df2012e04801b806002f880a404a0230110085c805802bc1520a404c82200900360147f83c81e20ef0720308145900b805b82c014808804381200510007f83c41d80e705802a40e1820bc05c02c014007f01f80be000ff06082f016e0b005002676603701adb82c015e0a90520264110028ff05802bc1540a604700bbf41ea0ea07303541840a2ff06c035c1a40c604b015af20b603b00f8070037013005be016808003c81d00d005801e00e006a02400a7d82b81560a20455e01f008003f81e40d006102b80e3f41f60e6072030814409e04e0248115fa0fb07303901b60c20517f03ec1c00df06702780bdd80c505e02c0154085a20480218108010f106783201820990240042000fd07783b01cc0e406e03081780a203e7e83d41a807903a8152000fd07d03b01aa0bc03e7c03500b204900ccd016807401e00e006a023b083980ec06e034019c08c026be82e80f403e01e00ec06402abf82e80f403e01e00ec06402ab082700b803c010007402800cbe821808c02600b0038010007a4821808c02600b003801000788821008802400a0030010005a4821008802400a0030010005a0821008802400a0030010005bc821008802400a0030010005f907760c402277438f05e02e0078038,0x17be1775171116c8164b15e81585151414cb144113f81395132412b3123611e0118a113410d1107b10250fc10f500efa0e560e0d0dc40d470cf10c810c1d0bba0b560b330ad00a7a0a2409ce096a08d30897082607a9075306fd06b4067806220597054e04f704bb04640400039c033802d40270020c01a8014400e0007c004b0000) else (0xe605b02d015c0a704300d22208402200d4048019006002000bc20cd05802801220880085a706602740990007883b01c20cf05781c2000ff07b03b81b60be03f4001820be05c02c00c2021008df01f808003e81d00d805b01e7f02d010007f03d01e40e805e01e00ec07003701a80925c0cc057013007c030015009801da241b40cc02d01324010005002080f8078038018008002200e0045c02c01520a4047821c05140040010407803701a80c005e020f205b02d01660a204900dc06b55011400a0030012aa02a414e08a017809c015e40f107503a41840a905168827811e0860278046c00e004001f40c205702a814009f7807c02000f2076034016006bdc0de067833418c08e0275f01f808003e81b00c205501aec03141700a004c8214031b80cf066831015604ce0607203501980c9fe0f907883a01b00d705c01e3e01c00d406402e014009904a02200b00188003041780b805802640c2021008c40120050010004401c008b003800fa06102f01600a0020ef05f82ac14408a9c03801200300109c04001c00900180087e03b01c00d4068033418809c0460170099f80ec07003741a80d0066831013808c02e0133041420990300043fc1e20c105e02e016e0b00205c02801320930440063a01900b004401e409004101cc001fe0f907b83c81e20e807203081600a20384001f20e806c035417007d03a80d7c419a0a00488220021e40f107683981840a2f407983601aa0c405982500a9e20ef03f81bf741960ba04f027012408af10708308144099049024411808a0087603841a00cd06202300ba04cdd06a833417409e04e0248115aa0c105b82801320880438062c20f804001fc0f207402c015c071fe0df06b82e813c09c049022b54148099046022010a045bc03e010007903a01a00ae038ff07883b01c20d005802bc0e1f80f407003601aa0cc062027012805c02a5e01f008003e81e40d006102a80e30816608a0430213f815c08003f81d80d605e01f00c005e02a0134001fe0da06082f016009c04c8248114040ff06d030417e09c049022b681820bf057827012408aec068033418808c03081740aa04c,0x1860180a17991743171116ba166315ff159b14ea1479143a13a3134d12dc1279123a11e1118b114210d1106d10170fb30f5d0f140ed50e720de80d770d200cbc0c800c440bfb0b710ada0a9e0a3b09f2098f08f70886083d07f407910762070c068f062c05c9056604f50492043c03d8037502eb027a023e01a7011c00c600700000))) else (if page < 24 then (if page < 23 then (0x38419a0b0050024411c088d505c028013209604400636018209904b0250110018fa06082f81760b2057cb815c06e01f00c005e017003e203081520a204c825012408c045021620090030813406002000880237715fc1840a2021008b3016a41740a204f008a8007f03e81040700370180082e015e0a9052022010e028a403200d0055028012408c008d506682a4128088042c4415c06e01f00c005e02600750412004f02680bc040011ef07382e015208801444012006d018008002200e0045e01f008003f81e40e806802b8156aa0228092011005002754148099048822010a045fd06a828013a0990465041f008003e81e40d005801a806640100050027810407c03c01c00c005e02000880222009002681240600200088022820ae04801b80a004f01f00c005e020008cb815c07f02780f806002f013003a2009003081240820300088030011f80f804001f40f407903b01d00d805801e00e3e81dc0ec075833c19a0bbcbc5a705100e804401e9a02d00e805501e00e006a005fa07703ac1940bde106e035417809d04c8232000e106e036019e0a00305f81fc08003f81d80e206102780faf808003e81e80f206c02e00d75c1aa0b805b828013209400c7f83c41820b70500264081c0c0fa072036819bf41e20c105c02c013206101080478185fc1f80f804001f40f407903b01d00b004901f00ec06f7d05a01fc0f407903a00ec06e035be81b007803501800a8022005c105e02dc1600af0500264081fa0dd06682e813c0920454001fe0c105b82801320408003fc1820b805b8280081aa0cd0520264118088042f083401820910460220021a00b0050024411008500844012005002480c005e011006001e000c105f02e0140040be03f010007d03c81b00b8035a403200d006102b8140092008003d2019006802c015c0a0049004001ebf82d00695502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003c8802400a004901800800220058003fc1dc0de05f01e40ee037e004801f40f206102c014009a03001000440115502900c804501a00b005002781340920110050022f20c804801a00be058028013c09203000880300116007001f40f206102c014009a020,0x196e191818c2186c182317bf174216de1692164615e2158c152814df147b142413db1377130612ba1264121b11aa110610a210170fa60f350e9e0e480dfc0d980d5c0d060caf0c3e0bda0b770b210ae20a7209b1094008dc0879082307cc0775071f06c90673060205b8055404e30472044d03b3031c02b8025401bd011600710000) else (0x37c1b40ba04e025c12408aaa03500fa07902c015409a04900a5e410004101f00f007003001044013209002c81400600190088033b01b80d50680334098045006fe83841b00d50680304140060be03f00fa07902a81340834806401a00b00550268124022008f806402000f206802b814009e04901c00dc011fe0f907403601820b805b81e3fc1c20c105b8264081b00d705c02dc14009904a0223f41e20e1066831011804cd805c02641280880208084023c0c0fe07d03d81980c9e80dc06c024c0a9ae0be05c028c06dfa0f503c81d7f41ba06102efe83e41ec0f407882e0152078ff07c83d01d00d805c01e2800fd07c82f01700b0050020008203c01c00c0041ac0bf053825c12408600b5e01f007d03c81a00c205801c00d6f80fc03e81e40c204d01afe83841820b805802800818e0b6057029c1440268803401600a004602200a004901800800320110066702fc14e08f045021801dd80e106c833418808c0308132900c803401840aa04d0248023a41a80c80628308108055024d7f07c02140f15fc1f00c205101e2bf838010a0608d042813000dfa0e1068033418808c0267083241820b804c82581100188803401600a004602200a003001000440180088802400c204d02080c0022008aa808a0248064014009be03f00fa071030815406bbb8b4e0c2051016808403a011007a20090038813404001100476037c1b60d0067833411804c8003f41e80f307603701b00d505e02500a96007001f40c20550280124082020b802000e206c034014009e030017c001e20ec074033c160070e005a02000fa06102a81400700350120080033fa0f907603701aa0c103e4d016807401e00dc06a02400a50410804d02480d4048019002fe83e41d00d806a830417007888024009a04901800bc022007f806402000f207403401600a004902200e0011fc0ec06e034018808c03f0133841be0cf05d027012408afe070037c1b40ce04f018409ffe0f606082e016e0a604b00da900c803401600a0049022001e900c8034016009a04900880166c0b603c815c07c03801b8098033980b4e0db05100e804401e,0x182a17d4176316ff168e162b15c8157115001469140613bd135a130412a11255121911dd11ae117f111c10c610210fcb0f5a0f030ead0e640dbf0d690d060ca20c3f0c0d0bce0b9c0b6d0b170ab40a1c09b8096c091508a2084b07e8075d06ec067b0624058d053704d3046f040c03a8031102ae025801f50192012e00ca00590000)) else (if page < 25 then (0x1fe0df06b82e814209c042e683101840a9051026412809204502165c0ae01f00c005e02a013004400ff80f806e03581a80d0064028812408604202000d00580208047f010c08403e6e03501a00c8051024810c0840267203501980c8042017808802200f0050012d810c08401b700218108060d404302100a9ac0c8063830814e08602b8127b01b80d006202d811804c01b7e030814409204502100f8042002440120050018008002200bf80548264112078afc0920450218014006fc06401f40f206802a813409204100880232012006802c01340920300100044010005de06c030c12c08a04302100adcc0ce064031c1840890430210093bc0d806b830c12c056e606f03601ae0d206703201840960448218108056024de01f008003f81e40e806802b81275015c05a02a010807401c008803c0097807c03581a808003e81e40e806802480e2bf83381840ba051027813804e0216c02e01400990498063f812408a03f0124022009afe0fe03f4c8224090028afc5550494cc0b403a00f00700156808403a011007803800a0030013901a80cc064021008801400600254c08402200500180094b02100880140060025802aa8248120010c40320150098045021008801400600244012008402801100600140090030012d010807402f011007002200f0050013f81f40f6066032010804401e00e002aa40d203901680ac05302157f0660133f01f00dd04001f40f206c034015409204101c53019806c02801100176107e02000fa07a03a0173d81bc0d806b833c12c056023c001fa0f407602fc17809e04e024811407c8003e41e80e805c02640c2059024ff83e41820b80578280081600a004882381100850084001fe0f907a03a01ae0d505c7e83c41820be0580264081fe0f106783341820b00387f83c41820bc05c02c008003ffb07603ac1780b00520233fc1820bc05c02c0140040a603300fa05502681240239009003401600aa04d02480c00400110046402400d005802a814009a049018004401c008a482400a004f01800bc02200c0046f836817e0ba04e02481157008803c41de09004001c40d005001800800220088003c41d80e8070833c1600af,0x18d1187b17fe178d16c216931623159a156b153c150d14aa144713d71380134412f8126e11e41181111110c810170fa60f290e9e0e2b0de20d8c0d670d380d130cc90c5a0beb0ba10b570b180a9b0a1e09a2092608cf08aa081307c90772070f0684061305bd0567050304ad045703f4039e034802f1026701d0015f010900640000) else (if page < 26 then (0x15fc1a80ba051027010a05400e4001fe0f1076032016006102881200230007883b81d80b003081440235fc16c0a204e00dab810c08401776034019a0c404581335019007d03c81a00b005502681240280110046402180d005802b812408802f0130058022008003fc03201520a204c825010c07803401600ae055013006402200ecc06401f40d005802a81340920110045540640240114086034016009a04902200c004001100552019006802c0124088021008803ef20d606602b810a04c024809802c0118003b01c20db068033413208c0300133f01e20e1068821810807902a8124082011fc06a032011608604201e40d004d0248104023d80d0066830c11804cfe07d03d81e40ee06d021008803c01c0054b81e20ef05701fc08203001780a804dfc0f107783a81cc0ce05701fe000e106f03701a00990306402a414e08402400daa4132089011f082e016e09f04c8250110018e106c03081700a7051026412c09204882280c2011ce043021009d9c0ba04f027010a04e0248044013d80e106d833c19a08c0265f01f808003e81e40b8035006fb82dc0f2077e906b03381900c706101272012007903401540a00490180080022005a4035019008b04201e40d0050026812402348097032015c06e03401600a004902300f806002f0150084023c20d805b82a41320880438104042011f804302100f1fc08604201fb2013c09c042812005e011007ec02e01400990498223b01b80d0066822c099100480140060020008803000f980860420133e01c008003f81e40d006102c015c09a0350105841f008003c81d80d005801af003300fa079030814009a0490220080023f00e0064021810007d03c81d00d006102b81400920260100038010007cc06401840a2011ec06a834011604cb003801aa0d006182000fa07903081600a0020ae04f024011e08a04300bc023f00e006a032017009904a02200c20580108047901a80cc06403141840550247f837c0c205faa80c8048022810c06802c014009204401800bc0400110057e83c41c00d40668320144092048022810c08404001840b005002700c004001100470024010006102a81340920410088023f01c0090043021010007903081540920410088022200f607703b01a00be05c02dc15c0a2045021810805002600d80600200088033d81840be05c02dc14408a043021006dd80bc0580290117980920450210098004ff06c035c18609602b6a03200f206102cfec0fe07d,0x1c0d1ba71b291ac51a861a571a0e197718d31808178b16d7166615e8156a14e014491400137712f91296123f11f611c7116410c0109110210fcb0f670f380ee20e580dcd0d010c840c550c260bc30b7a0b310acd0a9e0a0709a30919083407f807bc072406c1062a05c7059804d703cb034e02aa01aa012d00f100a8005f00230000) else (0x3f81f40f6064024811c08402200f00700140079701fc0fa07b037011c07c030017808804201e00e004401a00ab4e0c2051024810c08403f81f40f6042011007b1b169c14409e011007b901a80c806282100898dc1b40c205d01fc0fa07b0217f03e81ec08402200f00700140060027f83c41c20cd05802bc0e10007e83c41c80e106683081780b005101f00e1f80cc04302100f2055028012408200cbc832012006802c0140092020008802000f36077035816c0b005782a812e09203c815c0820370137203501980c806283080930007f83c41cc0e406f035c1840be057828813c09c04902280fd3605b01fc0f204101b809802dd80d006102881240860420150099f808603e001af20ae04801b80a002f013008002200efc04381f000990086034015409e0490130058022008003fc03b81c20cd06302e813808e03c013b580b405602100e803c01c0030013d81b00c304b0218108056ff07983601ae0d506302580adc20d904c81580a9c20d906402640ac048d606a01e40b2049b8050026412c08803c81640935fc1f80c205101f2000f107703b01c209103870033010007d030815409a04901000473019007d034015409a04902300440118e418407f03e81ec085c00c804001a00c205c02a8124040011002c001e20e106c033c1740a004e0248114060f1068833410c084017804401fe20d1066821810804e880240116084028012406002f0100046c00e003f81f40c20570280124041b00b7054826410e04101080475819c086042012408f5209904902240174c066021810807d0360154092011f606f03601a40c604302100ad900860420122fa0c803401600a0049022001f801a809004001d00c205c02c01540a0030010004400b0007e83c41c80dc06803081780b005101f00e15c09004001c40d806802780c005e02601000476819e0ba057827012408f0457c03981ac0c205c02a414c09904b024811408901b70032010007903401840ae04f0248080022008d604302100ada60c2054828813208a044e102f81700a2045021810807e02b00db081700a604c822810c08403f015806dc00d505c02dc132094044018009204700c001f801aa0b805b826412808803c816409341048018409a030010004401141078838413208804281400600200088030011e20ec07083541160860420133e01520a704201e006d0007083781ae0d005002640c17d06403140d005802a8140092008,0x1baa1b141a4819ae1962191918b3183717e1174916cc1641158f1539146d14091399136a12ec12bd123311b6114610f0108d105110080fcc0f690f2a0ed30e560dd90d8d0d030c780c150bcc0b4e0add0a7a0a3109f50984092108f2088e07dd074506ae064b05a7051004e1048b040e039102fa027d02190181011e00d500710000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x3fc1cc0c306082fc16c0a9053828810df80cc04001f40d806102a814009a04901a8033d01b00d50690334128054ddc637045d202200c804801a00b00500248080022007ee06182380fe06102f813a200900368140060020008801e2009004681400600200088022800f806a02d815c08002a010407803001073030816c0ae054829c14409e04e0248114086003fb03081700b2053025811408604200daf814807e032010007f03e81d00d005c02c01540a0049011007803800a0045b0288138092045021006c004afc092045002800c004e0066021810808003881840aa0490100046000df06082e014009f020554070033012008a03e81e40d806102c014009a0300100044015fe0fd07d830417e09c049022a000da06082f01700af050027012408ab882b8120071028013c07c02f008802220090028012406002f015804400ffc0e004001fc0dc06102e01600ae05001f00de000fd07a03b017806102e8136aa024411e08a027803c015e80dc06d835c1aa09904a0153f41d80d0067833417409e04e024811808a02678833c1840a2050024812208a04400438019807d03c818409a0490100017c41c20a00488238110010fa03f01ec0e406a02d00e803c01c00570032010006803081700a00490220104032007e006402000fa06803081540a0049022008000fac0c205b028813c09c04b824811408601b6102d814409e04e024811408601b001a920e004001840bc05c02c0142e013209604a02441100610208087f01d80e006d03501a00cd062027011805c0267c035010007d03c81a00b805802a813409203800a7b035c18609603f81840bff80a905382100f8036a4032011006802c014009204402100a00440180080028009f00d404001e40e806802e01600aa04401c00535016c0ae02a010407fcc0c305b02b81520a7051021bf01f008003e81e40d806802e016006a019d006402e01520a405002441100480140042e01460990140042000f107083601ae0cf0500182000ff07083701b00b6050026412e092043018002d1007883841840a204c824811408502681240600200088023fc1fa0f407883981c80c205e02880f9f00e003e81e40d006102a81400920370107a03601aa0c304a0152900c806281a00b0055028012400f7807c02000f2074034016006f4106401a00b005002480c0040011006001e2c1080060027c032010007903b01a00aa05002480e0022005a082100aa04401a8030010005f806402000f206802c015c09a04901c00dc022005ce04f024011e0860278047f81f40f606a033019008402200e004401e00a002430210087d80e1066830c11804c,0x1df21d751cde1c881c631bd81b821b1e1aba1a2f198b190e181b17b8176c16e2168b15bd155a14dc145e13ed135612f212991236119f112210b2105c0fdf0f480eb10e270daa0d460cd60c3f0b9b0b450afc0a3d09a6095d08fa087007e607aa074606a105e2056504db0492042103bd03320303026c02080164010e006b00490000) else (0xfd07883801a80cd06402dc1520a204c824811408904001e40c205802800bc0400118003c81e20e8072033c19a0c2058029e000f107303041780b8053826410c08403f01039816c0ae05382181090006082f01700b003f80fc05f700a904c82240500108003fc1f20f107603a01820bc05782640f31007b03b01780ba05c02c015c0a40510278138096049024010c08402b014006c020008fb03a81700b705702ac14409604500dbb81ae0d0067833415e0ab0538278138092045013bb81ae0d0067833417409e04e024811c08a02777036c1ae0d0067833411c04eee06d835c1a00cf065023809d5c09e048023c114086017801ef80fc04001f40e805c018f7036c1ae0d0067832815c09e048022809c02f008fc02b810007f03c81d00d005801b80c005e02a013003b981c00c805702a414e09904b822810c0680300160092044008fc032010007d03c81a00aa04902200d4040019004001ed383981c00c805d82ac1520a704c825c11408603401800b40580248110011dc0ec06803341900ba055829c13c09c048022810c0610288123e01ec0e606402f81700b205582a414e09e04e025811408604001fc0e806802c012006002f008fc035010007d03c81a00c205802a811006a019ff07883b01d00c105781c3c41d00cf06682c015e070ff07883041780af04c8102fc10007f03041780b805782000fe079037017806ff00e003f81f40f2068030815c0aa0209c048021c0380100027e033019009003e01a00b00490180080022008002dc010007f03e81c40d005001800be000ff070834019a0c105f82701320870304001e20e407083641840bc058028810e07c03801840090007e83c41c80e106c83081780b005101f00e00618003f41e20e6072038419a0bf05e028013808703e0183c419a0c1050024411c088bc832015c084034016009204401f00bc04c02100a004400b60070037c10007f03081700b0050f106082f01700a004081e40c37c0aa035010007d03c81600ae05502681080780330110078038014005001bc41de0ae037c001e20ec07083301900bf05e02c015c0a404e024010e07002400f804c020008fc03041780b805802800fa07903401600aa04101f00dc060020bc82b812005001f00c005e026010004401dfc08703f00132012006802c0134092030010004400ba80cc064027813809004381a00b005402480c0040011f807002000fa07903401840aa05001b8083e012008003c81d00d00580280104032011006001e9011006402400d00500248110040011004001ef80e106e835410007d03a01b00790007083781b60d80680334141ac0b604b822f9816c0ae053822fe016c08003f81e40e805801f00e006e02600b7c02fc16c08003f81e40e805801c00dc04c016ea05f82b81560a204566022810e0550248117841820bc05c02c01400810388186c0830814409e04e010804555029011006a8320148099048022811008503401400920300100044014007afe0d4061028813c09c02a5c028013209604401e40b2055e605b02b81520a7051024010c010,0x22d421c8214a20b2206920051fbc1f311e171d9a1cf61c5f1bfc1b991b361adf1a3b198a18bf180e1719164e151b1484142e13d8138212dd126012171173110210770fc50f200e6e0e180d590ce80c850b920b630a630998090d08de086107b00726068205ea0579051504e604aa0413037c033302ea027a0221012c00d300700000)) else (if page < 30 then (0x5f4120050018004401c00c0047c03501900860420167e019009004001e40e806802c01400920380180044018008003f883841840c105e02e0144099049022810a08003c813409203c00c8044011e20e105002441100850087502fc1560a70457c032012008b04202000f2074034016009a04901c00c00220088003c41c20d50668280132060f907883841b00cd06082fc1700a9053828810c041aa80ce057027812208f045021809e00ac804801600a004f0248110040011004001e020f107483301820af055028412008603601700b204d0248098040016008802000f980c804801b00d005c02801340920440100044010007f106082f01700a004081f40c3ac0cc05b025c098017afe0c804f027010a048f805b02000fe07903a01a0082037013005bb81980be05802bc15409004301b00b8059026812404c02000b0044010007cc04802180d805c02c813409202f013008002c011004001ef20ee06a832017c0b0057829013209004402140d00500248080022008003ff83c41c80e006b83081820bc05c02d815e0a40510284132092045021810007d03c818009a0490130058022008aa80f107303801820bc05c02a414e0a204c822810c08103e81e40c16007703801a00a9051026412408904001fc0c205c02c0142c0148078838019a0ca064031010c08404001fc0fa079034015c0a0008bc83801a40cd064026412808604202000fe07d03401600a80500100022fc0fe05f82000fe07d03301840ae049022810806e02200f0070014006b0038010007f03e81840b60580285e41dc0e005802a814c09004302100fe07d02c01400400110060022f00f806a82e014009904a021810808003f81e40e806802c01240317907e03b81c00d006402a4144099049022410007f03e81d00d006102e016009201100668030c0fa06102ee8030c0fa06102e8132f00f806102e014c096045021810808003c81d00d0058f107783ac1c00900430210100058028013c0400110047f038015c090043021010006102c014009e02000880238012008003f81840b005002780bc0400110046f03601a4096043021009e049023c041f00f107003341900c105c02a41440a104c825011408904302100fa07903a01a00a8050f8070036019a0c806102f81700a9051026412c094045022410c08403e81e40e806802a01400417907003601aa0d2066832012808003e81a00c205802a01400920200044001f00f107003341900bc05c02c01480a304b024010c08403e81e40e806801000440117908003c41d80e0068032016009004302100fa06802c008002200c0047c03201840b8059029812c08a043021010007903a01a00b005002200d40117e0b805382801320940440218108018b003c41c00cd060821810808003c81c00be0570280083c419e0cd06082c010c08403f01c3b817c0b0055023810c0840177c033019007d03c01a00b00550088023c41d20c105e02e01400910440214080010f106603081440a004902281100610288124021f00c804001e40e806802c014009204401a8064011fa0f807883801900c105e02e014009904a02200fa05802ad201900c304401a00b0050024811008402800c0040009f80f1074038019a0bf05802a4144099049022811208604202000fe07d03c81c00cc06402a814003c01c008fb035c1a40cf04b01fc0c205f02b011ef20fc06402000fe07d03a01a00b805802a814009202200f0070014008e005702000fe06102e01600a004f01f00bc04c011be838010006102f01700b0050e605b02b814e0a204300bc00fc00c804802000d006102e01600a0049010004400ff00e006603201600a9052027813809904802140fa07903401840aa0280100046200cc06402c01520a404f027013209004281400900360140080023c00cc064030414209904281f40f20680300156e01320900430210050010,0x2bc32b5f2b162a4b2959290328c727fc279826f4267425ea24dd242c23c92380233422aa21b820fa20071ea01dc51d061c201b3a1a5419e3190a1831171716db169215e0152f147e13e713771250111d10370f1d0e370d450cc80c160ba60b430ac60a3c09a5090108430791063705ba04d4043003cc036902c501c600ed00560000) else (if page < 31 then (0xfe07c02d813209004001e40e805801f00980420190086a02d013809504902100aa005d0061829410c0840267302d815c0a90538288138092045021806df00c803081640abf80e006a034019a0c405e82700c205502673030417e0a9053828813e0900430042bf044012008a04302100a0049018008002200a00357e07e83e41c00c105c02c01400990498240114080030815c0aa05002480d406001100457e08802401140860420140092030017808002200a0047e83e41d00e006082a414009904a022010007c03081600aa05001a80a00237e0b805382801320940440210031d80cd06082f01700b0057829c1480a0046022808155012008a042014008803501800800320110050017e016808003c81d00d005802080d40480148003fc1820bc05c02c007e037017fc03201840a2049024011408403c01540a00350180090040011f80640218108071034de416807401c00d4064014ff07303081820bf054829c14409e04e0248114086003f0024010006102a814009a04901800800220089004201540a004901a80c004802000880168010007e83041760b805a02bc1520a7051027813809204502181080800180083a01820a904c8214051fe0fd066830417409e04e024811407ce006402000d006102a8134092020003d0010007f02080dc06a0300107f83f41820b805802bc14169c1f00d406082fc15e0a9053827010007f03401600a803500f5a02000e804101f00f006e0350180090040014fd07203501900c205e029014009d04c822010a049e606a030417e0a704f82180a94503f81f40f605f00f0070015a80b404e0254108054002ff83f41820be05c02c0141c00d406082a414009904201640aa028e0054826411205902a80a35019c0bf053823c10c054d805c028013208802a80d402bd00b8054829c1440a0049022811008701700a0021600a00458220021d00b8054829c1440a0049022811008701b00a0021d00b805a02a41440a004902281100340140042900dc06a03201820bd04281a00b405802a014009801c008d201d80dc06a033419008c04281a00b00540280130092045004001f981a80b6057029c10c054ff07c83041780b705802801335501a808a04201d00b805802a8124048014008802ae014009904b02200aa015002d201900b403401600aa05001a004400bfa0f906082c014009903e81e75c1700a004c825011002100ad802a4148099048022006c02e0140042c20f805702000fe07d03c81a00b805801f00d406002f013003be01c008003e81e40d006102e01600a004101a8046f80d006683101820bd04602000fa0790360154098035e806c02e01440a004c82281100860420122d010c08401a7c038010007f03e81e40d006102b81540a13405c02d014009904b02200fa07402a80e006e0350125841a807402e01600aa04400a7e038010007d03c81b00c205c02c014006a020fc07002000fa07103081600aa0350100046d4132028,0x218020cf206c20231f991f5d1ed31e561daf1c931bdf1aed1a7d19d9193218a81837176c172316cc161b158414fa13fa13b1133412b7125311fd112f10980ff40f910f2d0ed70e810e040dae0d580cf50c510c150b710ada0a1b094208ec088907e2077f0701069e063b05be04f2044e039c031202e3025901a7014300ac00220000) else (0x2000e106a03241820b805a02c014e099044021c093880a404e82641100858003981b40d406103041700a9053828814009e04e024811408602a0013e41c20c10548294140040e106b83501700b405002701320880438212000ec07503041780b8058029c1480a0046022a000f807083501820b4054829c13809904a024011008703c81a00aa010e1054828814008804302100980108003f41f00dc06a02f01680a905281f00f3c20d905a02640fe07903b80d3201700a004c822010e07902c8154091fc0bf054829c13a087d806a02e0140099044021c0f20590248062680b403e815406e0350120053e01c20d4064030415209d04c822010c0780147e83e01ea0f20720350168079c605f829813e099044021fe01d00b8054828814008a044021c0f00280087c03841a80b8050026412808802c8127f41ac0c105f829c12e09204301f4083fe0e6061030417e0b6054829c14409c049022810c036a403e01ac0c8045021810a07803401540a0049008d301d80dc068033418808c03e81b00aa0500248047e011408503c0124022009ce05b028813c09c045021810a04902380dbe019c08a04302140f0049023de01f00cc05a02000fa0790340160098019ee05802a814c08e043021005df80b404802000fa07403601700a003c01c00d406002000a00440115f82900c8045021810806802c01540a004f02480440140089a04401820b404801d00a004101e00d40280110070023601a80b805a029c14009c04c822010f3405a01f40aa04101a8090033b00d405c02d014009c04c8258110084fc07082fc1600a7051028012408c04402140f8010e105f82d01600a7050023011008501a0043841a80bf058029c14008c04402140a8010d405a027012a09204502100ab0007e03e41d00e406c03501900b805a028812408a04302100e8071034fe838417809d04c8217981840c105f82ec1520a70510278138092045021800ffe0e6064030417e0b6054829c1440860246c035818a0bf05c029c14009e04c822010b00070837c1b00d005d028013809704902280c1f80c804001f40d806803081600aa050026812406a007a403200d0058028013c092008003f6038419e0cd05d02781380920460228099c00c105e02e01600a7050025c0c004001b6401a00b0055028012406a0240088017981c00c105f829c13e086030001ee01600a9047823410e028c803401600a00490220090028011002cd016807903a01040780350120052800f805702a414e08404001e00820350180083f817e0ba05b02b813dfa0ec06182e813c092046022810c0840267382a414e0a20490228109700b0054828c110028f807a83c81c80d405a015406bd80dc0618230099820bc05c02c01400810388187e016808003c81a00b005501a80c4033f00c805c02c01520a004402100f207103480a00216808403701a80cc04401e00e002800c004,0x20be20191fd01eea1e941e0a1d721c8c1c1c1b911b2e1ab11a6819de197a18e31880182a17931716169915e81543149e144813be135b12d0126d119510d410220fa50f410ec40e200d960d0c0ca90bc30b7a0ac90a3f09b5091d086c07fb077106e7066a05fa05a4052704b6041e03d5034b02f502ac0249020d01aa012d00890000)))) else (if page < 34 then (if page < 33 then (0xff07c83981c20c105c029c1320860420102c01520a404c822010c08401b00b80510007083601aa0bf05d029c14009c04b82481140860420182000ff07083601aa0ba05002781380920450182000e607083601aa0c105f82f01700a7050027012e0920450218108060e106c030c17409c04b0248114086042015be016807d03c81a00c205801c00d4048014f806402d010007903a01a00b005002480f0070035012002000b5f81b00d505c0280132090043814009204401a80c0040011006002b200d0058028013409202400a002000bf00e004001fc0f2068030815c0a00350105e01fe0f807b835c16808003c81a00b0019d605b01fc0f2077bc03e01ac0b604001fc0fa0790340184092035d5066830413a099c105082640e2051024d7e088024010e05002480c0041600a6038019808003601840b8050026812404000c004c001aa0c105482801320880438184050021008f6036c1aa0cd065031011804c9c048021c06a02500e0042bf83581840a204f02700adac05a02b00e803c01c0030012000c105f02e016008d0206b02fc14e09704902180ae007e006a8320148099044021410006803081700a004900c80440100078883f01c00b604001fc0fa06c03081700a003701a80980400169904b821810807f03c81de9011006401a00b005002480c0040011006001ff816c08604201e40effa0ec06a830c1180860420133d81aa0c604c824c10c08402b7b02f81700b704980db801900c1050826410006803081700b0050024804400ffc0f807003581980b404001a00c20580280130041fc0fc07903b81d80e607203081740aa051024810c084fe07e03c81dc0ec07303901b40ca06102e81540a203f81f40d5bb8b4e0c2051022c0b4042fe07e03c81d40da05f02c814a09e04e024811407f03eec02fc1700b7053828013208800c5b021810807901c80d7fc1bc0dc06d830c0f605ab003801b00c304b021810808003f81700a004901057e0a404401aa0c80520264124090044021810a0680280124060020008f6030c11807d0308177d01b00d506202500fa06102e8153f41f00ec07303901c20c206082fc1780a204902280fc07c03c5a026412e08701b00d3e01b00b805a028013208804001e40d005802a810406a024f805a02000f2074034015c07803801b80d404801480030417c0b805001e40720358003fc1cc0c105e02a414e0a205002641200860087c039816c0a90538288132097048021810007f03c81d00d00410087c03981820bf054829c14409904b824010c08003f81e40e806801a80430417a08604201f2000d606082e014e0a004b824810c04000b4001fa0f807303841840c105c02d01520a70510280138097049022810c08003e01e40d005501a7f03e016c0b404001e40e806802080dc06802600b7e03981840c105f82a414e0a204e024811408603f01f000ffe0e6061030417e0a90538288138092045021800f5fc127740117554117cc0d606a030417e0a704b824810c054,0x21e4215a20dd201e1f861ea01e161d8c1cc11be61b691adf1a541a181980194418fb189517e3174b16e81692163915d6157f151c144413781322128a124111de117b113210810fdd0f2c0e610e080d570ce70c9e0c480ba30abb0a720a02093708ee0830078c0728068305ab04c6048a03ff02cb0227016900c500ad0095007d0000) else (0xe00660144092011fc06602000fa079030814009a04401a8047c01820a904c80a3e41c20c105e02a414009903c8067f41cc0e407083601aa0c206082e01600a5051028013209204501f00c160012409004500400140060024e024010e03500c8054021c00cc04001f40d806102c014009a0440100047e01aa0c1050026411008703c0104072035ec06e03581a00c404601580997807c02000fe07d03c81a006e035ff07e83b01aa0c105e02e01600a003f81f3041780b8054828011608604201fc07ffc0f807903981bc0d8069031816c08604201d80ad7807c026412e08604202000fe079034016006bfc09904b821810807903bfe03e01c80dc06c03541860b403a0152f00ff07c03701820a004c821810808003a01a00c0035c105b82a411608604200bbf41d00d806a830417008604201e30416e0b0055029811c08604200bb601aa0c404981f40c205db003b01d00e006c030c11808804001f40f20610280082f00f804001f40f206803080d40337807c03801aa0b804c825011008604202000fe074034014006a02000c7e83841820b8058028013206100cff83f41d80e607203541840c105e02880f9b80d806a8310126054b6043021008203901ade01f00d505c028013208a044821810808003f81e40e806802c012406a018bc03e01aa0b8050026411408604202000fe07903401840b003801a8062900f406c035419a0c804a01f40d006102e81500a004901080226813205a02c80e807201e00e806a02401100538019007d030815c0a004f0248110040008eb07403981700b605802ac15208604200a3a01cc0b805b02c015c0a90520218108028c6a0fc07003681840ba04001fc0fa07403601980c806102b814009204201e00831a85f01f80da06102e810007f03e81d00d806603201080796007003601aa0c304b025010c08404001fc0fa0540280124041b00d506182500fa06102e81532010806802b81400920440120050018008002e702fc14e091047822810c084ce048823c10c084007cd01f80c805b02d00f20480120053e01b00d506082a4140099048022010e08003e81a00500180087f83841b00d506082f01700b0050027012408a0305e02680f805a026410007d03c81a006a02400ccd016809503e81e406a02400cc001fa0ec06e02f00f207501aeee061028813807d02e815408403a011007ae8028813c09c0115a604e0072bf02481200108003f01820b805a02a414e0a004202000f807402080f80600240100052000ff07083601aa0c105f828013809204501826c0fe07c83dc1cc0b601f00e006e02600b440198092048021c0a00490180080022008880330124090045021009203001000440100048003841b00d505f82e816c0ae05002781380920450182aa044012008a02800c005e02000c8046000e106a83041780a904c825c12208804302100c00280084001c20d806b83541740a004f027012408a0307083041700b005002181080810388186200ce04802181080500100044010007,0x221421d8214e211220a21fbd1f571f011e6a1de01d7d1d0c1c821c051b611ac91a7319f6194418ee187e180e17b81706169515af153f14b5146c14231330124a117e10e6105c0fd20f480e460d850cb90c560bbf0b5c0b130aa209d70933089b083707d30746070706e206b005ca053204a7041c038402d20252019300fb007e0000)) else (if page < 35 then (0x7c03501900b605a02000f2074034018409203c01a804400be20e6072035418209e04e021c0f8004fd07883981c80d5061030414409e04e024811407cc803401840b005502480d4048011002c001f00f106403041780b8058028013208704001e00d006102c00f0070011e006402000d006102c015c0a004f0248080011f00cc04a81f40f006102480d402200580030417e0bc05c027808003ff805a02000f206802a81240820350120017c41a80cd05002200a8010f805a02000f207403401600aa04101a809003bf00b404001e40d005802a810406a024002f483501900c1054828013208704001e40b004802080d40500240084001f00d406403041700b4058029814008804001e40d0058024010407c0300107c02000f2074034016008203e01e00e0060020be04b82200fc057024010007f03e81dc0e807203301840aa05002100f806a0200088018009a809e04e021c0a8004e906a83201820a9052828013c09904381f00b00490140043f01980c804381f00d0058028012406a02400cf883981c80d506082d014a0a004f026410e07c01a57e0a0824010e05002480c00410006a83041520a004c8240110087040018409204101f00f0070028008802000b0007c03c41d80e607203541900c206082f01700b405802981440a004c824811808a04402000f2068030812002328054021008803801800a802800c004b404001e40e804101f00f006a0300120080029f80f806402d816808003f81f40f20680240090029fa0fa07a83b81d80e606a83281840aa05158419006802c01400920440047c03541840b8051028013209204502200f006102c81278019008003e81a00c20580268124040011002f003541840b8051028013209204502200f206002c8127b01b80d0062024011804c0087e035010007d03c81700b0055026812406a014b003800fe07d03081600a004f0107203501a00cd06402d014a0950438154098049f804001f40f2068030816008203e01a80c00237906b032016c0b404f027010e07403401600ac05002480f006a011d506403081700a2050026412408a04401e40c20590245e41a80c8060828413206802c01500a0030008fe03e01ee0f507202d00fa079e006483041520990147f02181080810308107c41cc0c105e02e014e099043021010207d030c001e20ef06082f01700a704c821810807e0207e83c41d80e406c03501820bf05e02d01520a70510280132088043cd81ac0d405b01e40a803e01c00980330007e03dc1e40f107603a01cc0e406503081820bc05d02c015e0aa051026412408e0430213f01ee0f507203501820b404c8104033e20d406082d01520a7052828013208804302100f8079038e702b812008604202000e206c03400c005e0260100047f41e20c105e02e01600a003e81c7f41e20d406082d01520a5050026412c09204402100f8079038de01f00d606a02d810007903a01600a8035f807403581a80b80548288140099048022010e08003e81e40b00280120042e014009904b02200aa03500aea02d00fa07903aea03300fa06102eea02d014409e04e025410e084d4061028813c09c04902280a80060027883601aa0c105e02e01680b00538280132088043021010007903a01840b003c0120084023f80e0066021810808003e81e40c205802800d4041f80e004001f40f206102c014009a0350107883b01d00c104302100fc0700177e83c41de0e806082bc1520a704c821810808003c81c00c204f01e00d4040011,0x278b26cd265025ac252f243c23a5232822c4223a21e4214d20c31feb1eeb1e541d2d1ce41c261b8f1aeb1a851985181d17a01709166515db157714c6142f137e131b12841213117c10e5100c0f5b0ec30e600e170dce0d370c9f0bc70b490a2209a508e7083607c606fb0670057e051b04df04a3044003c3029d01f9016f00ff0000) else (if page < 36 then (0xfd07403541820b804c8218108078880240116084028012405e020008fe83b01940c4046021810806102e8157f41f00f107403801aa0c806082e01680a9053824011608604202000fe07103080d4048020008d7e08804001e20ec06082f01520a7050826411408604201f80aa050024810006a024008802abf03f41e20e807003041520a7050826411408604202000fe06102e0154092040008802a000f107703b01d00cf06682c3f81fa0f107403801a80c306082fc15e0a90538278138092048023011408604202000fe07403881b80c204901f0080023fa0f107403801860c105f82c015e0a704f024811808a043021010007f03881a00c20550248080023fa0f107403801820a9053827813208604202000fe07003081700b00500200047f41d80c304601840ba055afc148088032012008a04302100d00580280124060020008802bf41f00e006c03541900b804c824c120088043021010007403401840a80350100047a41c00c1054828413207c03080d4051980c8048021810806803081700b00550248080022008afc0fd07c03801b00d506903201840b8059029812c094048022810c08404001e40e806803081500920350100044014008a48240116084028012406002f0100046bf03801900c1050826411408604202000d006102e01600aa049008802a000fd07c03b01c80dc06a02f016807c03a6402400d0058028013c092020008802000f9009003401600a0049023008002200e00458419009003401600a0049010004400f0007883b01d40e606403081820bc05c02c014e0a40510284132092045021810207903401840b805802a8124023f00f6073035c1900be05c02dc1640ab054829c13c09c04c822810c08003f81d00d005802400bc023cc0c8061030417e0a9053828813c09c049022810c07e024001fa41c00d406082a414209904502200f806102a00a0023e20e607203541900c1051027813808a03e0123f81f00f207303801b00d206302d810c08403401840b005001a8083801820a904c821c05135042012408802400a004400b0007883b01d00e006402c01400880308144093fa0f907003041680a504001f00c205802a814008203e01e00dc06a0300100053501700b40500270132096049022811008402a8063c41820b805a0294140079030815408203e01e00d406002000a57f06102b814409e04e00ba820b404a81d007803801a80900332e05701fc09e0370178098023f20f106082f014009903c8067fc1e20e006403040c0051008c001e20ec07402c015c07f03780bf2013c09c0438120009f00f107303901aa0c105c02c014008704081f00f0061d506403041520a004c821c10207903401840510007f83681820b004f02701320920450103200d006102c013409202400a002000bf00d404001f40f207403401840b005502200dc0299801a809c04381500740220026602bf83501840a204e015007402200f6082f01700a9053828013a0870207e83e01e20c105c02d01600a004a82000fa07903401840b00350107e83c41d20d406082e01680a9053828013a08703e01e6000f807a83b01c80d406082f01700b4058029c1480a004602280e9fa0f106082c015c0a404e825410e07cfd07883701820bc05802b814808c04381f3c41820bc05c02a414e0a004201f00f203901afc02d010007d03c81a00b003801a8090029550220090045014005e0200088028011e20b805a02a41480a004402100c205102480d0051fa0f106082e014009903e8067c41d20c105c02a414008e044021c0f80610140084033f00f107303901aa0c806082e016c0b40580280132096044021c1000790340184090037017809abf832013808702400ea6c13405b02d013207401d80e006e0350178098033f00d406402d816809004001f40f2068030812406a005,0x2b342ac42a5329d628a3277a265e25fa24792339223a21e42116200a1f8d1edc1d581cda1bf21b671add1a5319d5186d172d166215b1151a144213f9139512fd11fe115a108f10360fc50f610efe0e9b0e2a0de10d300c990c0e0b910aed0a870a07099708bf080e073506b8062e0597050d048d03e9038602d501a2015600b10000) else (0x2f010007f83f41e20ec06e03541900c105e02e016008604202000f807903881a00c205801aff83c41820bc05c02c010c08403c80e406c035fd07883a01c00d506403041680a9051028413208b044821810808003f81c40c2035f1076035419e0cd0458132000f107403901c00d506403081780b0051024010c08404001f00e006102c0080011c00c1054828413208a03e018406a028f107403601aa0c105c02c013208604202040f8061fd07403801820a9053829014209904001fc0e006102c00d40500088003c41d80e807303801900c206082f01520a7050826412608a044821810808003801840b005501a804780126090045021810808003f81840b0055027812406a0200088023f41e20e006a03201860b0055029814409e048022810c08404001c40c205802a808001e008afc10007e83c41d00e006c033c1900c406102e01600a2048023011408604202000c205802a80d404802000500233810c084025811c01f5c086042013c02200ffd06c035418609402a7003041520a104c82200f806101a80a2000ff07e83e41e20e807203081780b005482880f8070,0xce60bbf0b280a1c09c608b9083c079806c00572049a0374020a01c10178012f00b20000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2321 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7682+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7682 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7682 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7682 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7682 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7682 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7682 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7682 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7682 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7682 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7682 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7682 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7682 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7682 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7682 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7682 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7682 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7682 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7682 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7682 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7682 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7682 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7682 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7682 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7682 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7682 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7682 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7682 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7682 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7682 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7682 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7682 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7682 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7682 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7682 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7682 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 7682 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 17, refAt (2304+i.val) < 7682 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2321) : refAt (i) < 7682 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7682, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2321) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7682, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2321
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c906e580a4c062e0a7f0146421b6105e07cd07fa8207c16420853043883f840991049582128184c0f4e0b110621827540672082f04108138c06c60875040280a140f5607a9034b8232c143a029d086582cc416ce06a10349812540f920c1107fa412560e5e0691009a81a7402ce0e8908ea8374c14e60495034c8387c14a50425841780ce4104204e301b4821d4100a028503d581e9c0f520425048c821b4177e062d06218275412da06e507a682b1c0c9a04d103e48372c052606ef050fc0c5c1dd9096d841781f341fea081f05908214c10e20f8b0264421b6084a091907bb82084067204e3046e820bc06c603690063821d4100a028503d581e9c0f5200a500f3809bc040e021b01f28134410da0f430564830840f6a1198848cc3ddc10420339027182374105e036301b48031c10ea0805014281b5c014a01e701038086c07ca06410511813440f92081f014980c4414bd0425841080ce409c608dd041780da406c60875040280a140f5607a703d4807a411960135059881dc4084a0bbf031681be41886029d08658451c13aa0b67038781b940e5e0d9104bb83d2c11fb0b7d019681aba1197082f019c8208409c60369014281eac0f4e07a90268821b40c8e07c906e58227e1e6a02928436c122422f504d183d4820840ff20c1b07b941096105e04e301b18029402ce08dd01b48031c10ea07ab03d380f9404a6021b07a183d04040e034f850f8308203d30821019c8138c11ba082f01b180da4018e0875014281eac0f4e07a9036881b5c143a029d089a8209c14560b670366807a40c82048903e480a4c067f07f903f6407a6014a082f0271821d4166203e50651806ec043601a90103806be03d20dd280a2c01b4238e112f087d8208406720d27063b821d409c6082f01b180da4028a0e3307c3809c419720cb70225824641e460f4901a780cfc148a0483023f82e7c1cf204d10228804dc122a04c9026380a1c116203b3032c810941e9d0145803680ce4238e0c7704178208421f604e301b180da4018e0f0107868237410ea112f0693806bc112a086d073a80a2c050e0135059881dc408460c6d079b83d5c195a014506318227c0f660c9304288228c196e0f2307a480d3c067e0e7907c8822ce102a030c8451c1dc4032608fd00d5833dc0376034107a5831c2113f082f027180d8c0ee20b31009a821d40f9e07d1080383dbc1a2e03f1056580b64196e05a109078124e173e0ccc80a2c208406720b3103b880a2c1a4e0135014383d5c10ea0f0d00528079c07ca0ae900dd80354021e072900d48009416160bdb039881d8c1f12114f046080514200e010503938276208470771063b82cc41a4e013504178138c10ea11ff00b38029407ca01bb006a806a416a20025021181cc4098a0b9b08218124c04a601cd090c421b61042033900d78225400da11c7063b820bc21f604e301b180da4018e0f0107868237410ea112f069380c2c122a095708e181d440cae0b3103b88167c18da01610332846f419720f6b08e081f3c18e207b301a180cec065e0f9108f582f64116600db00f783c1a0ccb003b001883aa20caf0a25014880a4c074610ac82d2c42ac0519059f8786831dc105e04e301b1847fc014a0167043a8287406d200c7046e82cc407ca01bb006c806a408460b9b084f8094c1f2e01cd01508120c173e0ea90433821b409a2059f0267c0c6408cd01af803680ce4238e0c7704178208421f604e301b180da4018e0f01078682374225e0d2702278112c197201670052806bc1cea025301f2831b40436089e80d7c3c04238e0f0d003680ce418ee082f0410843ec09c603630225832e4014a112f06938059c08920447022780da4018e08dd06c183e34035e01e701038085c0436021d05a1809bc156607b301f28289415560cad00968036c1d2d03e58598825b204df00a500f38081c04360f850451406be18ee082f027180d8c197200a500b380da4018e08dd043a831b4143a01af032c8094c144a0aab0656804b40912026f06ee832da04df083504198196418ee082f027180da410ea0c6d050e8209c06c60cb900528031c21d2026f003482df4218607f508248098c0fda08cb04208096407ca01d10552811f4073e0ccc8244c259c16ad03e5812c8095c154a0193024080c7e07460ccc8137c20cc106e0859032c8209c18da0cb906558345c07da120508e480a64068602b503f68210418ad025380528059c105e04e3043a804d4166207710069806ec043601a901038108c213d01af865c831dc105e07b30865832cc15660cb701f6816941a2e019100fa8295c145d006d88e3844bc21f60821019c83c0405ce02e30172801b40cae0f0d030a82c440cca0613034781a440c76069f07a880a14100a0c43009a821d409c6082f02278111c0892044b01878275422f60a2d034e84734099204c700b382f7417b6103d024d8214c23a5006d88e3844bc21f60821019c847941ea208950693831dc10ea04e304178480c05a2121703e081f140f8e061b06448201c04a612150636823141e6e11fb0036809f40502026f0631812ec182e0cb7052c8133c033304d70536401b60672082101688485418da0c77043a820bc1912080703a88186c09c602e70512804d405d6048305cf8333403320cb709008394408be0cb9067b809fc0ede0d35000a82ad418260f55003f801d418e2006d06c7406660c360a25009a809ac03320c63025c806bc091201b50455847f419ed025389018208421f611c708f283d4418ee087504178485c1912030304038186c0f8e07c503e081f0c0fd602d101608138c05ce0339044a82894225e0d27009a80b8c05d60f01052e831b4118a0f3708fd806a4036a026108fe833dc21b60fc9018f81164147604650638811841156035d08b883164196e0dd5066682e2c1a2e019301f2812bc04a50a5d8410831dc10ea082f064480c0c100e061b03e281f0c05a2028b027180b9c144a0d27009a80bac06720a1d086c8059c2432077300e684874196e0a5d07e4834d4036a021100d48108c2441) (ReplayFast.packedGroup 2 0x96d0381807d4162a0a2b810e82b5a12db070d01f68294c05ba00a7002580cb40d6201f700398030c146a0ad6824ac1cbc0db2012d03868059c014a07710035829bc1b22070307a58109607da0be9035840a36100a028503d581e9c0f520821019c821d409c6082f01b48109416220613034881a74188609d5024a821b40d260f4d0563818ec09a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x293050f81bc212db012d056381cbc0ee20d91006941256053a07a703d581ea41a8e0c430270811e40e220495058e8193a092b06d9009681c3402ce063105ad8125406ce) (ReplayFast.packedGroup 0 0x24ac113c10420339024a80d8c06d208dd00528031c12da064f026881f241b96))))
def a0 : List (Nat × Nat) := [(54,0x7003041520a104c81f00c2028), (162,0xe006082a413208a04201f00c2028), (204,0x7f83e81ee0ec075832817e0aa), (215,0x2000fd07602f00f2075030817409a035), (244,0xfd07c03c41cc0e407003201820a9050026411408604282000f80680308150090035), (297,0x3f41f00f107003541820b80580264100079034018409204101f00f006a011), (311,0xf805a02000f206803081600aa04101f00f006a019), (326,0x7e83e01e20e607203801900c105a02a414e0a004c822810c08504001f00d0061), (399,0x1e20d1048821810804e), (415,0x36817e0ba04e024811e08a), (423,0x2000fd076035017e0bc04f027012408a03e01e40ea054), (498,0x2800fd07883041700b004c82000c204101f00f0070011), (529,0x1e20e807003541900c105c02c0144099048021810808003e018408203e01e00d4022008), (530,0x1f80d706a82e014009904a02200f8036), (580,0x3f41aa0a004e826410c010), (585,0x10007883b01d00b004302100e004e), (586,0x2aa03f01f00f107483981c00d506403081820bc054829c1440a004c8248114088043021410007c03c81840b004d02480d4014007), (615,0x7f03bc1d40e606702fc14e06e), (616,0x3981820bf054829c14009f044021810a010), (719,0xf107403801aa0c105c02d01600a7050026411008604202000f80610280124048011), (722,0x6702b813c091047822810c084), (811,0x7882fc1600a7051028011808a0440218108010), (818,0x2fc1700a70500264110086042015406a015), (1078,0x4001fa0f8076039019a0c105c02d01600a7052028013208a04402140f8079), (1103,0x6a033817e0b0053828012208c04402180a8010), (1105,0xe006082fc12008604202000fe06102c014009e04101a8080022008), (1113,0x3a01700b0054829811a028), (1125,0x3f41e20e607203041520a7050026411408604281f00a8010), (1150,0x3e01aa0bf05c029c14009904401e006c018), (1164,0x1fa0f807883981900c1054829c14009904302141000680308154090035), (1301,0xa483e010007903b01a00b0035)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135018480c1c0516044b065c809d402ce044f075f8089411720b01065683abc1a2a0eb08056c349c026a0cb9013a8059c240a01790710822e423c60c7100da810840bda03410562825e41a720cf68055c01a4238e10fb0225832e404ea112f06938059c1e020f0d00f18360c089e082f043a80b9405c602e701758208406720f8d0512804d401560c6d00bc8388411720d3d081e83c4c18e201b500e180894182e033b055a80d0415ae0cb7067b8412403e201f9083581dbc18ca11dd080381ecc0fda0e710333820dc0e7e0815061d83e44185a00db00a5402ae225e11c7069380b9c0672082107c682894026a0069087d8112c1972027500b383c041e1a01e303be8360c088e044f043a80bac01a2030f00c183c4c014a07710129801b402e6017d05e881cc404220217045283194195e0b0b050c830fc015a00ab083e4060e1a4e02e70512804d41972027500b38078c105e04e301758305c1cf6106b068b80fb4030607b30538816bc23cd0183868b80fb41972027500c180ae4065a12050710831c203070833041b821641a2e0c8506a980cbc239100d1869380b9c144a01350225832e404ea016707868078c089e08750175820840672081503a880c1400da00cb03e88181c0cb21007075f808940422021d045c82b0c16020df708f3832b413b203ed05858345c0ee60ea68065c305c1972027507868078c0efa082f0271821d405ca02e3017581ecc106e083308138410c0352079900dc80894048610a3056b8364c046a0c71011780cec156a0cc503f6832dc0816106b08678412409960d1701e380f9a00db0d270512804d41972027500b383c4c014a0771081382f440f660211010e8181c200e11e88034c471c225e10fb041080ce41e020069036a8197418de062b0361819d40c52070907a880a14100a0bbb0271820bc089e044702248112c061e0c430383827540306006d01b180da404da0f9d0385810340519006d80c1818a40c56065d063782eec188609d5038381c24105e04e3043a81a6c0cea06c3036a8208405d602e7017180b94156e117b051682d6c0dee04c902638058c03ce006d024d83ebc10fa0c17044d82de401a2026d006581d5c1bda0683038580be4001a11b3003e801fc231d01838314818ac0cba0c6f05dd8310c13aa07070384820bc09c60875040280a140d360675036181b5410420339013780d8c06d2086d005283e740dc6040d07a181bdc145a016300f38036c098e018306d680a7c00620ac88206c45ec050307cb05ab409be0c52062b032e831bc17760c4304ea81c1c0e12082f0271821d40d360675036181b54104202eb017380b8c05ca0ab708bd828b416b606f702648131c02c601e7024d821f400da0faf05bc8305c11360ded0341802940ee20757017c80034040e021506b5801e420c2013b07178120200db062b032e81b540fda0b27020681b8c21fe00db060581d841dcd006988e3843ec104203390036801a40c1e07a5030d818cc10ea04e3041780d8c19120807013780a041c660271065c832dc089612008137c208421f600690319821d4105e0c89040381d4400da0339027180d8c06d200c707808185411ba112f030f8186c0f8e07a503e08183c238e01450137839d405160287009a82cc40ee204230636823141e6e11fb07ab83d5403520cad067a8363c036a03a10840409be1e0210fb08978471c00da0069031980514104208750417832240ea20339027180d8c06d200c7030a823740c3e07a5030481f6c122a11c3079782cc40ee2059f0636822441e72066507b5846f419710145819c8138c1042082f01b180da4018e087506448185411ba061f03d2818240fb6044f022580c2419720f2f00b38094c18da0891013782b2200d3006d08e3844bc21f60821019c83c04028a07a903d381eac1ea2028504028111c0892044b0187801a409d2049506af81c341c66027f0135820b420160b18824ac13a4100a028503d581e9c0f520821019c821d4105e0e3301b180da4177e06d70316809c41886070f04ea8432c051b0f430804401a60896044902238113c050a07ab03d381ea41042033901468357c0db2069f031881c341a8e01670621801a40df601e7024a8206412da064f0555829ec1b960293037383a7408f206f106e882f1c01b60f4d058c82e1c019a092e84b6c113c088e0449022580a340d3e0069024a820b410320769038681bec03ce07a703d581ea41a8e0c43036c8059c0c620d5f040280a1410420339009a82d6c02ee06e702be83dd4149a047901d080e9c007606f10007803c401fe021d00858043402120d93056283f0c0d620af3059280d0405f20347038881a1c1ab2090b83b781fce03ae0b7682bec079c0f6e00e5074d82b22092b07a703d581ea41a8e0c4303188357c050a0821019c812540c9e07c9058e8372c052604790378815de1ba20bc701b4412560896070d037d8079c0f4e07ab03d48351c188606d900b3818c4089e0285041080ce416b60177024a80d8c06d208dd0563802940ee200c708b1412560dce07cd03d381eac0f520d47062181b640c620b5b009a8112c0e1a0167022782014104204e1023c811cc0e22049501b383d9c103e068703ab820941216076f056f8003414860873003e80e3c02160d9480bbc05dc01b60f4d05f88326c02a2003b00a3412560db2013503868079c02ce00a500358081c17220f4d0112835ac01ca06e700d481f241501006983d381eac0f52044f0223811240896028d06a38310c0db2070d00b3818c40d3e0d5f040280a1410420339014e82d9c0dce012d024a820641056082d054a82e1c037a021d008482b5c084a0711027084024163205770327829ec1b960293023781bc40afa006906dc8294c0fe6070303f6807fc15e9057d838881c3403560a67064b81c0c09b610690529415de025a0b5b03978138415e60b1900d581dc41696057705d9815f408de04da8212c07d403ee0425038141256050a029d05b381b9c0f4e07ab03d48351c188606d9022581c3402ce063106af8111c0929) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab887d8112c089e082f027180b9c05d6006908e3844bc1042033907808349c1e1a0cb900f18059c04ea00ab073a80a2c058203070184804d401a20c6d00bc83884117211e30789831c4044a0eaf060b80d041d7e0cf7032c839fa01a302d1016380b040516044b0227820bc09c602e7017582084067200d10136c4814015a05cf060b403461a4e) (ReplayFast.packedGroup 1 0x3460f3209d507ac83ebc0db607ed083581b4c07da0a6b01b88289c21e2031100b6829dc1bd9))))
def a1 : List (Nat × Nat) := [(52,0x1c00c105482640f8028), (54,0x7c03b01c00c8051024011808a04302100fa068030810406a020), (85,0x3f41d20e006082a414209904502100c2028), (86,0x7e83e01e20e006c03541900c306082fc12809004302100fa0680308080022008), (101,0xfd07c03c41c00d506082e01680b00510284132092046022811008604201f40d006102c0140080024), (104,0x2aa03f41f00ec07303801aa0cc06403081820bf05e02e01600a9053828813c09c04c825012408a044021810a08003e81e40d006102a014009a04801a808002200a), (162,0x1fa0f107483801900c105a02a41400990458218100061), (187,0x3e01c00d406402e013208804001d00d006102c015409a04901a8044010007), (193,0x3f41f00f107303801aa0c806082e01600a7051028413208a044021810807d0340184080035), (310,0xfd07c03c41c00d806a83201860c1058026412809004302100fa0680308080022008), (320,0x1fa0d50500274132085), (518,0x3f41e20e607203541840c1051028013c099049022810a07c), (530,0x3f01aa0b8050026412808803f81f00f2077), (586,0xfd07c03c41cc0e406403041520a7050026411408604282040f8061), (699,0x15502000ce06082f01700b0053828012208f045021809e00a), (702,0x3e01c00d406403141700a004c822010a08003c81a00b0055028012406a008), (1017,0x12e05701fc09e03e01800bc02e007), (1157,0x12e05701fc09e03e017805c022007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x821019c82254144a0135078083c34105e10fb0271821d405d600ad07ae8120c08fe0b9f066680ecc0196030b018680a2c058e02d104338484c1d7a0e7b02e78481404da07b28065c2084015610fb0271821d4238e112f07a8802b41eba047f017380ce4112a0a250693804d4173e03b302108333409060069078083c34197201e300b3809d40efa082f0175820540196091505b08440419ee0e79071781dbc002a02f906ae8119c091a035d00528170c041605e706454123619ee082f027180b8c05d60c1708b8839ec00ea019300db806aa08cf0e2f0417821d410aa0f8902338172c156900cb84038205408420d2700b3809d4144a0135043a80a2c058e02d1075e8032c0f66026d0907832dc148a0a5b017fc28e40995026d83ea810841a4e0be101ea828e406da086300c1c219401a310bd08204032e0842120502f683e22015b02e708e3802ac1ea20821019c82254144a10fb027180bac00d2112f0780802b40616028b016380b4404da030d0693832e402ce0275044a82894026a07b303038401c019609d90744805e402f6017f086a832b417c2036b01b6812341cfa08a48065c401c0c0e07d50786832e403c60d2700b3809d40efa013503a6845e4228a107106568027408420c7101ea824e406da0cf7007e81dbc02120f6c8056c44bc238e00ab07a88349c197201670034809d405ce0821019c82254144a0135078083c34105e10fb0271821d405c602eb040a81d4400da0c1708b8802b406060183006582d8405e20869043580bfc05ee060708038120c19ee1041063881dcc013a0a69071480844001a0f708056c01a41e0211c7005583d441e1a0cb900f1844bc1a4e0167013a80b9c10420339044a82894026a02eb087d82454051602c1016380b44015a0a8b03d983afc0faa0607080380894117211e08055c20bc21f60875017380bac00d211c7089782084089e044b005581e940c3e06050644818bc02ce01350182809d4143e00d10636805e41a7a096c850fc09d405ce0605030f804d402ce07a50175832b41b92017b04b6c40f41b1d00d183028187c026a07c703d281f0410ea042100688363c00060e8900bd83284071603a101b6822961dd60ccc8068c18140c3e013503e381f140f4a07c103e18001c228a0ca101c5811bc06da0fc9007e81dbc23bd00ab887d8112c088e02e500348471c10420339005581ea40f4e07ab014282014061e00d1013a809ec04d20bbf03168305c0e1e087d862180c56201209d48068c02ac050a0821019c82014061e07a7087d8112c089e02e70175801a4238e112f006882efc0dae062d03268310c026a09d5018a81be402f20161074440c560896062d03d382efc188609d5036b80b9c0c9a0fd1009a811240f5207ab01718111c05ca0a2d040280a14089e082f0175820840672029d05b381b9402f6079906a183b9c1d12104d054a80dc407ee015b040880b5c0e0202b5015b829ac0d5e0ded03f6801cc15060edd044d822ac10fa0aa68068c02ac050a0821019c82014061e10fb022481ea40f5602e3022380b940f4e0a2d02258113c105e04e3043a80b9c05d6006908e3844bc1e0200d1064182294182e05e502dd80c540c82063b084b818fc0c6e06030323802941c12017905e8830dc044a021504ea822e414fa0f4d009b8191418560481060a81f3408c20651040f818e40eae03c783b68336a062b0c8303d380b9c05d60315009a8108c16220613034b8310c02f203c68211c1dc4190600a5078982f4402f21132818ac1dc40b760c8304178138c10ea069103688108c014a017903e682a341e26081f010a833f419f60757018a81b6c19b6067a8452c3c0400d200d10888802ac050a0821019c82014061e10fb022481ea40f5602e3022380b940f4e0a2d038c8112c089e082f0271821d405ce02eb089781f2c114a0641031f818dc0c0606430323838241e9a10f48452c3c04104202e3087d821d409c6082f02248112c0156080503d481eac088e02e503d3828b4050a033901878034400d2111103e58113c05ce02eb089782294125f01350641820140f56071903d381ea4221e0e8707448442a0f9707a703e68207c104a07ca8452c02ac050a0821019c82014061e10fb022481ea40f5602e3022380b940f4e0a2d02258113c105e04e3043a80b9c05d6006908e3844bc1e020691030e81b441dc201e307438310c0f9a09d5040f83ebc0f970ef505938167e10a6049b02654034621f60449005581ea40f5602e3022380b940f4e0a2d040280a140896044f017380bac00d211c708978208406720f01014e82d9c01a2059f0320818ec0c860167005281c26025a0b0102d7c089417a1059f83d380b9c05d60ca303b88108c02ce059f05888184c0d260c4303cc8377a0b3f016703b88328c0f4e00a5078982f4402f60211010e81326185610288211c1dc41946077b01ae81e9c09c602e5017180b9c05d60691030e83b840d9a01e300528310c02f6072f04ea832bc036a0211006a806b4041a03e502e9809440bce00dd826e81b6a01a300ab014280a7416ce0821019c82014061e07ab03d381ea421f6044b02238113c05ca02e3017380bac00d211c7089783c04182e00d10320818ec212e063f031b8180c0c86016705b883824025a017b03cc82c040e2a0c3700de80894048609d505c382b5c16720f59006e8194404df01f305f140346104210fb060b802ac050a029d05b380ce4100a030f03d581c640f4e07a902258111c089e082f043a80b9405c602e70175801a4238e112f07808328c1d0e00d100b3809bc1622061303498310c02f603c787448275204df016706518112c088e044f017280b8c05ce02eb041080ce403c6026f0001840f41eb20d6b00bd840ec128e0d93053b81a9204df026f0146c30ac0c420de48137c078c05ca02e30175805ec0f32072f0580806fc044a011504a38364c0e560dbd057082ad414ee0c430623841ac20a900d1814280a7416ce0ca303d581e9c0f52082f017280b8c05d60821019c81a440c3a0ee103668310c01a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e300b3843ec09c60875017182454051602c105628032c1eba047f05cf8333415b60015067b8435c14760c71065b8027414a100cb8693804d405ce02eb065c809d418da08b900da82b140e52022500de805e403c60167043a80b8c08460e2108ee8229c1d7e0c1706388401c06760f908056c44bc238e00ab07a88349c197201670034809d405ce) (ReplayFast.packedGroup 1 0x26d81a0832dc19ee11ed03b78390a0197080d040a801a405d6112f08e3802ac1ea20d27017382084067208950512804d4197202750056831b4117201b500bc83c041e1a))))
def a2 : List (Nat × Nat) := [(85,0xfd07483801820a905082640c2028), (86,0x3f41f00e006a83041520a104c82280c2028), (101,0x7e83e01c00c1054829814a0a104c82280c2028), (104,0xf607003541900c604c824c10c08403e81840a004f0248110040008), (110,0x8003e81ec0de06402f80fc048), (193,0x1ec0ef07383801aa0c804c824c10c08403e81840a004f0248110040008), (310,0xb803f81fa0f107403801820bf05b82a414e09e04c821810808003e81a00c205c02c0140080011), (311,0x1c0c0fe07d03d81e40ee064), (326,0x198092045013000c004), (383,0x4001fa0fa07603a81cc0dc06a83081780a2), (394,0xaa80ff07303081820bf054829c14409c049022810c00a), (483,0x12e07883bc15c07f02080bc054026), (529,0x7c03801a80c8060828413208003e81e40d0061028010406a011), (582,0x3f41e20e607003041700b0057029c142099043021010006e03081600a004f02000c004c00e), (612,0x5202200d50660320148099049024011008604281a00a004c02480c0040011), (719,0x8003f41f40f807603ac1c80dc06a02f0168074), (727,0x16107c01f40f20680308160070035), (900,0x7c03800fa07903401840b004d02480e006a020), (997,0x2000fd07d03e01d80e406a033417e0bc05a02c014e0a404f022810a074), (1086,0xafc0ff07303081820bf054829c14409c049022810c00a), (1175,0x1f00e006a03301900b00548278138099048022810a08003e81e40d006102480a0040011), (1295,0x7003301900c1050826411608603e81e40d0061)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb900b3802ac00d20275078083c3405d601350882832b410ee01e302248113c05ca02e301738208406720203042c8127404da030f016380b441b2d026d832c832b4197201e306938059c04ea0813040a83e24204e006d0204806a406ca07ed011280cec04c30d9306384080e1a4e01350786832e403c60167013a81df405ce02eb03d981f3c0fa207d503038401c1d7e022501088087415860df704ec81d34000e0b0b083883b3c0ee6009d075383442019710fb08e3844bc1a4e044b065c8059c01560069013a83c041e1a02eb009a84414195a0877022780b9c104203390270811b406be035b065b841ac1a2e00cb03fe81ffc1002088f05ef8207c21d6073107644032e238e10fb0225832e4225e0d27009a83c041e1a0069013a8113c05d604e1065b841ac1a2e03ed01ad811e408da0167005584414195a0339006580c1c040607b303038401c015a017908ee4080e08960cb9013a84414195a087700f18111c089e0859041b820cc12f20c9f04738472402fe01b501128090c05da0ad706c98398c198a0c8c8056c04d402ce027503e781f5414e200ad04a34032e238e10fb0225832e4225e0d27009a83c041e1a0069013a8113c05d604e1065b841ac1a2e035b00b380ce401960d99045c831c4044a02b501998076e198a0ad68065c471c21f6044b065c844bc1a4e0135078083c3400d20275022780bac09c20cb708358345c07da047900b3802ac220a0cad00f182084067200cb018780b1c1d6900cb86568349c026a0cb900b3809d406120f7b03d981f3c0fa207d5053883afc015b00090758402ae05ce02eb00348471c225e10fb041080ce41e0208750271820bc01560f51044a8349c144a013500568186c1912075100ed8032c18da01e1013a809ec04f20269060b8120c196e045702288135c11620bd880f0c04d41e1a0821045c806d4037211fd067b8436c18e20fe5001b8363c00060ac5000783334173e046108f98378a03b70821087d821d4105e00ad06448201c0ea2061b01738471c01560f51019c82254144a0f010786844bc1a4e04e30175801a41972027500ed809b403c2077302e081e4c0bca11f900e6832dc1cf60a1f07268213c1cfa111d067b407861042087504178322406060f0d00f18349c02ce027503a881df4026a04e3017380bac06720483023f82e7c10ce03b306668440419ee0e15071781dbc1a6a0015017c806d40122048d056183a9c0b4e0f97068b80a8414ed01db80348471c01560f51065c809d4015a07c503e180b9c10420339044a82894225e0d27009a820bc21f604e3017583c04122a01db0636822e4036a026108fe833dc21b60fc9051d8119418e20461065b8080c199901db816880b1c0582028b0693832e402ce02750410821d4105e0c8904038186c0f8e07c503e081f0c05ce0a25009a8138c05c602eb00f0811fc173e01db01d9833341172042102f6806d4037a038b08fe82b1401ca03cd01e1833dc020a04cb051d83adc02420a2880f0c0a2c1e1a0cb900f18349c02ce027503e381f0405ce0a25009a820bc10ea02eb041080ce40ee601cd090e82c1c143e0cb7021080e2c06da0b9102f282ad4205d01db85128349c026a08750241811fc173e03b30666810841d7a01bf022b811641d7501bf851c82e9410b90119843f8132a015b00ab07a8820bc21f604e3043a801a4238e0821019c802b402320275013d809e404d20c170241832dc148a04d70895812ec05a20914808cc44bc238e00ab07a88349c06720821087d801a405ce08950512804d4015a00cb06368058402f20f0107868138c10ea02e30175822e4036a0119018580c34051602d100df812ec0972086902618076c10aa01e103b8832441696048f839883e2203c3082f0271821d405c602e701758208406720c17073d83bd423da081f03b9837c203b7028b01758349c05ce0a25009a831b4117201b500b0820bc09c6087503d984844097e0773049e4046600d202eb08978471c01560f51069380b9c10420339044a82894026a10fb00568032c18da08b900dd805841e020f0d00f5805e4105e04e3043a80b9405c60815040681d44023201bf00f0812fc0f660f8f0247831b402c20179009a820bc09c60875017280b8c05ce02eb041080ce4182e1171073d847b41bc601db0300817cc23e20f91019d839e2097f02eb009a831b4117201b500b0807ac02f204e3043a80b9c104206070803812fc0bca077105cf8348c199a09d9000181306001e0ac4825fc401c0c0e013504178138c10ea11f508fb4078605c602e705128349c026a033904108032c18da017900b0806fc05d608b900dd820bc09c6087501728119c0f660f8f00f08123e06ba05e503b8811fc173e03b302e583e241f2204c302608226c1ea604bd0195839e203c302eb009a822e403c2016100bc820bc09c602e3041080ce4182e0e7b08f681dcc23de0e43067b4119e1a4e016103038401c23b901bf84178138c10ea0821019c817a40bfa048308f6844a20233080703a882034102a00690175844bc238e00ab07a88349c05ce0821019c82254144a0135087d802b401960c6d045c80984037e01bd00da8058402f20f0107868138c10ea02e3048a80a2c05a20ac50233812e40986048f07c4848340f32072f006d82e7c020a1209008c4123e0e520d27063680584144a07b304628401c24160ccd06c380054241e0cf7051d832da08cf082f0271821d40bfa0569024182e7c0bf60ccd000a833dc21ae0a3b0638832dc0407019307254032e105e04e3043a80b8c05d611ff024780fd40bd2027502fe8059c097e0c1708b88120c173e0203026b817ec199a0897065b402b605ce11c7005583d4410420339044a828941e020f0d0034844bc21f600ad01368032c0619026d81758349c026a0cb9013a831b4117201b700da81df409c6087501738208404da0f5d024182e7c10ce0ccd0880833dc1cf20e2f03b78005405f208b48136c0bac1a4e0135065c809d418da08b900f0805e402ce02e304108108c1c420c17063880d1404d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x100703038000c000e09d881e1c401c0c0e0d27009a832e402ce00a503b8801b417a207310108832bc1ee102038065843ec238e112f06938112c197201670055801a404ea0f01078680bac026a11050656821dc089e02e5017180b9c104203390101805e4117204670782806d40f66076103b3809b4110a00248101c032c21f611c708978349c0896) (ReplayFast.packedGroup 1 0x1e1c0fb41a2e106b065b80f0c1cf6081901aa80f3422ea0ccd060a81e4c1e0a017f045e80db401fa0b91010e8027415ae0c7106628322a079b))))
def a3 : List (Nat × Nat) := [(85,0x7e83801820a905082640c2028), (86,0x3e01c00d806a83341900b804c824c11007d03c81a00c205402480d4040011), (101,0x10107483801aa0c1054828413208a0420184050011), (140,0x8003f41e80f307603701a60bc), (223,0x2000fd07603a81cc0e406e03601aa0c205e0288128054), (237,0x17807c03dc16e08003c81a00b0035), (240,0x8003c41d80e807003041680a9048022c10c08404001f40c20550248090040011), (257,0x1d20e006a83041520a6051028413208a0420184050011), (304,0x2f00f805b021810808003c81d00d0058), (310,0x10007c03b01c00d5064030c1820b8058029414409e04e024011408604201f40d0061028013006a020), (481,0x10007e03e01e20ec07303801b20d506683201840c105c02c014e0a20508264126090045021810808003e81e40e806803081600a004c02480d4040011), (486,0x24c1140860420124022009), (563,0x3801900c1050826412608a043021010006803081700aa011), (583,0xec06e030c09800d), (608,0x8802400a004f0100044010007)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a9087d8112c0ac2044f02aa81124088e00ab02b180b9c09f202eb028280b9405c6006908e3844bc0a5a0553028e83c040a2e050d007d804d40262013d00958328c027e0691030e81b5c1dc2053302ad814dc0d9e07cd043b814ec03c602750621830541642055d024b8159c13aa0565036d8150c0da20c83064083924116e054702a281b4c022a0cfb02308114c08c60511033d837b415ba0557065a82b7c1cca02b503c3812b409ea050902808157c02ba081f041580d8406aa0f7503f68148c0a4207b701b782e9c06f203bb027e814941ca60551029880e34073a053f0281820f406e6018d8243814a4064205130276405760cf6076f03ab82b0411b60e54808ac04d410420ca3009e804ac0d9e0c15036d821dc027e044b02238113c05ca02e3017380ce408da035f01ad8207c1cae080b04148202415ba067b06f6812b423a100fb806581e940f4e10fb02258113c015602e5017180b9c05d6006908e3844bc10420f01007d8045402ba0275013c809a4177e062d07e881be40e1e0c4300b0827541d420c15037783f34001e11d680aec3c04225e11c7003480bac05ce02e30172802ac21f6044b0065803ec022a07a503d38113c02ba0bbf031681be41886017900b08065202bb0f0108978471c00d202eb017380b8c05ca00ab087d8112c019600fb008a80a1410420339040280c3c0f4a07a702278059c2222092f00ae82c440c2606970621805e40329015d843b81f3402ce080503d581c640f4a07a703d48112c089e02e5017180b9c05d60821019c8108c220a015d0101805e41b3208b90781840f41e0a0dbd00da806dc03860225012181d840ece02ed04a082b5c119e0c6500128009c0f360ae10621846ec002a037104158332c182a018c81b8c05e4119e079b038c81e940f4e0ab501b28312422e201f308b04080e0f9a016703d581e940f4e07a9070281894188609d505ad83a241ad6017f06c981aa405da068103b78463c192a010907934057602ce02eb0882821dc0896044f017280b8c05ce0821019c8138408f2035f040f8057402f20d99045c840f41e0a0dbd00da806dc03860225012181d840ece02ed04a082b5c119e002503cd80636189201f301258458202bb01670702818940dfa0c4308358275416b606f50744835ac02fe0ad706c980e3403f206a9043980bb4056a0e6e808ac1e940f4e0691030e81b440dae0ee100bc83ddc04ea0c4300d483c1413aa01b503b0837ca01f700cb01428208406720805018781eac0f4a07a703d4843ec089604470227802ac05ca02e70175801a4238e112f078081434053a0b6700ae803ec09d20275013d809a4031a0bbf031683f440dca070f062181e6413aa0ee7080484144152900fb814280a7416ce080503d581e940f4e07a902258111c089e02e5017180b9c05d60821019c8145c04060bbf034e818b41fa206e5062181df402f6079906a182754209a0e89077380fdc02b60a9501b880b5c0e020811015b829dc0d5e0ded051f801cc1dd200fb00f682a3a01f706e500bd818b40f4a07a705df8310c13aa0e8900ad81c041fa2104d014e80fdc05ae02b703cc83b6c0a1e0509053b8146c09fe0ee7007d814a406e20527054a820640a8a054902818350c0a82054b03978159c0a6a04fd029c813cc0ac2055502b1813e40a0a052d02a9814740aba02310121808fc046e02410507806b41c0e0ba9008a8003c0022077102ad814dc0dde04f7029180d941c9a08af0217811841506056503878147c0aa2055901da80dfc1902053f0298813ba040702e7017580ce402ce016d05888184c0d260c4300bd80656207a09d480b6c059c03c61105061581884188609d505ad835ac21a20d93035280bb405f20a77033e81b84001a0ca480aec032c050a029d05b38208406720805018781eac0f4a07a703d4843ec089604470227802ac05ca02e3017380bac00d211c7089783c040d22061d036b83b840d9a027506218441402f60799087e81cbc13aa03f700ae805b4162e0a95016b81b4c048e0237040c80ad41d0a0caf06f6843ac0ee20e4d036d4032e21f6044b0227802ac05ce02eb00348471c225e033907808349c1e1a0cb9013a8059c1d0201350065844140c1e0609030d8287c10ee01950650833d417820d6080cac21dc0f8a07c3009a8112c197201e300b3809d4089e02e70175820840672047d0237811e407420ccd010180c1419120355075181dbc1a6a01b5010882b0c15ae0d9300ca8064c18e20cb701e1c331409b5020383e281f0c026a0cb900f18059c04ea02e7017583f240ede0d3500da8084415860ea7056b8364c03260d170638832dc096202b505c44032e00d20f0108e383c3421f6044b065c8078c225e0d2700b3809d41b06044f005580b9405c602e7017582084067201350065831b40846017906cc822e4207a0d3d023383c1418e201b501128090c0ec2076703c781e5415ae08cf063280094198a079b044781ecc0cce08370419830f403e601fb065b8345c156a02b5041582a5c07c500cb88e3844bc1a4e10fb0225832e402ce00ab0034809d41e020f0d0175804d4220a0cad00f181124089e0821019c8032c0ffe0803042d819a4111e0f8d024e80b04058e02d1075f83aac044a036d045c84094035100cb80658471c225e0d27087d8112c197201670055801a404ea0f01078680bac026a110506568078c1b06044902238113c05ce0821019c8080c060e03c300bc8366411720f03081e834f408ce0f050638806d4044a024303d981d840ece078f03ca80bb415ae08cf033381864004e0cf703cd80054187a0ccd00f983a9207870d27065c8059c04ea0f0d0175804d4220a0cad043b80b9405c603c3032c810841032082b054e83e2208430f0d065c8078c10b2049d041b820c404ea042101f680a941a2e03cf0835805fc1e260e7a8210c20cc106e0859032c832e404ea0f0d0882832b403c610df00bf810241e2607ed054380d94067611c881e1c349c19720167013a80bac026a11050656821dc03c602e703d980f0c0159) (ReplayFast.packedGroup 2 0x11587298121c16f603dd01ed82b5200f307a7084b818fc0f5607a9031b82dc40e2a064103268059c04ea0f01031d8078c100a02850882830ac0f9a0b210323805e41b3208b90782833e41e2e01b700de808940486076103ae80bb405f20ad7046781e6c1666078903c5801e40e3e00fe807dc032c050a0821019c82014061e04f303d581e940f4e))
def a4 : List (Nat × Nat) := [(60,0x3f01f00e006402c01520a704e026412008503e81a00c20500140080020007), (101,0xe907003041520a104c82100c2028), (125,0xe907003041520a104c8184050011), (138,0x7d03e01ec0f407983b81ae0d406783341820b204c825812808e04402000fa07903901a00c205802a8138088035), (182,0x1f80f807003541980c805c02a414e09904a024812008a044021810007d03c81a00c205002480d4040011), (198,0x2000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407103801be0dc06d035c1a80d306803301960ca064031c18807d03d81e80f306902dc0e4046), (481,0x10007f83b81bc0be05b81f80f2077)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e5017180bac0616091504ab8205c102610270895806a4036a01bb01218398c0462076703c981e64004a002705cf832b41f1200090666810240792001503f682dec19ee033d01988394406ca0c71065b8065601360b6c8099c471c00f20f51041080ce4112a07b3078083c3400d210fb00568139407ea0aad007781df405ce0e8108978349c026a00ab01758058402b60d170565832dc04d20133014580b04058e10b304ac806d40486017f00c1c398c119a02308099c3c04015a00790077843ec09ca033901fa812e409160821044a812ec1ea211c708978349c02b60d17025383c3418e20ae3003482b2c196e026900b0805a40f660855042882ab40efa02e70740804d4015602e5017180bac0616091504ab8205c0ea20e7904778409c02660b7b04ac80adc03060409065681e640e5e092d0825809040486105d00d682ea40326049280c1c2a0c20650133878680a8405720b9900dc840aa01df10fb005681394067211c70173801e41ea20e8108978349c026a0f01078682084112a00ab0175801a404ea01670882832b410ee01330636805e411720f0307828032c036a048305cf81d840ece0795014580f34004e0ccd048a82d840f660015007d833dc038e00ee8099c43ec00f20f5108e380ce405ce0e8108978349c026a00ab0034809d41e020f0d01758059c220a0cad043b802b409ca0821044a80fd4026601cb00e38073409060b9f0666806540f6607cf03ea80f3401960ebd00bc843541bf6036b01b68122c096e0183042e40656225e11c7003c83d441a4e0167019c80b9c1d020135078083c34015602eb0034843ec032a00fa8099c02b407ea007907a88471c067202e70740844bc1a4e01350055801a404ea0f01078680bac02ce110506568078c21f604e503be8360c10420895017280b8c026607b303f381f940f9e07d103ea8194c079a00cb00bc805cc02fa10d506fd827042132036b01b68122c096e09b9007e826dc037a010d00848272c15860ac503a28277c135609b104e8809b414e203210186839f4199a095d08ba8410206430a8b078681d4406060deb004e80bb60102008e8136c16dc0b620ea70101c0fa41a2d013388978471c00f20f5106938059c067202e70740804d41e020f0d005580bac00d210fb009980656051602c700658063602f210b08099c2144026a027500b384414195a0877041080c2c122a095707bd8409c21a603a10782806d4199a076103b381e4c0f2a0027000a8120c01f60cf70077c119401de02ed072880bcc208a0a168068c07dc196d00ad819c8471c05ce007907a883a04225e0d27009a83c041e1a0821044a802ac05d60069087d832e404ea01670056831b402f208b9078183c140196022503ca80a2c079a030b03d98204c01f6013302118366415ae0c7100f982ad4196d00ad803c83d44238e0cb9019c80b9c1d02112f0693804d401560069013a83c041e1a02eb00b384414195a01e304108225405ca02e3087d802b41eba01cb00e3804cc0f6607e703f281f3c0fa207d5032980f34213600cb04d4805e402fe09af00c680b4407aa03d301b580db4093a113100ae8213c196e0c1506668316401a1018d841080ce400f20895017280b8c0ca6109b04d4826bc0faa07d103e781f940fce10fb07a88471c197202e70740844bc1a4e01350055801a404ea0f01078680bac02ce11050656821dc0efa030b048a8204c100e015d065b81384148a0e51060a8120c1cf60cf7073c833341492035d005281dc4002a04ab057483d84207d015d8786804d4197201670065805fc02f201e3013a81df41b06013f0121804f40ece10b4809fc32e402ce0ac306998065c1a2e03ed01f4844c407a5013d80da8090c004a0761085a404ce225e11c7003c83d441a4e0cb900e38072c1eba0069078083c3403c60167019c80b9c1d020135005580bac21f6084b042c8127401f6028b016380b44019601790478403ee0c320667009a809d402ce11050656821dc03c60d83041080c2c12ae0f7b081380e8403520f05006583334036a024303b081d9c0f1e000300038233c004e0c3d000a808a4220500ad803c83d44238e0cb9019c80b9c1d02112f0693804d401560069013a83c041e1a02eb00b384414195a01e304108225421f600fb03d981f3c0fa207d501e68032c02f2017f008a8345c07da00ad01ea80f4c06d6049d08988213c208203e901ba83162022b08770693832e402ce106b08ba832dc199a04e101d08253a01f7006907808471c00f20f510786832e403c6112f06938059c067202e70740804d4015602e5017180bac21f6084b042c8127401f6028b016380b440196017906cb403ee19720d27009a809d402ce11050656821dc1042089501858255c101a0f7b01368409c08e203a101ad806a41e0a0ccd00da81d840ece0d870013800541d4500cb813a806a41e0a01b503b08233200f300ab02b180b9c09f202eb028280b9405c6006908e3844bc0a5a0553087d80ce40a3a082107808145c0a1a044f0223811240896055502b08032c0f5207a703d281eac050a0805027980c3c01f60641031d81934212e063f031b8180c0efa01e3013a8059c1c12055d02b38151c186e09d5003c804b4024e0133009b814cc1856053703228156c0a7607cd043b830541642056503288150c0c8e0497064083924116e05450324804540902046102298118c0a220639070082b740aae0adf073280ad40f0e04ad0284813dc0a02055f009e820ac06c2035507ba81fb40a46052103db80394174e037901dd813f40a4a0e5302a8814c4071a039d029f8140c107a00f900c6404f6103e0e770560839bc06ca0d93004e81db417f50115817381e9c212e0c2b043b81f340c8a080503d281ea4088e02e501718208408da035f040f804541cda0e00808ac1e9c212e0c2b0142820140f9a0b210323805e410ee0645030181e940f56063f03d4818dc1c120c3704ea8112c0c9a0167013a8113c05da02b5031c828c41cca0e6903f68109c10160829045e82b740f6e00e503c3812b40229) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x183013d809e404d20cb7019081cfc06620483023f82e7c076604d50266810240801033187a8801a4238e10fb041080ce4102e081b089580c32064302e50171846a2030701a900da8090c0305026d80998471c00f20f51041080ce4112a07b30428803bc21f600ad027280fd4097604b9078083c3400d20aad03be80b9c1d02112f0693804d40156) (ReplayFast.packedGroup 0 0x2670895005580bac0f660851041b820d40266026d014580b1c031a))))
def a5 : List (Nat × Nat) := [(60,0x7483801820a905082640c2028), (86,0xf807003041520a104c82280c2028), (101,0xfc07002400fa07903081700b005001a8080022008), (104,0x1fc08604201e40ee037), (119,0xe006082a414209904501e40c2028), (125,0x3f01e20e8070030c1820b8054824011008604201f40f207003301900c204901a80a0040011), (138,0x1f00f1074038019a0c806082c010c08404001a00c205702800d4040008), (153,0x2000f707883a01c00d806a83201820b805802a4142099049024011408604201f40e806102800f0050011), (158,0x31a85841f80da06102e812008003f81f40e8066032014008403c0100044018008), (159,0x16007e03e01c80e006e03541a40b404c825812808604201fc0fa06102a0140092020), (174,0xc6a0fc07c03901c00da06a83481840ba05a026412c094048021810807f03e81980c80610248080022008), (193,0x1f80e004802000fa07403081700b005001e0080022008), (198,0x3601aa0c304a01f40c205d), (202,0xa001fc0fa04101b80d4060020), (257,0x7b03781b00d204b0218108056), (374,0x13405a01d007803b01c00dc06a024), (400,0x2000ff06d03041600a104c8248114040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b3065982acc079a03ed00538019c128e0d1705c8844140196021b068c832b402fe09770666821dc06da018f840c822f2002f11c7054580ce4104210fb003c844bc1a4e0f010786801a40efa044f0225832e404ea00ab009a8078c02ce056102248111c1b06050d0270811b408f20473023d832dc0ab600ad01458334c060e050b00888089404c60217010e8091c01fa00ff00c783b2c00d60061002c8019c05820857042d8182c0caa049d05e7832b406da001701f680b0c1a2e0d1b044580644162a00f30768833340362037901be805fc12420819076680d9a002f005900308349c026a0167013a832dc044a0ecb010e803fc01fa0247010b808440a2a056307868078c0aba054702b381df41b06051701b68005c03620b17046783a440eca07990075c1e541e7e022d0114803ac1882071d085f4005e0a4e106300338140c00d605230278832dc19020565027c8349c026a053902aa8141c0a5a0553028e805e402f6017f00cd843040a8203d7029980e240a9a039102a780aec0542081903988210c0a0204fb01b382a0c0a220cf703b78290c0052051f000a8005c199a037d029780cf401ee0ad501f081fec0865033d827b833340a6e055902a28345c07720373029e814ac15aa04ed0168c0f7c0abd02c186938059c01fa0cb707868078c04ea077d06c181ecc0fce07e503ef81f640c0e1007062582704213203ed04dc8277c1a2e09b704d58064403ea0b1504e5826c413b209d106ba81d340e3a02570129c1dd40115018f8693804d419720167010e803f403c6027508828032c195a017900bf803bc0f66080105fb83b2202230cb900f18059c04ea10d10862403be197207cf03e881f541d9e0ebe8056c44bc238e0d27009a801a421f6044b065c809d4089e0f010786801e41042033907c681ecc19660ab301f68019c20d60d168055c138c105e036301b48031c04a5007980348471c225e10fb041080ce41e0202eb0173802ac00f20f51044a8349c1e1a0e81009a81df4015a061b0076803bc18da017900f58058401960183065c813a404f202690088832dc05a20bed05eb812ec093e04a1024c82aa410c20e51070a80c3201df007907a8844bc238e0d27019c80b9c1d0200ad00768186c0f8e07e903e081fac00d20f01078681df4026a0821044a802ac05c602eb087d8063c058202d100e4803bc197204e50556812e409760491024580cf40306017b00bf832b410ee0ca101c580e8406da03c10666842f404d900ef8693803b4200a09a904d78186c0f8e07c503f481f040f8607eb03be804d41b060821013a8078c0196110500bf832b410ee0ca101c580e8406d6036d066683bac217a00ef06c781cb402460cb700ef81dcc039a08ac80efc345c1a4e048305228292418b20d5080e4c186c0f8a060903f4804d402ce015b065c8345c09ca0c1f0565812ec0922048b065b81294094e04a9019e821741552103906388114c11560ccd067b8064c0ede0d3500e2c096c14a9018f803c83d44225e11c7069380ce405ce0e810056803b4200a09a904d78186c0f8e07c5030481fa40f8207c303f5801a41e020f0d03be804d410420895005580bac21f6030b048a8205c1026080700c78139407ea01110556807240306017b00bf832b41942038b01d080db4199a10bd07758345c1b1e01df025c80714097501df8693804d4217a0d1702728360c02460cb7060c839cc09160cf7052481dbc0906079300e6816fc1a3d01c981fa813940c3607c703e2818240fd207c300b38056c183e04bb068b807160916086902538070622460e1480c7c349c01da100504d4826bc0c3607c703e281fa40f8207c303f581df4026a0d83017380bac10420339065c809d402ce01e300658441402fe0cad065080e2c0742036d066682574217a0eeb068b8363c07da00ef0091832dc02660b9107ae8120c148a0e51052483854076e02b5051b404ce013a121e8091c059c04ea013500c9806ac036a01bd012182c2c01fa076100e58071c216900ef827080d6c08e20cb7075c83a8a01db000300038363a015b006907808471c00f20f51078681df4067202e70740844bc1a4e0135041082254015602eb087d802b409ca00ef0099831b402f201eb00b0803b40f6603cd00c1809e404d20cb7008880b44097204bb05f68127c094204990554821841ca210b88088c3d44238e00690134832dc04f210fb041080ce406160915040b8204c148a112a8076c44bc238e007907a88349c02660c6d00b0801a41e020f0d00f5805e401de10fb0056813940efa0339017383a04026a0d83005580b9405d6082104288199c0c32084b042c820d4093204b9016880fc40616091504ab8345c102e08130895822e41e06018300da8070404860b9f02418000c000e08cf0731808c4199a0c3903c681d9c0f3200ed00c78009c1f1200150213833dc0e7e046500888048a026700ef087d802b409ca006907808471c00f20f51078681df4067202e70740844bc1a4e013506c182084112a00ab017280b8c05d603f50556812e4097604910245804cc0fce07e503e881f540ca6065901e68426c135209af019e80d7404da015b00ef8060c02f610d5065680db410ee10bd066682e7c0742079300e280724090a10b701b8c116c196d035d8410843ec238e0069003c83d440672089500568139401de03f5025d812e40922048b009981964067a112f069380b9c1d0203cd08038181c1e020f0d055681df4026a00ab017580c2c122a0a71040b81d4410d20169042e8060c02f610d5065680db41cfa0ccd075e83bac090609d903b981cb415fa0b0a819ec09e404d20aaf065b4077e1a4e015b009a845d403060ccd00bd84354195a036d043b80e8401fa0b9f02428077c0212033183b98300a04db04bb044a8345c159604a50253832dc10ba0aa9085d81e1404da04530242840dc072a02c781cb80faa04db0d1706938333417160c548099c03bc06720079087d802b409ca03f5025d83c04238e0f510786801a4155a077d017383a04225e0d27009a820840265) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcad00bf821dc067a0cb701ad82e4417a2036d011280844043a0ac30562803fc024202c281adc0274014a0b25063840cf6195a08770693804d419720167008880894043a0ac3007e8064c06da02c38666822f4074207310756408a6002e03390410843ec00f2112f08e38349c1e020f0d003481df4089e044b065c809d40156013500f18059c1f1a) (ReplayFast.packedGroup 1 0x8ec0e04150607ed008f8047419ee0351012a81dbc1afa00288090c349c0efa0cb9013a802ac026a01e300b3844140196))))
def a6 : List (Nat × Nat) := [(11,0x2020e907003541840c1054826412008a0420184050011), (60,0x3801820a905082640c2028), (85,0x1fa0f807883801aa0c105c02c014009904001e40d006102480f006a011), (86,0x1d20e006a83081820a904c822811008403f8184050011), (117,0x2680c405a02c80fe07d03d81d00da05f02d015009804502100f006a024011007803800a), (118,0x8b0420124022009), (119,0x1f00e006683201840b8053026412608a043021010007f03e81d00d005802a0140040008), (136,0xbc03e01aa0b8050026411408904302100fe07d0340184092035), (142,0xbf04b82200fe075036819c0cb061030417e0ba04e024812008a043021010007f03e81780a004f023808804201e00e0044014008), (144,0x4001f00f107003541900c105c02c0140099048022811208604201f40d006101a8080022008), (145,0xc6a0fc07003681900c205d02400fe07d03c81d00c204f024811008403c0100044010005), (153,0x3fc1e20c105e02e016008604201e4072035), (199,0x3b01b80cf066831017a04c), (224,0x10007e03dc1e40f107603a01cc0e406503081820bc05d02d81600aa0538288132092047022c10c084), (226,0x11107f02000fe07602f013c06e02f), (228,0x7e03c41d00d806a83041700b0051026412008b04302100fa06102c8124040011), (239,0x8003fc1e20ec07403901b00d506703201840b0054828812c08904302100e0056), (276,0x1d20e006a83081820a904c82401140880420184050011), (297,0x13405a01d007e03c01d80d4048014), (310,0x4001f80f907903c41d00e407003681b00d206403081740b805802a413c096044821810807d03c01840ac028), (352,0x2fc14809a03f81aa0c806102e01680a2050026411408604201f40f206803081680a002200f0070030008), (355,0xd806b83481a20cf065831812c056), (360,0xfb837c1ae0d3), (408,0xb804401e20ef04802000e20680280080022008), (429,0x2000ff060828013208604201e4072035), (440,0x1e20ef067821810807e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bb07898032c00c20059003384264064e02cb865c8078c1a4e0167013a8360c15ae0d9301cb831c4166a0cc5065b8314c1d8e0d7b068b80b2c119e0243011f806c401fe019300cb8308c199903bb8693803b4026a07c703e281f040f860cb900f18059c04ea017b00bf832b410ee0ca101c5811bc08f203a101b683f24199a0b91007e81dbc002a009d005280d6c021601090014831c416320cb703ad80d04068e097081cac349c026a0cb900b3809d41e1a03bb063682244072903bb8693804d4197201e300b3809d4046a0f1301dd838e4195a079905e780df4048e03c981cb82df207770d27065c8059c026a027507898078c1b0600cb00308016400ce109905be80e5c064f02250123806c4179e0e63046782c5c195a0d7b03b381e4c196e0b03019340e5e19720ad706c98412418e20b35065b408d6197201e306938059c04ea017900bd805fc195a087706b080e2c08f2036d05c8803f4014e035b010e82df421c60cb6800bc44bc238e0d27087d8112c197201670034809d4088e044f078083c3400f20821019c8005c1cea0da3074082aac195a012d00bd81e6406fa0ab303d9808d4159206bf001d80edc1b6a00a50531408d61972027500bd81e6406fa0ab300f181df416fa023505e782c34048e104905e8832dc09c2035a811ac32e403c6027503be8138c105e0a63024480da4014a0bd101128091c0362023503c08174c07220a850205840b207230833041b8216419720cb70824806441a2e03ed015a8439206fb118b06d34005e225e11c70693843ec08960cb900b3801a404ea044f078083c3400f20821019c804d4002e0c6d00bc83c4c14c6037d01db80e44050e039581ca82b2207230d270225832e404ea01670636805e406720821009a83c34089e0f13053180edc0c320667032c8078c072e028b00658018400b2039101dcc18640cce0179065c8078c1a4e0167013a83c2c1d220d17056b8412403f20db30463806f404860de881cbc349c19720167064d80e5a076f0659063683c3400760fb5089f81fbc0fe20cad043b83e22072f0d27065c8059c026a02750786831b402f20f1300f18360c01960d99069e822e41e0a00090638806d4044a024303b081d9c0f1e0795056482cd415ae08cf001383ed4196e01f3039c8361206fb11c7000b831b4225e0d27009a843ec08960cb900b3801a404ea044f078083c3400f2033901be80a1c123607b303e782acc072b0c9b04a3808941255037d88978005c238e0d27063682f0406720821087d801e408960cb900b3804d400d20275078083c34089e017907898298c03c600ad01458334c060e00cb00308016406ea037d01c8c32dc09c2035b05c882f4401b602250123832b403620e63058b82eb4182a076705818333206fb0a8b0786832e403c60d2700b3809d41b0600eb008e40dd60c0e0d2c808ec32e415ae1049075f402b600d211c70636805e4225e0d27009a832e402ce0f010786801e421f60821019c83e340f6607cf055980f341936118b00654005e225e11c70693804d421f6044b065c8059c00d20275022783c041e1a077d003c82084067200ab000b80a1c1236011d03d9802b419660ab301e6832dc07da006702b88345c220a0d19065680c9e182a0ccc800bc0ce4104210fb003c844bc238e0d27078083c3400d2077d02278112c197202750055804d402ce00170334820c40cb20667030c82164106e0833041a804740516037500308016406fa0ac705798206c1032082b04168409c064a0cb701ad82a1417a2024705e784164195903258693832e402ce027507868360c022200eb011280c8c0362032501938065c0322037f81f18345a06fb0659033480ce410420d2703be8113c08960cb9013a802ac03c601670270811b408f20cb70473804441d860ec481bac349c0efa0cb9013a802ac026a016708828048401960cad023c811cc02fe0390808ec21640c320667032c820c40cd203390410843ec00f2112f08e38349c1e020f0d003481df4089e044b065c809d40156013500f18059c0892044706c18047400c20059003382df406ea037d056382bcc10360813040c820ac061e10270196831c41b52032306c980d2c01d60cb681bec01e406720f01087d8471c00d2112f06938113c088e04490225804d410420f0d03be832e404ea00ab008e8019c16fa083504188078c02ce04e1023c811cc196e1049056b80894043a024705e7832b412f20f7b066f83b4402fe030f040c8345c161a03ed03b28442206eb0079019c83c0421f611c70034844bc1a4e044f02238112408960135041083c340efa0cb9013a802ac023a006705be8016400c2061903338196403c6016706c18000c000e0375056382bcc1026082b041681fd4061e07ed075480cb40e7e02a10638830fc1b26009d004083d6a06eb06190333832e403c6027506c18138408f20cb70824835cc15ae024705e783b04119d011d8786832e403c60167013a80d74044a10d105e88364c16fa00a5063880474164a011e81aec2164093a08370418822e40352033d80bf8437c045302a501e74047e10660837042c832e4196e106b068b80fb4056a11c8808ec32e404ea04e1023c832dc193e104906544005e06720821087d801e4225e11c7069383c041e1a006903be8113c08960cb9013a802ac026a01e300b381124002e022901458334c02420ac7003382bcc103608190415820b4023a035b05c882f44043a0247007f82f3c195a036d008f80fb41a2e088b066683054117a02c383c9805fc162d011f86568312c0f660a85042d81024093a038b045e8210c107e0ccd075b80aec07b1011d80338016400c20a8b0693804d41e1a0cb900f18059c04ea0d83065b80444044a0263010880854042e021d012383b2c01fa00ff05e780b04195a0857042d8182c0caa036d024e803ac02fe011d045e80fb41a5d00eb812382f3c02ce021d007e809d4044a0ecb010b8078c0efa01b1058b8233c1d220765007540476195a0cb7002c8018402f2017f00cd80f5c071608bd0421804741999) (ReplayFast.packedGroup 2 0x17906478109c01960061002c84264079e021d0123832fc162e0cad01e9c1dac071503cf830781f840c1a09df04d5826c41bf2071506368186c0f8e060903e0832e403c60d83069382b5c1b260c71059a832dc1af601f100f98233c1666023f0120832fc1a56087701c540c9e1a4e00ed009a8186c0c1a060903ed8183c197201e300b3809d41b06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1700a2839d41e5d01458225832e404ea0145030d818340f8e060903ed81f040f8607eb03078349c02ce044f07868208406720135007680e54050e03070193831b41782) (ReplayFast.packedGroup 0 0x2f10fb041080ce41e02))))
def a7 : List (Nat × Nat) := [(11,0x7483801900c1054828013208604201f40c2028), (86,0x1f00e006a03081820a904c82401140880420184050011), (117,0x2f20fc07003201880b405901fc0fa07903401840b8050024810806a02200f0070014008), (142,0x5e01f00c205c029813208a043021010007f03a01a00b0035), (143,0xfe07c03981c00d5061826412e08604202000d006102c014006a020), (276,0x7a03701b20d50690310132054), (282,0x7c03c41d20d506503201840c105c0288140099049023011008604201f40d006102e814006a008), (353,0x17c07e037410007d03c81c40c2035), (357,0x5a70bc03f01f00f107003541900c206082e01440a004c824811208604201f40d006102e01400800350110078030008), (402,0x7e03e01e40e006a83481900c606202fc1740b805a0288140099049022811208604201fc0fa06803081700a002200f0070014008), (414,0x3f01f00f407203541a40c406182d013207d03a01840ba054), (430,0x16007e03e01c80e006a830c16809904001f40e806102c0140092020), (442,0x54826411200b), (446,0x3e01e20c105c028013208003e81e40d806802e016006a019), (447,0x7b03781a40c604b0218108056), (456,0x7f03e01cc0de06a830c13209704302100c205f), (459,0x5e01f00f1060828013209704302101000740340160080035), (475,0x3f01e20d406182d012a08a043021010007d03c81700b0049), (476,0x1f80f8070032018609904302100fe07d03401840aa05001a8078038008), (477,0xf807883a41aa0c806082e01600a6050026412008b04302100fa068030817406a011), (484,0x2f00f807883541820b8050026411008604202000e806802c010006a018), (487,0x5a70bc03f01f00f106e03501900c4060828013208b043021010007d03401700b005002000d403c011), (489,0x37019a0ca06202300da04c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd1063880d2c048e0bef073c82f3c199a08450427839f41959013f83d981f9c1e1a0cb900f18349c02ce027506c1832dc218a0d7501318085c043a01150160403be1e1a0cb900f18349c02ce027506c180d9c181e0cb700778072c038e0c2f008a80484027b08510813804ce119e024300d88065c03220391068b80fb418b50121865b8078c04ea0d8303d981f9c0fca07df03ec8312c213203ed04ef8345c1356019100fa80444136101158765805cc1849011184da82724127e071303be82704138609b9038a826dc139609d1005e8095c04ca023303ae82ccc010a0a128077c32dc1e1a0cb900f18349c02ce027506c184314044a0263010b808741d9602c104188196410b2083704198409c01d608230192401b6225e11c70693832e402ce0069013a804d41e020f0d087d801b410ea08770883401b6225e11c70693832e402ce0069013a802b406ea0cd3014380a2c026a0821019c8005c112a0f01078681df400f210fb00368204c1032082b0416820bc061a11050065832b402fa1027084c81ecc13ba100704d4826bc01de0f5d00e58071c02220cb7027083944182a035b0522833dc1cf20ccd03b7800541eda0b3501a282ba4036a00b105338344a022307b303ea81f440f9e07e7065c8059c026a0275078684414195a00cb00f181df41b06013d00ae81d9c06d610b70099403be0f6607d103e780a2c050e0d27009a832e402ce082f0065805e404ea110506568078c1042033900908045406ae0d1701f683aca00db006907808471c1e1a0cb900f1844bc1a4e0167013a802b419a602870145804d410420339000b8225400f210fb0077801b40e62011107ae8072c038e0395007d832dc220a00cb0656805e402fa017f08318426413ba09a904d7804f41062084b042c820dc21be049d0114404f61e1a0135065c8059c0196017f00bc809d4220a0cad00f181df41b0607b303f381f940f9e07d103ea804f4027e0d3301b5804ce1a2e03ed086a404461a4e0cb900b3809d4026a077d0090802ac09c21105065b832b402220225010882b0c004a019303b981dbc199a0e4f067b401b6015a00ef0181801a41e0211c70786832e403c6112f06938059c04ea0cd3014380a2c026a0821019c8005c112a0079087d8207c00da0f5d00e58071c072a00fb065b8441401960cad00be8409c20c6109903d9827740fce07e503e781f440faa09a904d780574108e036b077a8435406ce03ed005280f5c1a2d006d8410802b401de0303040f844bc238e0d27065c8059c00d20275014380a2c026a0339000b822541e020f0d03be801e421f601210036802ac09c203670065832dc1dea017900bf8409c0222084d0423842ec0f660225019681f3c0faa013e8077c44bc238e0d27065c8059c00d2027500568334c050e028b009a8208406720017044a83c041e1a077d003c843ec061a08150403803bc1eba01cb00e3803ec220a00cb0656805f4204e1063084c81ecc13ba07e703f281f3c0fa207d504d4826bc02ba0cb7027083944181e0c15009980da419ee077106668031c16a500fb813a81df409c60a6301ae80da4173e048303b880294196e00c7066681174240e0ae88077c32e403c60d2700b3809d4026a077d0090802ac09c211050065832dc195a01790813803bc0f6500ad841080ce4002e089507808471c1e1a112f0693801e400d210fb01858245412ae08170409820340ea208070772802b40fb60609007d8139412960ac701b481dc4028a0c6d0448807840ada0ea880a2c139406d2061b03e3818240fd207c3078681df407ea0aad00a2847fc097204bb024580cbc10d201c080a2c252c018e0f0d08da8453c05420ea8807dc18240fb6033907728349c026a0f0d065c8059c01f60c6d044882b24193600a705ce403ee1e1a0cb900f18349c02ce100504d4826bc01da061b03f481fac06720ee5009a81df41b06082100a2803ec1eba0395065b80d74220a011f065683284074e03a106668048c1dd60d8e81aec3b9409c60a6302bf80da4173e08a30666403ee197201e306938059c01da013503be802ac01f6011f83e384414195a0ca101d380db40196017f01c5403ee19720d2705c8803f4014e00a5010e80f22015b0079019c843ec00d20821000b80c2c10260ee503a88205c12ae091508978471c1a4e0135044a83c041e1a077d00568139412960ac701b481dc4018e00fb0636807ac1e720ba30332806e403860f4507df8257c18e20ab30754823dc1f6a07f107c4403ee06720821027280da412960f0d03be80fd419660aad03d983e3c01f6032d019782df4236a04ba807dc031c1e1a0821019c831c41b520f45018c80a84090605a10754402b600f20339087d801a41042001701858204c1dca0751040b8255c122a0f0108e383c340efa112f0693832e402ce00ad042882154204e011f01ae83d74039601c701ca80ecc076e0c9b007d40ece196e0821019c8138c16620b9f02418333422020cd881aec31b41a4e0cb900b383b94026a0f0d07898298c06ce03b7033282b24054b00a708c84047e00d20339000b8255c1042030b040b8409c1e0211c70786832e403c6112f06938059c00f210fb040983b94100e0751048a804d40efa011f07ae8072c038e02a5007d8051600d6006708848051406cd00fb80b382084061601350882803ec195a03a707bd40a9609c60a630821823ec173e057f02e580eca023f0f0d065c8078c02ce0ee5009a81df41e2600ab01b38303c023e0067088480516054a0ea8808fc21441e1a0cb900f18059c06ba011f00dc8089421460b7c8056c01a41e0211c70786832e403c6112f06938059c00f20339087d82084002e030b040983b94100e0751040b8255c122a0135044a81ecc0fce07d903e8832cc156603cd00538019c231611050656805141eba0395065b80f5c1a2e03ed0636802b402f208c501d3836da07af0167054c834ca072b0821027083944148203278522839e2028b0d27065c8059c1e1a1191008a8444c1a2e03ed06364005e00f2006908e3844bc002d) (ReplayFast.packedGroup 2 0xb31002c8019c01de082d084c820ac027e0831032c8214410b2083704198409c01d60cb7027082cd41bfe0af28075c3c34197201e306938059c04ea0d8308628089401d601b1019180cac032e0191019480dfa027f0067002c801841662006b0693832e402ce0275009a83c340f6607df06258277c07da09ab068b826c4027e04e101ad82cd415e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x14583b282d22027f0cb9068b832dc03ea0c71081f80bdc127202f9025a833dc10a6084903b7802ec0ea60a8904e9403ae00c2033904108349c026a028b066980dd400d6) (ReplayFast.packedGroup 0 0x9fc26dc139609d1009f8027415de))))
def a8 : List (Nat × Nat) := [(11,0x7483801820a904c82100c2028), (54,0x7c03801aa0c1054826411408403080a0040011), (86,0xe006082a41320880420184050011), (117,0x7c03c41d80e807003541900c105a02a414e0a2050026411808a044821810807d0340184042011), (119,0xfc07c03b01c00d506403041780b805a02c01440a004c823011408904302100fa061028010004401e00e0060014008), (125,0x3f41e20ec07403801820bc05c02c014009004302100fa07903801840b005001a8080022008), (136,0xc6e0fe07e03681840bf05d02000fe07d03d01d80e806602f0168084035), (138,0x3f01c008003f81f40f4074030816c0b0050), (143,0x7e03c41d80e006a823011608604202000fa07903081600a004501a8080022008), (144,0x3f81f80d506102fc1700a2050026411408604201f40f407903301840b40350110078038018), (153,0x7f03f01f00e60700354186099045021810808003f81f40f407403081700b0050), (158,0x7f03f01f00ec0700354186099046022810c08404001fc0fa07a03a01840b0050), (159,0x1c0cd6463707f03f01f00e806b030817c0ba05c02d01520a7052024c10c08404001fc0fa07a03c81d80e806603201780b004201e00d4050011), (162,0x7e03e010007d03d01e40ec07402c00f0070025), (338,0x3e016808003e81e40d005801a8090032014), (403,0x8003fc1e20ec05b02c015c0a90538218108070), (430,0x1fa0f107603a01c00c105e02e01600a004302100fe07d03801840b005001a8080022008), (458,0xff07883b01d00c105e02a414e0a004c8218108070)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xccd064480e84100e00bb846280e4a01730821087d80ce4238e0069003c83c041e1a001708978349c026a00ad014580a1c197201670036831b402f200870598801dc0fb607eb02138016400c2006b013a80dd419a60895005c832dc181e081b0409803ac061900b983ed842640c3606090636832e403c60d83069383a441af603cf06808233a00ef03390410843ec238e0069003c83c041e1a001708978349c026a00ad014580a1c197201670036831b402f20087002c801841662006b00f1809d406ea0cd3044a81df41b060077040d8204c1032082b041680c34213200b907ae8072c038e015d065b830bc022a08cf0121809040362019300cb83334173e0357005d820c4106a008501d08393c072608e9067b8109c0fc60c9c805dc0994196e0f0d06c181ecc0fce07df04e08277c137209ab04db826c4139609b504e882724165a093f0638840fc0e26093906628270c19ee0715005d81d4c03820258805cc0ce4002e0821003b8204c061a081b087d8471c00d20079078083c34225e0d27009a802b405160287065c8059c00da0c6d00bc8021c00b200610598801ac04ea03750669803ac196e03b9005c403ae197204e101ad8057417a2024705d6402e6104208950416842640f6607df04ef826ac1362100703f3820ac1026081b065c8078c1b060d270748835d41b260ad70467831c403f20245011f824e419160fc5067b80d5c199a076f072182e7a00ef03390410843ec238e0069003c83c041e1a001708978349c026a00ad014580a1c197201670036831b402f20087002c801841662006b00f1809d406ea0cd3044a8360c06ce0c0f065b802e41eba01cb00e3830bc022a08cf0120801dc0cb20e950042c32b40f320d2a803bc08e41b060c2f07868078c0efa07b303f381f940fbe07d9080382704213209b904ef826dc135609cb04d882744136a00bd05968272418e2093f059481c4c19ee09c303b781d4c0e2a0a15004282b34166601d50595801ec00ee072504ec402e6238e03390410843ec00d20079078083c34002e112f0693804d4015a028b0143832e402ce006d0636805e4010e006b0607832dc06ce0059003082cc403c6027501ba8334c112a0d8301dc83c2c1d2207b3068b8364c072e0ad7008e81f9c0fca07df03ec81f5418e201f9018184264127202f901a38277c19ee0e8f04d58333413620d7504678090c047e01b10749803fa010f00eb0065401b600d20f0108e383c34197201e308978349c02ce027500568334c050e028b009a8208406720017044a81df41b060079087d801b40fd607e903f081f6c0c12061b0077801ac16620061002c8426413be09ab04d8837e40e2a0087040d8204c061a012107ae8072c038e015d065b835ec022a09c104dc826dc139609d1005c8233c04720b2d06388436c127202f903b7802ec0ea6007b00e0c285403aa013f804282b3201730cb7030d8182419720167013a804d402f2017b00cd832b41ac203a10666804fc21b60c7100fb802e4165e0256809fc1dbc0176001500eb8095404b60265001481d9c0465012183f081f6c01de0061084c8334c00b209df04d5826c41bf2071500338208406720b3100358186c0f8e060903e0832e403c60d2700b3809d4050e028b009a80484196e04e101ad82cd402ba0af305e881dcc0f26034b011383bcc19ee0e1500ee832b4108a084f00e9839f419990121865c8078c1a4e0167013a81df41b060d7b0090805ec02fe0cad01c580db401fa021d011f82b5c0267023300f88047e03e60b328043c1f840fb60061084c8334c00b209df04d5826c400ce0821019c82cc400d6100504d4826bc0c36060903f481fac1e1a0cb900f18349c02ce0275009a81df41b060ac701b38303c196e0d7b008f8072c038e008703b5821dc08ee046b085a832b40486017b07694021e0fd20d83030d81fac04ea0f0d00f1832dc022a09c104dc826dc139609d1019c8439c1bf2071503e2818240f86077d0410832240ea2030300438233c04860265011d82cb403620c7100c88436c1a2e0753059b8285405420085004482b34040a011180ea80962010f0d8304e0826e4136e09cb04e8832dc03c6027503be805e402f6019b065683584022203a102388412403ee01f9066683f2418e201d703a980cd404aa008705094047e0c12061b06c18334c104203390607832dc1af610e703e381f140f8207c3065c80a2c0242017b0656821dc19120303008f40486197201e3013a8233c048e02ca808fc32dc1a4e0167013a805e402f6017f00cd832b41ac2038b01d0811c406da0ccd07e4803f403ae00fb812f8095201df100504d4826bc0c3607c703ed81fa40f8207eb065c8078c1a4e0167013a80a1c0516013503be8360c1042033900758441401960cad00b9805f402fe0877084c80e2c071a011f081a80dac074207150666842f41dd60d1706c780fb402460cb7027080d6c17220f5d00e58071c03be0e5105228120c056a0cf702288117c18e2076f069a8005413a6007f03aa825d201d7087504178446c01f5006d805680dd419a6028b08978471c1a4e0135041080ce4002e0895003c801a421f60f010036801ac16620061002c8019c01de081b040c803aa01df0f0d065c8078c1a4e0167013a8360c06ce0c0f065b803bc039601c7061780454024208510099804f610960859024e820dc10620179019e403be196e0f0d065c8078c1a4e0167013a84314044a0263010b80874048e0ecb05e780b04195a0831042582164106a03b90768812741a2e03ed04788437c0576017f071a8316a01d7006d00338016400c20821087d80ce41662006b003483c04238e0f0d065c8078c225e0d2700b3809d4015a0375066980a2c026a0017044a8360c00f200ef0409820ac105a030d084c803ac1eba01cb00e380574196e0c2f009e81ecc027e07df06bc40576104204e1059a83944064d013f86c1826d41392093f038981ecc189603ed068b81f9c1e020f0d065c8078c04ea077d065b835d4032201f5008a80484138209c304dc804fc0e29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x87003582cc400c20059003b81fac0f8607db030481f1c0c360427084c802e41eba00eb040d8204c061a015d065b835ec119e0243011f809040362008500c98065c03220ccd068b80e841962039d006d80dcc020900eb83ed831b402f207eb02138186c0f8e060903e08349c026a0d8304108303c196e0d7b04678090c048201b100428064c10ee) (ReplayFast.packedGroup 0 0xdb10fb065c809d402ce01e30036831b402f2))))
def a9 : List (Nat × Nat) := [(54,0x7c03a01c00c806082e01600a9051028013209004302100fa06102801240840350140088022008), (66,0xa6033010c08403e8154092011), (93,0xec07203701a80d006683281900c204602100aa049), (125,0xa483f810007f03d01b80bc03e), (136,0x17e07f02000fe07a03b01ac07c02f), (143,0x1c0c0fe07d03c81dc0e406d), (153,0x1c0c2f80fc04001fc0fa07a03c81dc0e803c), (158,0x1f80f806a830c16809903e81d00c205d), (159,0x1c0c0d406603200ec06a033), (174,0xff07883b01d00c1054829c14009904302100e0040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d7030e819ac0d6a001d061981c841e2a03010747806c4068606cf00cb8234a020b0821036b805e41e260367046c818740cd606b5040280c3c0e3207a5088283c141c4201a9005e81b340ec206a303e480a541ece02f9000d83c540cf500ef8368805e40f5207a703d281eac0dae00770098804ac194606cf03e68207c01d60ffd055c82b3a01d707b701b78394c159100b3836b83c040d221139005a802cc1496067a805ec078c0efa01830782806a40ec2076700da80894195e10d10619402b60f5207a703d281eac050a06d7003b8078c0efa029d05b381b3402f6079905868369c03ea0087852981b4a00ef11350641401b60dae028503d581e940f4e07a9041080ce409c60a63048c80da40ee206d10063844d422710017803c801a4238e112f087d8208406720f01069383c34002e0895003b801b41cea0e8101858245412ae0f2f055580a4407460813032b832b4026e0ccd01b4805ec09c204e30272832dc1972019300b38048200ef0017003c801a4238e10fb041080ce404f60279013483b94196e081b0409805740619006d803b843ec00da04e500568334c050e028b08978471c1a4e0135041080ce4002e0895003483c041e1a077d003c803ac10360813040c820ac105a030d004381fac0c1207c7030d802f418da017900f583ce4112201830213801ac00c2005900338426401de0cb700ae805a4175a08450427821a4047e0241046281264097a008501c580734197d00ef83f08277c135609b100bc8186c0f8e060903e181fac026a0d8306bd806b4119e0d1701218090407e208c7004280b6403260197015a83334173e03a10242832c4073a046102de82f2a017b061b03e381f0c06720821069383c3401d6082d041582064101e081b0272804d407ea00ef0082801ac00c20af3084c802f4196e0c1d00ae805a406a60cf703c982114109e04570434821ac097601cd008a833341cfa039b06568325c02f60121874682f3a022b077306ec82e82017b07e1002c8277c135609b1019c8208409ca0af3003583c3407ea0aad030d818240fd60d8306bd80454138209b904db8272c13a200bd026c805740bfe04ba805ec208409ca0af3078682ab40c36060903f0802f419ee0121017880c64097204910245840e2017b00bd03b780c6c0ea60f9308d880be400f6025d011c809540247019b0467404861e1a077d0410833dc21b6031906388120c165a011d83c9808ca020b03f5055684014135209af030d81f1c0c1207eb0693804d40efa0d8300908060c199a095d00bd805fc195a038b01b680dac217a0eeb068b8363c020a0123065b8128c1832048b01e0829241a520483064b80734229201aa8082c12e409760acb0245821a420720ebd042e403be07ea061b03048139402ce015b060f8047409760d1702488122c15e60869019782b2c10ba0e15022a840e2010f0339000b8208421f611c70034801e4225e0d27078083c34112a00ad014580a1c00da007700758204c061a082d041582064103604e50669804d4010e010500358018400b2006705798426401de0c6d00f5806ec1062065904288215410960169065b807040ee6079305d6809140486023f01208231c010a019100e38345c07e20fb280e3c31b41a4e01dd05e1807441a6e0f7480e0c2e7c09060aa50267406ee1e1a0c6d00f5805e409ca0d27009a8360c067207b303f381f7c1896042704ef80fc413560d1704d8806b4196e015d00b482eb4108a084f04348090c048208c5024c82b64010a04bd0666817c4117901ad80c8835d402d70c2500d8403be05160287019c8208401d6081b040c820b4010e04e5009a81df407ea0c4b03d983e3c10aa102700b4832dc01de016b025c812ec0796032f07c4839e40f32031904968120c048205eb0042405ae0bee0b9f0241817d4099d0169860e82cd41cf100ef881380fd409ca077d041080ce402d204b9025d80cbc09b20c71073c8080401860317018c8120c0f26092d01218099401de01b080b4c409c09ca082100b5806c404860b1700b481e4c02b9016b8419820dc07ea019700c88316c1a5202bb025b8365a02d31027042a82f3c162e0cad07c481e4c08120b9f024182a0c19b10105887d8471c00d2007908978349c1e020f0d000b8208406720895005680a2c050e006d003b803ac1036081904168204c061a0087009a81df4020a10fb08e3801a400f2112f069383c041e1a0017041080ce4112a00ad014580a1c00da007700758206c1032082d040980c34010e082b0272804d40efa03f505568060c02f2017b00bf8409c195a07b303f381f7c0fa207d5086a82f8406da036b0245839f4199a095d085e84104096e026c8043c13940efa0821019c805ac02ce016900b08056c183e04bb0625831b41a2e086903d982b2c094e04a90813836a4196e0087057980c5c1506034d018c8120c0f26092d013282cec199a042d04754021e02d6033900b38056c1a2e0acb065b81394097604a70434805a4189607b306d4812a402c20c6d060f804d40efa08210043823b4062e034d018c8120c0f26092d012180994035a00ef859d837d201d704e5009a81df4158e036301b4803ac023a00ef0666804140243077d01fa82ab40306017b0656821dc2435011d80b58058403920c6c8075c139406c60ac7009a81df4010e00eb0082c31b402f201eb00c1403ae0efa04e5056380d8c06d200ef066680fd4155a018300bd805fc01d500ef806381dc411460cb7079180d2c18e20cf7004d82d4a01d70cad043b82e7c074205a104bc802e6189607b28043c1dc40efa016b00b3805a402c2015b060f8312c09760c6d068b81ecc159604a7065b831c41e9600d5011e82dcc16960cad039881d9c10ee10270496401de00da00ad0145844bc238e0d27009a8005c00d20f01078681df400f210fb041080ce410ea082f078d8446c16620a630772847fc0ee20c6d079c822e406ba01bb065b82f541e4610c68036c02b419a602870145844bc238e0d27009a8208406720017044a83c041e1a0d83003c801b400d1) (ReplayFast.packedGroup 2 0x82503c2821cc0cf6076f000e8007c052a07f903f683e4c170202f90116801f401d302390467400760cf6076f0368805e40dae01e303be818740cd606b5038c81e940f52001d009081b3421fa0799039782f3c01d20b0d011b807c403e60c730014404860ede06d100bc80e4c071e0427039782f3c0fc60237065a800a2003b067b03b78019c11b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xad0368805e40f5207a703d281eac0dae007700f181ad4139a066b0270811b408f200ef078980d9c11b201050030801641936029703db81ed42132081f03ab83bd40622) (ReplayFast.packedGroup 0 0x1d82278112c1e02069108e38111c050a0821040280c3c00da))))
def a10 : List (Nat × Nat) := [(11,0x3801820a904c82100c2028), (14,0x8083c41d80e907003201820bc05c02a414009904282000fe07d0308120050011), (59,0xc806102e01440a004c824811408803c81840b2048), (67,0xc805c02801320940440158090018), (86,0x7e03e01aa0c805c02a414009904282000fe07d0340184090035), (89,0x1f00c805802a414809904402000fe07d03401840b004802080c0050011), (92,0x1b00c205c02881400990450218108018), (94,0x1f80f8070024011008003e81e40d006102e01600a004802100d40500220100044014004), (116,0x4bc1f808003e81e80e805c), (117,0x3e01c00d4066832018a0b8050026411008504001f40f206803081600aa035), (138,0x57024010007103601a00a004f01f00bc022008), (142,0xbe03f010007d03d01d00e203c), (145,0x17c07e02000fa07a03a01840be021), (180,0x7f83e41e20e606082e014e0a004c8218108040), (181,0x3f01c008003e81e80e806102f01700b0050), (224,0x8003f81e20ec07503a01cc0bf058029c0fe070)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1350416820ac0ed2082101878441400c20c9b014f804c20257033908978471c00d20079000b80a14100a10fb07a88113c0896001d040c820bc003e00ad00f181ea40f4e07a503d5803bc026a082d041581da410360821018783c0402560061002c8326c053e07b70098802cc157606df0336830ac0c420c4304ea82d6c1d220ad706c981a94147a02f9033e81dbc001a016100d88090c1e2a016d81258233a02c3025101278092401d200748098c078c026a0805014281e940f4e07a900bd81e64227e0bcf05868189419fe0243011c808fc03ee0c4300d881aa413aa0b5b01288093c147a02f9007f81a040e4e076f003a404ae03c607a903d381e940f5600ef009a820bc105a0769038c844140166008b80d483c14036a01b900de8070c044a024303b081d940ece078f03ca8250421a20ad704678411c159201f100f9808ac045a0be3014f81c541422008b084c81d2c175600bd839b830f201670819040d805e4221e017300be805fc1e520389010e81edc21a20ac88056c078c0f5207a703d281eac01de0135014e82c84152a10fd061581884188609d505ad82e1c1722021d00538314c14a606e0800fc0074105e0819040d8005c050a0821019c82014061e10fb07a88112c088e044f03d581e940f4e07a9003c801a4238e112f078081a440dae0077000f81b6c09c20cfd005681b4402f20f13059a83eb4163100ad859082a5421fa06cc800fc01a421f6001707a88112c225e06d7078081a4403c6033903d481e9c0f4a07ab0142801e400ee061d033581ad4003a082f041681da41042080501878113c0e3200ad0368805e4016606cd000f80ea4074e03a1005e81b3c00c2005900c9806c4044a0243056b82b4c19ba08ce8082c1e54185d00b3836b83c040d2201e3030e819ac0d6a0799009882f3c220a0b0d0121808e400c201f70765806c40d4602510127828f405f2067b03b7801d400f6075306184007e0da207a903d381e940f5606d7003b81b3401d60f74800ec005c050a0821019c82014061e10fb07a88112c089e07ab03d281e9c0f52007900348471c225e0f01000e804d401de001f05df81a740c5a0c4304ea802cc053a002105b381c3c0dca04e100bd81e64158e10f105ac83a22016707a507e881ea40f4e07ab0077804d40df2017900f5805dc1d4207cd043b8207c01660ac701b183a240afe00b68059c21dc0f9a07a903d381e940f5600ef0271811e4016e006b064d80d9c0f6e00b2805bc07ac02f2013500d4806d4037a024305698398c004f07670823400860f4a0fd103d481e9c0f5602850077804d4100a029d05b381b9402f6104d0529800840e01001f800e8005c050a0821019c82014061e10fb07a88111c00f2006908e3844bc1e02001f001381a8409c20369052080d2c15fd0027819c81ea40f4e07a503d580a14089600ef009a8113c100a082100f1802bc09c204e3023c811cc18920c47031a8310c13aa0027037e805e40afa017707fe81ba40f9a0aba8013c18d40f4a07a706238310c13aa0285041080ce4053a010500358019c06ce0b7d052982f4c008e0704800fc0ce400f2001703d481e9c0f4a07ab0142843ec1ea2044b000e803bc1042080501878113c00d211c7089783c04003e0b1103098310c13aa0b5b001181a5c004e006b064d82b1c06ce029f03db81ed408f2047306798207c0d2600b3877a802ae10e6038e8013c3c0421f6112f08e3801a400f2001707a880a1410420339040280c3c003a001f0227804d4089607a903d381e940f5600ef030982c44188609d5001181a5c1e16069900bc844441d120dc107a6806a41b3207c9007281a4c044a068b043b80e9c071e020f015a828f4103e087300fc839ba004707a5030981e9c16220c4305ad804d4100a0285014e82d9c0d26017b08268294c0d32002180c8836ec1629001f819c81ea40f4e07a503d580a14089600ef02238113c100a08210055804ac015e04e10236811e408e6002700358019c19360367014b80a7c0f6e07b5040f81d5c06220ef50412821cc0166002100b08008c003e029505e381fe40fda0f93019680d1c05f202d501ff810b402da0681089f802da02db01350747801f4073e010b01b9803fa02c30135041080ce402c20f0b089f80e3c185606210370819f418860a43056f80c041d1e0343036e81fb4193a0e6680b0c0ce41e820f25034081fb4065a0347017c80b541d1e03ff073081baa0043076f001081a0419e600b781c7819f20167017b00b0402be016603628013c0ce40f5207a703d281eac050a044b0077804d4089e080504108138408f20473001381f24052a081f000d80c4c015e0771089c83c4c016a01790340402be10420805040f81d5c06261105014281e940672036700b081fe41dea08250782806a410e60f9303b0806dc068e02f9078a82bb40d0200eb01c74009e0f5207a703d281eac01de0135038c8009c0ee200a5089c83c4c17a200b7005780844043a0df7045d4009e026a07a903d381e940f5600ef08828078c0efa071901b3805841e0a01a900c183a240ec2076700da806dc038602250121800241772002704a082b5c119e0ac9040f807c403e6022b01168092c052e029f01888458414220c5080b0c0d9c0f4a07a90887805fc0f9a0f6701c68207c02b708730707404ae23160b3108ce82b220157077d009a80a140f4a07a7041080ce4053a00ab05b3804ac02da010502c08303a0257006b003380d9c16fa0a53019682f4c20ca0ee30090c091c179d0105814280a7416ce01e303d481e9c0f4a07ab0077804d4100a016d088281f2418560621081d82a5418860a5305ad83a6a01df016700b08451c0df1001d887d8005c1ea2044b022780a140f5607a503d381ea400f2006908978208406720f01034881b5c00ee001d036d81384181e00b381b481dc4018e1138800ec0ce4225e001703d481e9c0f4a07ab0142843ec1ea2044b036b801e400ee044f0402801a41042006d01b1811cc0039006d83b8802ca003b0069089780ce400f20017087d800741ea1) (ReplayFast.packedGroup 2 0x82d084c805e4221e017300bf83d1c07420f29079281a0412f606eb008580be4068e076f05a64022e03c607a903d381e940f5600ef009a820bc105a0769038c8022c02f2110f00b9805f402fe03a1079481bac037a113c8098c0ce4225e11c70034801e4002e02850402843ec1ea2044f0225800741032082f000f802b40f5207a703d281eac01de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x80508e3844bc10420a3d01a483f3c1b7a06a700018064c03570dbb007f4066e03c6009d00fb828cc0eca0b0c80cbc1b7c1e8e03a1079281a040dd602f901a383a3a0323) (ReplayFast.packedGroup 0 0x1ad800b81ea40f4e07a503d580a1421f60f5102258007c01de0135000e820b4089e))))
def a11 : List (Nat × Nat) := [(14,0xe006082f01520990400184050011), (15,0xe006082a41320800308120050011), (16,0x1f00e006a83201700a9050026410a08003f81f40f00680308124022007), (17,0x3801aa0c805c02d01520a004c821410007f03e81a00c205802480d0022007), (19,0xa4044019006d03401600a00490180080022007), (54,0xf806402c01520a404c822010007f03e81a00c20580240104050011), (69,0xf807883801a80d1064030417a0b805a028013208804282000fe07d03c81a00c204c02480d4040011), (85,0x7603ac1a00cd06202ac11804c), (86,0xfc07c03541900b8052028013208c044021810a08003f81f40f2068030812406a011), (87,0x4001f00c105e02e01600a004001f40f2068030816006a011), (89,0x3e01c00d406803201820bd05c028013208804282000fa07903401840ba058028013006a011), (91,0x1f80e006402000fa06803081600aa04901a8080022007), (94,0x7203501980c8042011007c00c004), (119,0x7c03081700a2050026412408a04401840b2049), (130,0xfe07d03d81b40cc042011007803800a), (144,0x5e41f807d03c818409a035), (149,0x7003401820a904c82000fe07903080d4050011), (152,0x70030415209904001fc0f206102680d4050011), (173,0x1960bf05702ac14408a), (176,0xfc05702000fe07d03b81d00be05c01800bc04c00e), (182,0x17c07e02000fe07d03b81d00b803f), (200,0x1f00f107303501a20c806082fc17a0a9053821810a08003f81f40d006102e81600a004c01a8078038011), (203,0x5a707c03c41cc0e006a03441820bf054829c13808604001fc0d006102e01600a805002600d403c011), (205,0x1f80f805a02000fe07d03c81a00b805801e00dc06a014), (213,0x70032010006803081780b8058028012408c008), (214,0x7003381820bf05c02bc1520a004c82000fe06102e00d8050011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11c700348111c1042080501878007c003a044f038c844bc1e020059034682c440cc60613031d8310c0f920aab058e80a4c074609d50349811e40d2a001900bd8064c178e01ab00d880da416320baf00de8090c105e0daf05f98033e152a0696802cc0ce400f2001703d481e9c0f4a07ab0142843ec1ea2044b0010803bc238e0069022382084100a030f000f800740892044f089783c0402e600cf00dc82064105a01bb00e38070c0c860c2b031082c74052603a30621811e40dba019306e8806c4178e0225002c4070e050a01c7040c8078c0f5607a503d381ea415561097031b818fc0c8e0b71007581c5416ea0f75014f80e840c8a019300d88070c044a024300a482b5c162e079d008f4071e02f2116d0887406ee0f5207a703d281eac01de0b21054a8190c18560621058e80a4c07460c43023c81b7413aa0dd105c382f1c043a0059802c82c620373006903be80ce400f2001703d481e9c0f4a07ab0142843ec1ea2044b0010803bc238e0447041082014061e001f000e8113c225e0f0100bb81f3410ee0aab05908207c0c8e075700bc803ac1ffa0b75055d80a7c08f203a100d680d8c06d20645031e83c5c014a00c7018880be40eda01d705e8806d6042a007a80bbc1e940f4e06430615818840f920b1d014980e8c1886047902bb81b72019f01e3019c81ea40f4e07a503d580a1401de001f04028208410ea04e304178462c14c605bb01b480294018e04d1009582f4415920f43011280854048e029f03da84674145a0f63040f8033c0f96076503ac80c440dbe110f059c819f400f6024d0463405ce00d201e303be80ce400f2001703d481e9c0f4a07ab0142843ec1ea2044b0010803bc238e0447041082014061e001f000e8113c225e017b03cc80df402ee0819041782f3c161a0243011f8090403ea01b100c9806a41592029f089f805cc0c8d01a9838c80a7416420a950529824c4184e067106d7405de067210fb0034801e402f6001707a88112c238e0447014282084100a030f000f81ea40f4e07a503d58008401de044f03cc80df403c6001d022481c64225e0f0100bb82f3c048e023f05e88029406ce0e9f031b8180c202a063f06d782df4032300db0323405de06720821000f81ea40f4e07a503d580a1401de00b300bd81e6406fa01e303be8201409c60a6301b4802940b960063002d8134417a20225010b8087c0442024700d88286412620b3900c9834fc136609ad04f0804ac15920f43014f8276c17fa109700b9c1bac07460b1c8095c1e9c053a0b7d052983f620167017b0882806a414c60225002cc029417a10021819c843ec238e0069003c8005c1ea20447022580a141042080501878007c003a044f03d581e940f4e07a9089783c040d220641003b8288c1b4a0aab036780ec40d9a019300bd806c4044a024305e882994179d001f83d581e940f4e07a90274809d404f60269077282efc0c5a0b190387820b410f9001d800b80a1410420339040280c3c21f60f5102258111c089e07ab03d281e9c0f52007900348471c225e0f01000e8206c1032082d04178007c026a00ef002c82efc0d3a062d0621827540042070f02708402415e600b7037c82c84152a06e50056c1e6421e1002183d283f440f5207a703d580a1401de0135001081be402f201eb0750802dc02ee01ab064d81bbc0f6e006181d082aea00b30339003c8005c0f5207a703d281eac050a10fb07a88112c003e00ef009a80074105e082d040c81da410360821040280c3c088e044f00348471c225e0f01002c801841622061303508310c09c20b5b04ea8402415e600b3088881a5c02f200ad06e08060c0d2600e501d382aea01670135059082a54194e06928030c016406720079000b81ea40f4e07a503d580a1421f60f5102258007c01de0135000e820bc105a081903b48206c1042080501878111c089e006908e3844bc1e0201e30095806440166006b00308326c053e07b700b9806b4036a0c49037481acc03360abb01d080e9c147a02f9023c81bcc0d120af300788003c0ede0347007f8042c021201b786eb801f2036b006b041080ce409c201970579406b603c6009d06c9828cc02ff024703b282c5a02e7017900b9805fc0dfa0f29059a808741b2606a88059c0ce4050a082f040c820b40256019100f181ea40f4e07a503d5803bc026a00b30789806a41e0a01b500de808940ec2076706c98411c033604e100cb82c62033707a503d38311c0c6a0c6080cbc2cd41fad00b383d481e9c0f4a07ab0077804d4105a082b00bc8443c02e6017d00bf802cc0c4a0cff079480e84074e0c43008481bac16b604c104ea4064603c607a903d381e940f5600ef009a805ec179e110507898091c19360d930098c0a7c227e06fd059a81aa2025701e3019c81ea40f4e07a503d580a1401de0135040282c84152a10fd0374830ac0c4204e106218275416b61009080d82e4200b30339003c8005c0f5207a703d281eac050a10fb07a88112c003e00ef009a80074105e082d0227801a4238e112f0780801641622061306218275416b60023034b805e403560695005681a4c07420f7503db8039419360dc08056c3d3401170cf3014f8326a00b30339003c8005c0f5207a703d281eac050a10fb07a88112c003e00ef009a80074105e082d040c81da41042080501878111c089e006908e3844bc1e0201e30056804ac08f2013100458018400b20c9b057984264053e019100cb8066c035a03a10336830ac0c4206a5062182754147a02f901a382d6c0cfa0e9103b78003403760ad680d6c3c0400d210fb000b83d44089e044b000e81da4105e0339003c81ea40f4e07a503d580a14003e00ef08978471c100a08190056804ac0262008b064d80a7c088e08210187804d400c20059023c82bcc0322019b041684264032e01e30415806b41ef202f901a180d1c036e0c4300dc82d6c13aa0717074882b5c0356067f03b78003403770161078a806c2035701930078806aa0373061107478188a036f11bb074781aec189901ad819c801e40359) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2df056880f1415910021819c843ec238e0069003c8005c1ea20447022580a141042080501878007c003a044f03d581e940f4e07a9089783c04004200ef002c804b4024e0e9d009b81f3410ee0aab0590818ec0c8e064500e3803ac1ffa0abb01c78138c105e037b07fa4016606720079000b81ea40f4e07a503d580a1421f60f5102258008401de) (ReplayFast.packedGroup 1 0xb3044b014282084100a030f000f80074089e07ab03d281e9c0f52112f0320801dc0f920da50555811f40d9a017b03cc80df4157e0739041683ff4052e))))
def a12 : List (Nat × Nat) := [(14,0x7003041520990400184050011), (15,0xf807883981820b8054829c14008604282040fa061), (16,0x70030415209903f81e40c2028), (44,0xf107483981c00c105c02a414009904302140fa079030812006a028), (48,0x7e03c41d80e006a033c19a0c404e02300b804c), (69,0x3e01c00d406402e013208804281f40f206803081600aa04d0248084022008), (86,0x38019808003e81840b00500268110040011), (89,0xf807883801820b8058028010007d03c81a00c2058028013406a020), (103,0xb40520264118088042815008a034), (149,0x1fa0d506082fc1700a7050026411008604281f4082018), (152,0x3f01e20d4060828013209504282000fc07d03c81700b004d024810006c035), (187,0x1e20e906603041780b8058029c1400880430214098010), (191,0xbc83f010007d03c817006a025), (200,0x1a8090026812408a010), (203,0xff07883981840c105f82a414e0a205002701320920450218080036), (205,0xfe04302140fc006), (212,0x29814806a83201700a4050026411808804281f40d806803081600ac05002480a0030010), (213,0xe006402000fe06803081700b00500278124010007), (214,0xfc07c02d010007d03c81a00b805801e00dc06a014), (218,0xbc82b80dc03e01800bc054026), (219,0x12e08802b812005002480f806002f013004401c007), (221,0xf807883a41aa0c806082e01600a7052028013208c044021810a07d03c81a00c2050026012406a010), (227,0x78835014008803e81840ba010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62b032e82eec188609d502238113c0cea06c3019c83ff416ea029f002c8061c0166036301b4802941ec6082507ce81d94164e0c288059c21dc09c60479055d4016610ee081f01c480e2c08f2087307fa40066002e062b0314844bc0daa065d08e3831bc17760c4305ad8004c21f60f51022581c1c089e0285078081a6c0cea06c3003480ce4025e0019037b8058c19e60ced02be80a7c18f900198009801a41e020017034d843ec238e0c6f07a88112c0e0e01e30314818ac0cba0bbb062182754050a0821019c82014061e0447022781df40cea06c3089781b542286005900538027400320b7d035682064147a0a95072e401660cea065d031581b0c0e0e06d508a180a74025e072f031482eec18860b5b034d82e44040e0a950108808740f920df7007f83bec01ea075f037f83c6414650019805380274014a0fa105be4004e0ace006907808005c0d3610fb08e3831bc1ea2044b03838078c0aba062903158197417760c4304ea81584089e0555014282084067208050187813cc088e112f036a814b40aa6051d028b8143405d602e7017180b94156e0505027c82d6c00320533037181f3410ee0b2102a181bdc116e016302a3801640272013b0094846cc0ab6053b029b81bb40aca070b06408004c1056035f041780d8406aa07ed02408158c0a46052101bc82e9c08c20aa5029880e3c071a0551028881a0c0aae07b701b78061c10720adf064e813f40a4a0e5b005a839740a7e0509027b80e740a060ad706c98314c0a0200f900fc814640a8a05290049c157c09d50013800b843ec225e0ab7002c846cc0e1606d5009481bb4027611c7063783d4408960707000c81b8c050a080503e682c840dee0163043b818ac0c52065d05dd8310c16b602e5017180b9c05d60069078081a6c03c609d5041080ce4061e044902238113c0cea081f00098024c1576036f005a8081c016600a5023682b0406c900b580f180844043a0247008082c5c1cc6072705af402ce002e10fb089782adc00b211b3038581b54025206ed009d8471c18de0f51022581c1c003206e30142820140f9a0b21037b8058c10ee02e5017180b9c00d20f01034d8078c089e067503158197410420339056b8364c18a601f9035681bfc147a02b50341828c41cde0c9d05a3839aa012706e3043b81f34103e06f7034d81c1c03c6077d033a81b0c0c56065d0271828b41b9a07cb04048305c0d0607710052802d400f30bfb04aa4004e0eae06d5022581c1c0dc60c6f0142820140f9a0b21037b8058c10ee062b03148197417760c4305ad8078c13aa04470227827140ce606c1033a81b0c02ea018700c280e24071a109903db80dbc06f2037b072d81fb415ba073d040483964213a068306f680b5c0026076f056f8397c1cde04ad01ff40166225e0017036a843ec238e0c6f07a88112c0e0e0019037180a14100a07cd059081bdc02c608770315818a40cba0bbb062182adc16b602e70175801a41e02069b00f182754089e06750361820841ad60ad706c981ab4147a0cc5034181dbc231e0c9500a68042406de00ff05ba803c401f200f5015c80b24053e06ed037f80e84117a03e701c78061c06f6014901de82b72003300170315818a4225e06d5032e8471c18de0bbb062182adc16b602e70175801a41e02069b087d83d440896070700f182754050a0821019c82014061e044f0097800641ad6094706c981ab4147a068303b78463c18160109037b803fc053a0d0e800cc2adc0daa012f03cc818ac0c52065d063782eec18860b5b017280b8c05ce02eb04ea8112c0e0e044902238113c100a0285034d819d40d860821019c805c402de016300af81bdc0dfe029d068682d9c16f606ad06f680adc00e60019040c820ac06be082f01aa82a540fda0ee700c58373c22620021087581c2c18fe08f88010c0844043a0e1c800cc1c1c0d5a009d055b81b54025e062b03148197418de0bbb062182d6c05ce02eb00f1827540cea06c3076b81c2c110601f7076f808640126034d0457811b41db1001780348471c225e10fb041080ce41e020079000b81ea40f4e07a503d583d44050a080502278111c0896030f000f8007400420bbf034e81b5c0c5a064d0621803bc0f920aab058e80a4c074609d5037283a7408f206ef000c805ec0f320bc701b482c64105e005907d381be200b307a903d381e940f5606d7007780a74152a0dc305c38294c037a08c3038040086067210fb08e3801a400f2001707a88111c08960285041082014061e001f000e8113c0f5607a503d381ea4225e0f01001080164162206130348818ec0d420c43007781f2415560b1d014980e8c09c209d5074e81a4c0d2a001900bd81e64178e0369058c83cec0ed2005b088881a5c046200db06924016e0d22029d054a8370c170e0a5300de8230c0d310059801080ce421f611c70034801e4002e0f5102238112c050a0821040280c3c003e001d022781eac0f4a07a703d4844bc1e02005900778016c025a0e9d003181f341642082f00754016e06720079000b81ea40f4e07a503d580a1421f60f5102258016401de006900f180084238e0447041082014061e001f000e81124089e112f07808016c00c608190416820bc037601c7007581ba41856062106b38138418860b7504ea80a7c201200b3058c403ae050a01c700f181df40f5607a503d381ea406720aab03238194401d60b75014f806b40c7a0b350059c02941ec6017f05e84018e088e028503d4820840672017705558194409c21018802dc1ea40f4e07a503d5803bc03c6077d0780805ec0f32037d002d82064105e0bcf05868090c048e023f0120806c417a20d9300528018c02620ac88031c2a540352015300834016e02f607a903d381e940f5600ef03cc80df4016601e300958029400c6005b05e880894042e02210123806c4179e0b39043a8138c024e022f03c082b24053e07b505fe822741fea062503bc81e7c0f0a0dc48095c303c1d3e06508093c138c14c6012b01b440166067210fb08e3801a400f2001707a88111c00b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d5022581c1c0dc60c6f0142820140f9a0b21037b8058c0c560629032e82eec18860b5b034d8078c13aa044f03be819cc0d820339005981edc06de057d056483a64236600a704a3800c41cb6005d002a81c2c1466021d012381d940e9e010106bf82322016708210637820140dc607cd043b8207c08960707014282c840dee0163034d8078c0c52) (ReplayFast.packedGroup 0 0x59c0d1c0d060d59048581c2a00bb))))
def a13 : List (Nat × Nat) := [(9,0x3801820a90508264100028), (11,0x1c00c105482640c2028), (12,0x7003041520990400134050011), (16,0x5e419009003401400920440100044010007), (44,0x3c41d20dc06683101820bc05c02c014e0a4050023011404c), (45,0xe006a83201700b4052028013208c044021410006803081700b00500278104068007), (46,0xf107483801900c105e02d01520a7050026410c08003e8180098011), (49,0xf107483041780a9053828013208604281f8098010), (60,0xf804001f40f206802a812408203e01e00e0060020), (73,0x8003fc1fc0fd07e03e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c806383100f6), (89,0x25c0fe07003201820bf05b82b810c068030015409e0490130044010007), (147,0x3f41e20d506082f01700b0053828013208804302140fa018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44b02278006402ce0f010053804ac128e107301088091c0ebe076503b181d34179e037d064380684033e017d01d282f241c8d012b84108004c05d210fb019c8139c0b3a0363040c82414103610cd03d881eb407e60cb302278005c1f1a068708c4818c41ab6064f06a381dbc0e9a013507128310c1eca115b0059c16a400d7040f0491401a621f6044b02248113c0672001301748005c10420f8d000c8059c09ce0f01040b8204c102a07510034801ac01660f0d00578042e11c20e808059c0ba409ce036302ce82acc0f5a07b1005982c440c26069706218275c0216010d8550818ea021702e901b1804d4158e057903b883302016707b103d680ba409ce036303bd844440bbe059d05598059c014a00af07b182f4415420585010b8091c0c8e02d305a182f3c118a043d021c80e24190d006b817480ce409ce0821040980d8c0ea2044b02278059c00d60f0d063b802cc18d9006b817480ce409ce0821040980d8c0b3a0ab3022581eb400d60b11030981a7c0d2e0c4307f78275c0872041d07be80b4a00d707b103d680ba4067204e704108204c06c6059d055981d44102a081702258113c02ce006b05508191c0c9e00b3880f810e41fdd006b817480ce409ce082101b18029411ba07b101b48031c0b3a044b02248111c089e0167009a82b1c0af2077100698086c01aa0ad701038417c161605d906a3813141b360439020e8389c12c20ff70833401a6002602e9019c843ec09ce0821040980d8c0b3a0751040b8112c089e001900b383c0407e602d30150801ac00d20f0d063b83d8c00db0411084f401ae002602e9019c843ec09ce0821040980d8c0b3a03f3016980a840ea2044b02278006402ce0f01003583c34014a10728035c004c05d20339087d8139c1042081301b18167416fa03f3040a8112c089e001900b383c04153602b103dc82414214e105b009a802bc0ee20b11034581a6420be00a10108829a200d310fb00098139c067202e904108204c06d2036302ce82df40fea0965006381124088e0017000c8059c1e02115d08ac845f40af208dd00528001c22a90019887d8004c09ce02e9041080ce41e020c4507c68005c0d22065b030f81adc11ba0077000c81e8c1ea2080502278111c0896030f003481b4403ce0919036c801ac103608190415820b4016606cd01d28042c163205d702ce80294040e0abd087d8004c09ce0339017482c64104205d7024081754188a030f02dc8005c15e60579003681b6c08b60a91067e81b3c0cf6001506ae4042e0d9a06d1036c805e40f46061d030f8196c0d2202e9007c83b840fda0c43020182754071207b701b78394c05b60a53082781b4a01f306d9034881fd40686111300d681a8a016706d900bc8079c09ce02e905e781e64048e037d05e88364c014a06a3058c82cd4065a06db016a82d741a99006b827380ba406c600af02eb816740c820abd04b38238200d302e9041080ce4053a03f305b380b4c0d9a00a7086681b6400bb012105e840066067210fb000980ba4188a0017041083e340cb606b7030f801dc09ce0f010348823740d6a09cd030e819ac1a4e0019018580c3c16d60a4702278111c0892044b017e833540f7a067b004e8461c0da201e708898081c14660217010d81d7c0e9a089d04eb802041886118503ee81f5c105a119f05b780da40b3a0ae504d383da400d60c3703f782a8200330c45087d8004c09ce02e9041080ce4102e081301b18175c0b3a0019048a811fc0f7a043d016a40066067210fb000980ba4188a0017000c81b4409ce0821040980d8c0bba05d7040381d441f1a065b035b8187c00ee0f0103488113c22ce1169080f802bc1c7d0019800980ba4067210fb0273820841026036302ce817740bae0807040a8205c188a0017035b8187c0cb60f8d078082df412ca07bd055e82454089e044708a94005e09ce0821022680eac061608170409811fc0bae03628009c43ec1042033908978471c00d20017036a8197418de062b0361819d40c520f510142820141776044f0223811240896030f062181c1c13aa00130274809dc1daa026701398203c1032082b041681c2c20120b19017580b9c05c60ab705ad846cc0032005d037b83a0c182a11d90376401760c560629036a8197418de0bbb062182d6c13aa0b21054a81b8c170e0eeb067581cbc021206ed03b7800ac08b606830008c0044063900198385818a40c56065d063782eec188609d50142819d40d86016300af81bdc0dfe029d0686831fc1aca0dec8009c01a41e020017034d843ec238e0c6f07a88112c0e0e01e30314818ac0cba0bbb062182754050a0821019c82014061e044f089781b5400260019032581f2415560b1d014980e8c0dc6047901d881bb41ba20bc701b482c64105e00a5002a8081c043a024705c382fcc152a06f6802ac19d40d86062b032e8058c228606f6800cc004c00d20f01000b81a6c21f611c7063783d440896070700f1818a40c56065d05dd8310c13aa0285041080ce4100a030f0227827140ce606c1033a81b0c225e06d505ad800640dc607cd043b82c840dee0163002e820b4105e00b3009d846cc0e160055055d81edc06de0ac90053803ae00620dac802ac058c0f9a01e303be8061c071207b701b782b24014e094700188396c00aa0a330123842740eca00b581168232201670f01087d844bc238e0069000b831bc1ea20285041080ce4100a030f00098006400ba082f041681b5408960707037181f34164206f700b1821dc0c560629032e82eec18860b5b04ea8113c0d36077d033a81b0c0afa0b75014f802cc030e01ad055d81ab4074e03a1051e81bb40d0600f103b7803fc0212023f066382c6a016711c7000b831bc0cba0019037181f340c5606c3033a80ce4225e0013014282014164210fb07a88112c0daa0f01034d81c1c0c520bbb062182d6c0dee01630227815f416ea029f043b801a403c609d5041080c3c0efa0389045e811e4074e06ed00788003c01fe021d00858043402120d9307e181ab416320a3d017c82cd40165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2e901f9832cc104200690187843ec089e0017000c8059c09ce0f0103d682b9c16d607bd05be8167406c6081b040c8241402560b110309846340cf2063b062181dbc20b6000904eb8422418ba01090349802cc01f9012b84108004c05d20339003482b9c21f604e7018781ef416fa059d01b182064120a03f3016e80a64219a003d05b581eb41966) (ReplayFast.packedGroup 1 0x4b6179a0a1d01b483224213e0b7d04b2816e41bba058d0196832dc1dbe0c708095c0ce40026))))
def a14 : List (Nat × Nat) := [(8,0xee05f02c015e0aa017004401e007), (9,0xe006082a4132028), (11,0x1e20e106483041700a905002200c2028), (12,0x6082a413208003c8184090028), (42,0xe005c028013208803c81800b2049), (46,0x1f80f803e81e40d006102c0134070035), (52,0x3a41820a9052826411008404001e40c2028), (53,0x7883b01c20d5066831011804c), (54,0x10007e83b01c20d505e01e40ea035), (89,0x3c41d80e106a833413208c030813008a019), (90,0x17c07e02000fe07d036015407803b), (117,0xf806a02000f207403401700b005502200e006a019), (124,0x3f01f00c806082fc1700b4050027c13208804001e40d005c02c015409003c), (133,0x3c41c20b805002641180880430210050010), (134,0x3c41c20c205a02881320920460228068010), (149,0x7483541820a904c822010e08404001e40c2028), (150,0x2000fd07c03b01c20dc06a83041780b8058029c1480a004c824811008604202000f8079034018406a018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd03b780582019303ef03d28184c0f4e0b11062182d6c0d2e04e701748294c1222029f03f6833cc0852069301d28386200c7006903d283c0400820613000c81e9c16220c4305ad804d421f60013019c820841f1a0f51022381124089608050187804ac05d20017022780124105e069f08888206c0f4609d5034b8059c09ce0b1905798175c0b72057903b88317c1ad6069301038364c074a00c9034581204147a05d5033c8003416ca118e8024c1e8c0c2607a503d382c44188609d5009581a5c02ce04e70174820840672036301b48031c0092111100aa82b1c0ee20063071581a841482068a80aac3ee40f92063a8031c0ba406c6036900638167402ce0ac703b8804dc1c560699034580fbc20610049817480ce409ce082101b1816740bae012b034b81eac0f4607a503d381a7c1f62100f071e80b5200830f01087d8004c0672082107c6801a41ea2044702248112c100a030f00958113c0f5607a3038c81e940f4e02e9000b8006402ce04e7046e8018c103608190415820b4105e018b0888806c402f2017d002082a84212e06370301818fc16e20715002482c6409a20e09061b8275420120651080a8444c05aa02db089f810f4087207b708a0401260c7e0603031b805e402ce02e9078080294040e0217010e8088c048e0bcf05698233c0c86076507b18407c011e111301f782f140f3e058d03248039416660daf0079807ec033a01548020c0ce405d20167040c820ac105a07a703d281e8c0f56082f00c5844440362082102738237402f2017d040d81c64033e035900dd80854042e0221012382504179e0bad073182b4c0eba076500de80cb40fea07ed039f80724013a01ad004780a7c006a0081052982f4c0082004500248355203930f79035280c64038703a50240406f6067202e904108139c11ba017900be8444c05aa02db00d6810f4087207b7024080e2418d203190717819f405f2007b81a3801ea037707a703d281e8c0f56018b00d8805e402ce02e9019c82b5c1b26019700de8000c0376032d03fa836fc1bda07ed01f780adc05e60f3306ac844fc0d4e0cc90352406ee02f20167088980b5405b601bb089f810f4087207b700fa82e3a037b016706c981eac0f4607a503d38066c18a601bb019681fd41b7901bb80bc8059c222602d5016d844fc07de043d021c81edc21d9019f809a805e4222208dd00b382c6415e6019f0052815e40ee2020704a1844e4044a0211010b8091c03660c65050c82b4c119e074703c081d940eee116b061f406c60f5607a303d281e9c09ce01a10621806c403730aa1084b406c60c4a09d500b380ba410420339009a82d6c033e1009037e804dc1a9e06f500d480b54199e006706b58251a0353032d015b83c940d5202f301a6802741c2501a1835e81eac137e09b704e5819bc19fe0733039a84682031704e7037d8062c1542064e80c5c079c1abe01670174820840672013500018067c031600a702b78019c1ad608a080cfc000c026a0167058c82bcc014a057906b58081a03170d5f00b380ba4067210090388804dc0e0603ef016a80cb4056e06b1004e805fe00e60e10809bc000c026a0c530057c0874162900638223811240896012b022781e8c02ce04e70174820840672036301b480294026e111100578177c17a201c7012382f3c162e0177003181d940f9a0afb07b183edc202a1112809bc0ba4067204e7041080d8c014a0369009581e8c0f4e0167009b81bec1abe01e7010380844043a014d00a9c3eec0f92064e80a6c0ba406c601350563815e41bed0137817480ce409ce082101b180da4018e00a502ce82374025607ab03d181c640f4a07a7043a83ec4026201e701038476c04360439021d8101407ca02d5058e8376c065a0e008098c208406d20f4107fd828b4080a04c68095c1eac0f4607a503d38139c05d20821019c80a7407e60b67016e80b4c009605b302ce816b4219a059501b182c641036082b041680cb40fea0bd3018081fb411a2042901da82bdc0e7e0a7502da8127410a6087b0200816ac07050069887d8004c09ce02e9041080ce400d2030b048a8205c1026036301b48175c0b3a0483023f82d840632043d016a81ef4065a0e788034c0ce421f6001301748005c10420f8d000c8059c09ce0f01022781124089600690187804ac026e0f0d06368237403ce014d0098805e41032082d0417805f41566089100a9405f603ce0031005380df402e7076505194054e05d20ea901698294c1632043d021c831e4163e0e8080a6c31b41e1a04e70174831dc10ea082f08668476c06d20ab3020e822441ed10137809582084067200690187843ec0896044902278004c05d2001707c68006402ce0f0103d781eb415ce02f503de804dc16220613034b81a2c188609d7007183c7c029a111108d2405360d2e07bd03d681ebc05d20821019c81a7c219a119b08df404de0f7a07ad03d78059c05d20137088880534103608190416820bc120a0fc108c08379c1b26024705e78321c178a0d7702d4829e405b5014d827380ba411ba036301b4802bc0b3a05df07b48071c1b8e058500d6818f2026f04e701748237402ce0137040c820bc120a06fb06ad8193c03ce117e809bc1ec409ce02e901b18175c0b3a02d5021e810e41a4206fb06ad804b60e9a11688095c2084067200690187843ec0896044902278004c05d2001707c68006402ce04e7078080fcc1966012b078682374025a01e3009882064105e014d03e181f1c0c360f2f0482804d401da0235001280b4c026e02a1057982c641ec600a503b881d941f8d014d819c80ba409ce01670786804c4105e082b00f18208411ba03f3065981ecc027a014d01be800940f320ff080a6c3c3403c6013d017480fcc19660b7d0169804dc05420b1900d68173418e210df00a4c0aa411a10025809a8059c05d2094701be8019c0012021103b081d9c0ade0024809bc3c341ed20b7d015080cb4035a0c708098c208406c600af00528177c00ba0ff08096c0ba407e60cb30273831dc10ea082f0208843340259) (ReplayFast.packedGroup 3 0x1a6161a03430031c331406650049817482374026a016701b180da4158e00a503b88031c01a6021b006a8043c040e0b0b05d88053401fa01e700f28171418690041800c8004c05d210fb041080ce41e020f8d000b801a40f4e07a503d583d44100a044f0223811240896030f0020801241032010d0780843ec00260339041083e3400d20f51022381124089608050187804ac00820697000c80ba4002e044f0024820bc0d3e01790888820b41056081b03d18184c0f4a07a705888310c13aa07ab00b38139c026a0b5b0031840240d420137034c803240b66059502b78019c23aa01b306b58064c041e0d93034a825ac15ee))
def a15 : List (Nat × Nat) := [(18,0x7c03c41c20c105c026410007d03c81a00c205c02480d4032011), (32,0x6082a413208804001e40c2028), (36,0x10007c03841900c105e02e016009904802000f206803081240840350110044014008), (49,0x5f02e016e0a604b01e40ee036), (52,0x1f80f806082e016e0a604f825810007d03c81d00d806802e0160078036), (61,0x25c0c105f82dc15c06e01800bc054026), (87,0x17906401a00c20570280124010007), (100,0xf1070835c1a80c806082e81700b404e026411008503e81e40d005802480d0030011), (149,0x3e01e20e607203841aa0c105a02a414e0a204c822010a061), (150,0x1f00b404001e40d005802a810406a005), (152,0x2000fd07603981c80e106a03081820bc05c02a414e0a2050027012408a04301f00a8004), (155,0x7c032010007f03c81d00d006102b8124022007), (164,0xe106e83541740b704c825c12408a), (169,0x7e038417e0b0053828814009204402140f8010), (170,0x1c20bf05a02c014e0a00440214068010), (185,0x7c02d010007903a01b40d005801e00e006a014), (190,0xf807883041700b4050026410007d03c81a00b805802a80f006a019), (191,0xf805f82d814e08003f81e40e805801c00dc02c007), (207,0x2000fc07c03841a80c806082f81700b4058028010007d03c81a00c205502480d4022004), (208,0x15fc1a80ba051027010a054), (212,0x1f00e606b83501820bf054829c13209704302000fe07903a01600a8035), (220,0xafc0f107083081440990490230114010), (225,0x8003c41dc0ec0708334160070)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee5071980d8c06d2070d031781b140cbe0271081140066002602e9087d83c040032002503ff801240f4e07a307a880a14089a044f0223811240896012b034e82efc1fc6001b077b8425a00370339017481ffc0f4e07a503d580a140dae00ef05df8310c0df2062d040281e8c09ce082105ad8030c103608190415820bc0e1a0ea100de8019c0af20905058c8006c178e07f907d14019e0dae06f9019c80ba40ffe07a703d281eac050a00ef031682efc18860b5b0410820140186082f0386806f41d4203a50415820641036013502738237400ea006702d98175c15a202d5058c801fe0712038f03fa82a8a00eb06d7037c80ba40ffe07a703d281eac01de062d05df8310c16b6070d00de83a8402f201eb009a81e8c13aa03ef05e281c041faa08d700a880424047e014701188444c0ece004700dd8404200cf0821027380e94090207a3031681e940f4e0bbf062182754050a07ab03ff80ba4067201c9058c840240632070f0342838bc15be076f006280034060200750196801fc05aa006708c740726074a07ab03d181e940f4e07ff027380ba40b3a05b9056880b540712038f041d821bc0b8e07ed01c080aa415ee030080dec1e6417e201b1811f82b4a018707a5031681b5c0f4e0bbf062182d6c09ce02e901b180da4158e05d703b8815e4181606e503e680e9410ee0481005cc2b04103d0049801281ffc003210fb00098139c05d20821019c83c0403620c45073a80a2c050e0283063180c1c1e1a03fb025d823740972087900248206c105e0c7700f68030c18da049904258217c037a0cad044380e940b660cf5005c406f6026a072f03cc806cc1bf9017b812082b4a0187082f063b8206c07f607ff027380ba4104203390061832b400d2088702d98312c1a0e07b28061c21a409ce02e9041080ce40e5e079900bd824b404ca023700dd823b420fe032f065b831c41cf200c3010080c6418020ccd059d8120a0377077105a5406ce0bde08868024c2084067204e701748237407f607ff01b180da4158e0771006380cbc1dde0c7106568026c009101b180128006421f60013027380ba41042033900d88112c07f604bb0185821a4102e081301b180da40bae059d01978120c05aa031903de839e203630339087d8004c05d20017001281ffc003204e7041083c041972062f034e81b140cbe062d05de81b5c05de07bd03dd8310c01de068504eb81d340082081b040982064105e030b048281c34089e064d009a81dbc22f206f901f982df420b6019d816e83d941c4a117301b6801aa0083069d0316818bc0cbe07ff036282ef4188609d703a6832e40f7607bd036b8139c05d2036301b4816740eda0f6905be81be4112207ef048281934026a0ac707af4009610420339001280a1414c10025800c843ec002604e701748208406720025022580fec097609150186839d40516028701418205c10260ac701b180da40bae05db03b88031c128a048305cf832b40baa04d7066682dcc196e002b812d82262004b0019087d8004c09ce02e9041080ce41e020cb903178318c0d3a06c5032f818b40cee0017048a80c3c177a044f0409820540ea20c4304eb806e406c60677032f818bc0d8a06d700778237422ee1179087781be2003310fb00098139c05d20821019c83c0400320041073a80a2c050e02830142804d41e1a00250183806741036082f063b800ac0bba05f904768251409060b9f018c832b4199a0cf7039782f3c01c3076f000a83bfa00570285014183c3406720821014580a1c060e019d0417831dc03c6081b03ff804d4051204e7007283d74110e093b024182e7c195a10fd021e810ec199a072f05e78036c01c200df011b831b402ce10c903d98363c029a000f067b800ac06320af280b3c212c21bd00e5814180a1406720821014580a1c033a082f063b8206c026a028902738039418da00e706568240c110e01d903b982eb40f2608a88072c0a0c050a0339041080a2c050e019d0417831dc03c6081b009a80a2402ce00e508018341c179e0247011f8364c12020c7104c18053421b500e581f9820bc050a0283027380ba4104203390072832b400d2088704608067e0b660c4a80cec139c05d208dd01b180da4158e05d7005281dc4018e088700698342c19590025800980ba421f60821019c80094089605dd07fc80c32004b0821019c843ec002604e7017483c0400820285014183c3411ba0289014380a2c1cea001900128073c1eba030d04438204c195a036301b482b1c014a07710063801261a1600d28012c2084067210fb00098139c05d20f01002080a1405060f0d046e8360c00320e75009a80dd405120cd3014380a2c02ce0049040d8204c1032082b0416820bc061a0c7702248078c004a08030307819540cd20193063683ed4118a01790073805f4195a03a505e280e3c071202d9041d81fb40fea02a908bf8067a03270c7700f18059c09ce02e901f980394195a03a50207811140712038d01b6820fc17fe0eaa8072c31dc03c6016705e781e6402f6024701be82f44218a035b065b40096050a0283078680ce4104204e7014580a1c19a6028901ba8360c0092082f063b8078c08920819040d80ba411ba013500b38009402f2017d0073832b400d2018b054581ecc0fa20c4b0755803941789018b865680e941a0e08c5067a4039e02ce0bcf011f82fc200d30819040d8360419590025814280a0c1e1a033904108139c05160287066980a2406ea0d830024820bc18ee01e30224820ac1032081b017482374026a0167063680fcc01ce006903e881f4c0cb20c4b0755800940b5210d48073c3c3418ee01e3041080ce409ce02e9046e8059c0f8e100301dd8009401ce0983068382f3c029a0247086d80982029b076f05e7804f6046e0b928073c3c34026a0167017481d3420e2035b065b8039c0542071d076380436043a00fc8073c04d41f3211a70073832b4081e038a8034c31b407e60f0d063b8078c0f660831042c820dc027a10df024e80f44081e08d1015d80a84195a01ad03cc801a418e1) (ReplayFast.packedGroup 2 0x81b040c8333c03390025819c843ec002602e9000c8006c002e082107c68068c034a04e70780809d41c66027f0135809f410360813040c820bc163207110185818cc0db206c9033081a7c0c620d4705f5829140696044f062181a1c15be030103dd846ac1ab60905037d81d341f3e064e800dc20841f1a04e7048a80c3c088e044902258205c1026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x70c8024c1124088e044f032f81b14177a0c43036b818b40d3a062f00d18069c034a02e9041080ce40f6609d7017781ef40e9a0f9f034281be40082076f08d680fcc16fa) (ReplayFast.packedGroup 0 0x6783dd8371c212d001f82248111c0c5e033903d18007c092a))))
def a16 : List (Nat × Nat) := [(12,0x1820a904c82000c2028), (13,0x3c41c20c105c02a414c0a004402040c2028), (15,0xf807883a41900c1054829c14009904282040f0061), (18,0x30415209904401e40c2028), (21,0x11107f02000fe076037018409e03e), (32,0x7c03c41c20c806082f01700b4058029c13208804201e00c202f), (36,0xf807883a41c20c806082d01520a7051026411008404081e00c2011), (51,0x57e078838414e0a0049022010e010), (52,0x1c20c305e821810804c), (63,0x76034019a0c405f82e8138097049023011404c), (92,0xef07602fc1780b0052028811808a), (112,0xbe82400a004f0178044018008), (114,0x7c03c41d00e106082a414409904482000f2068030812406a011), (115,0x7e03200fa07903401840aa04d02480d4022008), (134,0xbc83200d00580280124088008), (158,0xbe824009a04901800bc022007), (166,0x3f012007d03c818409a04901a80bc022007), (179,0xfc07c03701b00d506182d00e8054), (189,0xa683f010007d03601840aa035), (197,0x7883b01c80e106403081160860420154098049), (201,0xfc07c03c41d80e106a83201840c105d02e01640a604e026412408c045022410c08404001e40d0061028012406a008), (207,0xf107083601700a004c824c0e2061), (216,0xa483f010007d03601840aa035), (217,0x8003c41d00e106682c00c204d), (221,0x8802400c20490208044018008), (222,0xfc06402000fa06803081600aa04d02480d4022008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80503a882034102a0817048a8112c089204470227811341f1a0017078081ebc0f5a07b100208045c02561111001982a840c82063b0323805c4014a116907b1825540076003501238391c17e609330643400ce22220339041081134089e044702248112c022e02e9027380d8c0ef607b103d681ebc06d2077100e481a3416220663030981a440d2e0c4300b882f0413ae0b5b062f81a4c074a038906728106c08320ddb054283c841fee0679035083c7c00660699015980abc16ba01f503458086c048e0b0d005082db41dbe08cf03ca8015c00de0c2e80e4c0ba4067204e7041080d8c0ee2111102268113c088e044902258045c0ef6071b03d681ebc06d200c700528069402e20f6301038086c01a6005f002b80724007201cb814d824ca0393077b005284444040e0217004782864048e021f010e8050c190e1169036f4050e0ef6012f03cc82fcc170a09490578808cc0c4a008383bc830fa0073033901748113c0896111102738208406c6017107b181dec014a0207010d825dc034e03ef03b880da4018e00d3002b8017c042e008f050c8091c043a026304c081124092e09e504d182684133a099904c981ec40e3607ad03d78111c089a03a507208072419ca0ddb001c82f0422d2111301c480e3c1c4e02a70157830a412e6106703f68379c09660793039e8209c1046008302408414c10de0add02438050c077d003981748139c06c6071b00b88017c039203a5002b802940ee2077b01b48031c0d7a062506a781bf403ea0039016d81ee4054e115f000381cb40e3a0d770501833a407120a0104f18106c13f20987011881d7413e5003982c3800e409020d7307178096203930bf305c28160c0d7a062508a84069e05aa02d3015380a6c2219017180b8805bc1fcd01a5817480d8c014a111103d681ebc06d200c7030e81b441fd61169003383d8c040e09d7001d8091c1886093305f9830aa02570f01019c8208421f60013000b83e34122a044d02278111c0892044b01878205c10260815040681d44100a0041008b81ec40f5a07af01748139c06c603f307788043c154210a70321819040c7600a900b781e642322037d087981054167d010f81f980ba40672082101b181dec0f5a07af009582c440c26069103498310c025e09d705ad8068c20da090101508043c05a600a904b74068e0f6207ad03d7805bc02be0913034c404ae05d20339041080d8c0ee203f303bd81ec40f5a07af01b48031c03c6019d07b183e5c229e012b00b78057c042e0d310489825940d5610a5087581c12033b0363005280a8402a202d301038086c12ed012b80f181dc407e6077b03d681ebc05d20821019c8453c02560065036d825942149015181508013e009e02d28095c078c0ee2077b08a6832ec229d011783d881eb40f5e02e9027380d8c06d200c7008b804ac15420641031d8191c014a016308b4846440b12003504948391a025707b103d681ebc02560b11030981a440d2e0c4300b182f0416b60179009ac33b40d25012b83b88444405d2118b03bd81ec40f5a07af0273802940256013501f781744189e1191010d8087c0b1200d3016d8017c054e02af0494805441782116900bc83034190d017981d28172c176d015186a781aa422be0d89038e81b7c1aee0be6809ac444405aa02d30158816241a960f628095c029405d206d107f58464400ce0589001a824a2022f02e908c581ec40f5a07af027380d8c07e6041105ab82df412260bf5059e8110c214a02a702378174c145a04310265820fc2295004183d881eb40f5e02e9019c8139c1042081301b181d44102a044b02248111c089e044d002082a840c82064f031d8006411ba00a507f78191c083a016300f3845a4146600350723401060f6207ad03d780ba4067204e704108204c06c603690063820140ea2081502258113c089a0041036c81a7c0d8e0c67046e8029401ee116f037d403de0f5e06c703d881eb418ce072d036c8001c1a8e063103b880fcc1de206e700978037c018600d3083780354129900c383d781b1c0f6207ad063381cb40db20007003282f9412260039003ac42bc0e05004183d681ebc09ce03390174820841026036901b1820140ea2044b02248111c089e044d000c83fbc080a0417020e82a141fee0041034c82c440c260691034b81a4c0d4201f5062183834025e072f04eb82d6c215e0d8d078f802842041004184098112c09ce0fef020e8105c100a0751040a8205c089e044d0174820840672007507de801040f720904803ac0ba4067204e704108204c06c600a5046e8201408960fef020e83fdc0f5e036903d681014150a0ddb020f8105c0e3600c703a88113c089a03fd021b8019c00ea01e708b4838341466020706438444c042e021d010f804bc123e072f015380abc1432008f00838254c022e113706f38020c01e6079103cb81cac18790075819c82084089a044f022581d44100a081301b180da4018e00670052823740ee207b103d78205c0d7a066f04df81b7c0dfa0681037a826dc025e01f504e582b5c042a021b010e8034c120211a308af81d4c054e0fdf088c8330c01ee04810231832f200cf077103d7845940da2006508b482244235e0049815380b6a008308dd01b181dc40f5a07af01b48031c1f7a02a706108443417ba02d305f28453c009e0031071184592003307b103d681ebc05d203f3087b4005e21f60013027380ba410420339000c8005c0506028508418006c18c6044b01fd812ec003e030d043480104105e0c77013d809a402d20cb68020c208406720ee501b1831dc04e208750012c0e54196d001f840b8204c0906036301b48135c2259001b813a8404c1c650017800c843ec002604e701748208406720f8d000d80094002e044b01fd812ec06160869040b8204c100e0e0b077280d8c06d20483023f809c409ae043b0365828840e210017801280ce421f6001301748006400360017041083e341e02062f03628197c003e0f510185823fc1026004103424007e0d8a0bbd032f818bc05d2001f03d98012400cd) (ReplayFast.packedGroup 2 0x141006d81dc417e2012f00698000c01da091d002b81fb40e56073d061f4005618ee04e7017483c041e1a08dd01b480d8c07e60ef102088287416ae0cb305fa832b4167a0443084f8209c108203ad023780ebc199a07fb03f683a041b0e00ed03b881cbc033a0fc907cb80054005300910014400ce002602e9019c843ec09ce082101878204c06c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x44f000b831dc002a0efd063683fbc03ce1169080f81014082e041f020e83d8c040e03ef0656800c422260035010b8086c043a021f01108345c01b60ab303fa828640296) (ReplayFast.packedGroup 0 0x15869380da4018e075104068205c0896))))
def a17 : List (Nat × Nat) := [(10,0x10007883a41c20c806082f01700b405802a414c0a50500264118088043021010007c03c810808203c01c00d4050011), (11,0xc105482640c2028), (12,0x1fa0e607203841aa0c105c02c014a0a204c821c0f8060), (13,0xf106082e014008604202040f2061), (15,0x2000f707883a01820b8058029414008604202040e0061), (18,0xf107603a01820bc054829c14009904302100fc070), (20,0x9a82400a00300088038018008), (25,0xc1054829813208804382000f2028), (28,0x3f01e20ec07483841a80cd06082f01680aa0548288138099046022010e08404001f40f206002480d4048011), (36,0x5c028013e09904a022010e018), (39,0x6c02e014009904a02200b2015), (51,0x10007c03501900c105c02d01600a605002701320880438210100079034016009004101f00d4048011), (58,0x1f80d606402100f8068028012408802400a0030010005), (65,0xf605a02100cc04401e00e002800c004), (97,0x7e03601aa0c805c0288140099044021c10807c034014008804101a8090042011), (123,0x2000fc07883841aa0c805c02c01440a004c823011008704202000f8068030010407c03c01c00d4048011), (135,0x4001f80f807083541980c806082f01680a9051026411008704202000fa0790340180048011), (154,0x3301900b403e81a00b005502480d0022008), (161,0x2f814c0a403f01a80cc06402000fa07903a01a00b004d024810406602200f0070022006), (168,0x6c03541700a004c82200b2015), (184,0xd405c028013208804381e40b2049), (188,0xfd078838419a0c406082300fa041), (206,0x4001f00d806a83041780b8058028013208804001e40e806801e00d402a011), (209,0xd806a82e01680a2050026411008703c8164092034), (210,0x8003f01f00e106a03201820bc05c02d01600a604c822010e08404001f40f206802400d4048011), (211,0x6c03501700b405102801320880438210030015), (229,0x38419a0bc0500274132015)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f5017e81e8c0f5a07af019c820841f1a0017087d8004c09ce02e90780800cc089e0957018582414102e081303a88025402561111005f8051c02e201cd023f8221c075e01cf05888184c0d2e069306218060413ae0f1f07904073e05d2036303bd81dc406d207af00528073c00ca096f000480354211d01cf8174805c42222077b03de81e8c0f5a07af07b480b5407de01d5014d83e5c042e014f088b82ff41c1a11c506434051e222202e9019c8208406c6077b03de81e8c19aa0691055881b441e120feb010b803640416097700fe8353405a9012b81748139c06c6077b03b881ebc07e60ef105be80b740b4e00a902d08019412de003d023f8035401b203ab01d7842a40012108e804ac201c0ea202fb03de80bbc0f6207a303d681ebc09ce02e9041080ce4012a00bf006081b640d3e06c706d88319c0df608dd0071800dc03ce11c505cc4025605d204e7040980d8c06d200c703b88205c00320b7d034f81a1c015205a1003282374173e047f02418034c0de203af071782d3a0067001503de80bd405fa02ef03d181eb40f5e0339041083e34002e10fb00098139c05d20f0100198255c0616081303a880d8c012a012b0888802fc028e017100e782c440c26069703458310c1b2609d705ad81cb401c60f1f05024073e09ce02e901b480d8c0f4600a500e7846442316058907b44051e0d220ab1036883fac222611908095c0ba4067204e7041080d8c0f7a07bf01f982df4025603ab02cb80dda012b02e9019c8139c1042081301b18201c0ea20033017d81ef40f6207a303d681ebc012a00bf006081b1c18ce06fb036c8058c22d2069e8060c139c067202e904108204c06d20807040b81ef40f4607af07f784464224e0437023f402fe0f7e04e701d580fe41ffe0376804ac0ba409ce081301b180da4018e0751040b81e8c00320b7d034f8029c0b4208dd0444803da006707bd017a80bf405de07b103d181eb40f5e04e704c080ba4104203390226811240066081b03b48203c1032082d04178072403a6111107e083fdc092e03fd04f2802fc012a0b11030981a5c0d160c4305e08364c13ae021d011083c74170a00e3078f804ec0d260a9f00a34025607fa11110174803041632077100528081c04320217010d82864012a02db00048019403ae003106f740256014a07a303d7822441b5600948060c0ff405d207a307fb8444403aa02db00048029c128e021900eb800c40d0206a900608449203af02db0053846440ebe076503ac81d8c13da097f04cf8279c1336099704c88263413fe09fb04fa8262413e2004d04f54075607fa07a303d782244221a066f03548445c06a2009d010c80252017f111103de80bd405fa02ef03d181c6c0f5a07af066a81a440d6a066b030e81b440cf606d3004e8364c22260fb5080e80864042e01ad016d81d3423060b8300ba80614017e0c3e80e9c0ce405d204e70226800cc0ed2082d041780724104207bb040c82414105607bd017781eb40f5e03f3077882df405ba0d3b001e8045c162206130348819e403460693034a8310c0012076f0397804bc180e0b0e808bc0ba40f5a04e703d780fcc1a760ef103d180ce403c600a7008b82c640ee2006500e98002402de020707b1808440e9a108c80e9c1dc405de07a3066a819ec0d9a06cf05b182b92022f00a7017481eb409ce07af01f9834ec05ea02ef019c8422c212607fb022181054022e016f08c881d9406f90117817e80bbc0f460cd5033d81b3c022e06db00e8c0854236d01c983de81ec40f4607ad03d781a7c0d8e0db10633802740e9a000707fb81bec0e0601e7088984072000f06d9000381d341de20b7d0373805bc005e012f0836400ce089a07bd017a80bf405de07a303d681ebc09ce02e9041080ce406c6036903b88031c0066012b0888806740392017100e782c440c260697033c81a2c18860e2b06c98275c01c60f1f071b4073e222202e901b181dec06d200c703b881ef40f46071b00528081c04320215010b8086c048e0a1904bb8034c1ed202d5002f8015c012a0951014d84644011a076503ac81d3415e2023303bc830fc0e52007d0308402560f6207a303d681ebc1f6a06bd04df8353c0d520f3d04db807f41396009500408468a0393111103bd81dc40f7a07a3038d8208406720cd5034881ad40cd6061d03688027422260feb0103838ac035a1191010b8017c00ae017503a683e040119019d827380ce405d2082101b480d8c060a0449017d81ec40f4607ad03d7821d423160f6902c480a8c1fd2041d03f78296c0b3e0ff480a0c214c0935012b817480ce409ce082101b181dec0ee2036903de81e8c0f5a07af01f983bc416fa02dd0054815b400ca096f014c8086c01aa1093008b8002402de0b5107e54045e19aa0691087581b6a006702e9019c8139c104203630182811340f7a02fd017781ec40f4607ad03d7800cc022e06d9034f81b1c18ce06fb00b8804b2022f04e7019c80ba41042036901b180c14089202fb017781e8c0f5a07af043a8466c1c7600a1046a815b41ed2056b015140286103e0ff505188214c1fc209168019c0ba409ce036301b48031c0ee207b103d181eb40f5e03f3077882df405ba05a102b680194053208d500198002402de009103638391418cd0091820884652006706d9043a838b2002b0339041083e34002e10fb00098139c05d20f01048a80c3c089a044f02248112c102e0813040a81d44100a036300198349c1e1a00a500858005403c60091001d83bf418da119101038338c0062021f012382acc010a0bf3066f8062c0f65003b87868078c05d204e701b18029411ba03f3077880674195a0f6307cb81e6402de0217011d8386c00760b7c8048c3c3403c602e9027380d8c014a0d2708c582acc00de0efd06368081c043e008501d28172c082e0c748037c0ba406c60f0d00528237407e6041100ce82df41f2e0041810b800ee21ba10e1010640056067210fb000980ba41042030f040a820140066010b02738204c06c60f0107868029411ba0d83048a811340029) (ReplayFast.packedGroup 2 0x36300ce802c415ca01ad0578801f40e820743061f402560c76009d027380ba407e60ef105be80b740c86118b00b7800f4053201ad08c88062420ad009181828113c05d207bb06e381ef405de07a303d681ebc09ce0821019c8193c0122064708cd83ed41fe50091841781e8c0f5a04e7017480fcc1de20091016e81fbc11a90033800a81eec0f7a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x215010b8086c0442024703b281d34011a0bfd00408321c074a007d040c83c4200fb009d0227846440e9a075903b281d7c03c60821019c8139c05d208dd017e80bbc0e36) (ReplayFast.packedGroup 0 0xfb044d022781904012201e3004a8191c02e20bc10889825542322))))
def a18 : List (Nat × Nat) := [(3,0x2000fc07883841aa0c805c028013209604401f00f206803000d4022005), (10,0x6082a414c09904402000f2028), (25,0x1f00c1054826411008704001e4050011), (29,0xf807883841aa0c105e02e01680b004c822010c08404001f40f20680300124048011), (32,0x9a83e01b80c1050026412e08604202000f20740340180070035), (55,0x2000fd07c03841aa0c105e02e01680b004c822010c08404001e40e80680300090030011), (62,0x7c03c41d20e106103041700b4054829c1440a004c8258124090045022010e08404001e40c004201e00e006e035017808802000a), (80,0x10007e83e01d80e407083501820bc05c02d01600ae05382901440a004602280f8079), (95,0xf107403841a80c906082e01680b00538264110087), (96,0xfd07c03c41d00e106a03041680a90538294144099044021c0f8079), (139,0x7c03c41c20d506403041740b4054829c138099048021c10007d03c81a00c003c01a8064028011), (160,0x3e01ea0eb0720350168074), (228,0x4001f80f807883841900b805a02a414e0a2050027013208804382000f80790340180078011), (232,0xbc82b80fe04f01b80bc04c011), (235,0x4c007c03b01700b405802a814009904b025011808804001f40f206802c00d4028008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x111101b18049c014a0ab3016d8081c1f6a07b3010f808840fde07f104188021417fa00588048c01440896044902238113c089a04e7017482084067203f30659801f40122081b03b482064012e07c303d28187c0c2a0d0700768241403c6079900a382c640ee200a507798057c1a2e02b7015a831c41cf202f3076f832dc08ba0d9f00c4c10ac1612017f870d8053e048e020c80a3c1e94065a0c71073c8385c013a02f301a580d34056e0cb70824828d4110500978048820b410560819019c81134089e044902258014400fa02e901f9832cc09ce0ef1069d8025c1e1a0b11030981a3c0d220693034a80a741886012f016982dd413aa0b5b0025805bc025600f1000782c3c163200cd82c982832012f03f3017480244105a082b027380ce419660d3b0417820640ed2044d02278112408960051003e83bc4060a01e3006681eac053a0a95016982dd4014e012b058c8164c012e016f000482e44024b012f009481b72012f056d00f180fcc05d204e7069d83bc40c3a06cd036781e640e5e0125004b80df41c3e041504ea8110c188607f707704025e009603f30479824dc055602b5004b841e4026306a306b181b6a025703f3065981fd4210a0faa8066c078c05d203f306598349c195a107b03d981e640e5e012f058c820c410b2083706b680294093a03d1086f80afc11a20e1b04888091c012b0a93068b402460672044d02278112408960051003e8111c09ce02e9041080d8c06d2032d004881e940c2a0e17030b8385403c602b7017980d2c1dbe0cb68048c0ce410420447018280144089a044f02248112c00fa0091027380ba406d2032d01b181dec07e60cb3077880254019a07ab014e80b4c02de0009009383be40d25012781b181dec014a010985aa825ba019b03f30174832b420ee07b30397804bc082602990418820dc1ada03d4804ac0ce405d203f30659820841a4e0691035180a74124e01e304b180b4c214a004b076f81b6a012304e7017480da407e60cb3043a8462c1912012704b2841da00fb02e901f9832cc09ce0ef105be80b742316029d001e8349c1e1a0cad00b78002403c600a703cc833b42322037d03af81054087e10df01d683bcc0f65005182258111c089e044d027380ba4104203390028802440fa2007d040d8203c1032082b0416820bc1abe069f037d81b640c66000300f38058c012a0b1900528081c0432021d05f881b9c074a0ce503f680aa4055602ad035881c0c00e60301076f835a40163045d0388402560d92063306af81f44065a1009035881c44013a004500bf401f6012207d1002880c140896044902238113c089a04e701748208406720369003e80cb4012a0d5f037d81b640d6200030022801cc17a60d5901f7836840de1009583d581e9409ce02e901b481fd4065a036303e8821d41f620c21051682f74093604c70429810141fea0ddb03da80c040b26058b052982f4a0123005102258113c089a04e7017480ce40122081b03b4820641056082d04178357c0d3e06fb036c818cc0cc2000300b18079c222600b1005383e1411420a33010980844043a076305f881b9c074a0ce503f6802541632056d0032800b40183072300294025609ce02e9004a81fec1a0607028058c079c089a06d900b18357c000606610319831dc0896044f027380ba410420339016a80b6c07de07b70381803d4012a0b1900528081c043a0bf1007f81b9c0272013b009480e2409020ce501c781bc4086a07ed01cc823d2012b0d5f022681b6401ea01630001819840d92063302258111c089e04e70410840240e220b5d010e82fc401fe06e7009c804ec09020ce5018c81fb40d0e0343074540246060a044b02248111c089e044d027380ba41042033901b180da40ee2007d03d381e940f56009105888184c0d220697034f8310c02c6087507d8821b413aa0b5b080481a4c0d420bf1010e804241b3a00cd0032808241fda02d48048c01f40f4a02e9019c8139c1042036301828112c0892044f022682374014a009500488357c0df6000300b18079c040e021b010e825dc17e202db037381edc0f6a00a181d2821dc103e00ab07fa402460672082102268113c0892044b0182801f4012a02e9027380d8c014a08dd03d581c640f4a07a70223821d41f62013100b18079c0121009581748139c06c600a5046e81e940f4e06d90368821d41f6201e707018024623b6020702028086c1bb60977005081ed405b5007d827380ce405d2082101b480d8c089604490227811341a4e0f0d063b8464c1dfa0c6d043a8079c0cca11db07b18081c082e041f03b28087c12a60cac8028c113c089a04e7017482084067203f30778832cc006600510415820b4105e0c7706af818c40db20633036481b9c053a0003069d8351c025e02d303788310c0096016f0582803c4001e0a0d017c801cc0d610051819c8208409ce044d001980ba407e60cb302248111c06d207f5002883c340c2a068f020681a7a00a302e902268111c089204e7019c8208406d207f5002880d8c07e60cb3046e801f40f4a07ab014e8103405a606e7000483be200fb032d01828112c088e044f02738208418ee0c71073c821d4082202f301a583224213e0cb7047283b7a00a30d27030f8249c2395003381f980ba416fa02dd014e8349c1e1a0c7706568002411ba00a7041782f340e5e012f04b781dc40ada0065048440066002a00130174843ec1042033903de80064089603fb018580b54102610f8800cc00540f7607bd017a80bf405de07a303d681ebc0672082107c68005c21f60013027380ba41e02003306e38425c0c760639031e8269411ba009d003e80c2c1026075101b181db40162001900f180144017e064703208058c22260f09088a828cc029e0ff707c182ff4110e0af88028c18f40c7602e901f982df405ba003d014c83d14214a005107bf40066100e02e903dd8371c05f60821019c8193c003200c0803ec0ba40f760dc7031d80bd40c7a009d041080ce409ce08dd0177818e40c7e0603031b81ef40f6207a303d681ebc00f9) (ReplayFast.packedGroup 2 0x217010d80884048e076503ac80fbc0f6e07b500468034c0da6005f002b805e412b6090f03668061c00b101798368818740cd606b5006381dec0ee2087502dd805e4103e06cd0188838c418f6067a804bc444413020d27078683bf418da1113004b8206c101e08190416820bc092e09e500af80b6c001201d680afc1f3c054500978786831b42226))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e701b4821d42236081f07fa82b0410a6087102408126c086e04ca80bcc0ba409ce0363005280da4018e077b03b8844440da20e0308898049c040e0f63016a80b6c042a) (ReplayFast.packedGroup 0 0x1cf843b8106c103e0ff5043980e4a033b))))
def a19 : List (Nat × Nat) := [(12,0x6082a413208804382000f2028), (25,0x10007083541980c806082e01680b004c825811008604001f00f2011), (40,0x7883a41c20c105a02a414e0a204c822010c08003e01e40c0011), (62,0x7c03c41c80e106a83201820b805a0288132096044021810007d03c81a00c0011), (72,0x7883a41c20d506082d01520a7051026411008604001e40c0011), (74,0x2f00f806b021810808003c81d00d0038), (75,0x2000f807883a41c80d406403041700b4058029c1480a2050026412c08a044021810808003e81e40d0011), (80,0x4001e20e106683101820bc05c02c014e0a4050023011404c), (88,0x1f80f107782bc0fc07c), (96,0x11802c00e004001900a003c010007), (102,0xa4830414e099043011808201900b0038010007), (132,0x10007c03041780b8058028010007d03c81a00b003c01c00d4032011), (146,0xce0660144092011), (147,0x4001f00c105e02e01600a004001f40f206802c00d4032011), (149,0x8003841aa0c505f82e81700a70500270132097045022010a060), (152,0x13607f032016c079024010404c016), (163,0x3e01cc0c105f82a414e09904b822c10c08003c81d00d0035), (167,0xbe83e010007903b01d00d0038), (175,0x1a80b404e0254108014), (188,0xf807883a41c20d406403041780b805a02c014e0a404c825811408804282000fa079034012006a011), (191,0xf807083741aa08003e81e40ec07403601a0078038), (196,0x2000ff07c03b81c20dd06b835417c08003e81e40e806c03400f0070037), (206,0x7e83e01e20e407083641a80c105e02e01680b005382901440a004602280fa074), (231,0x8003c41c20d006683101820bc05c02c014e0a4050023011405d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32d058c403c60fa200f08069c1eac0fa2044b02248111c089e044d027380ba406720625007f8068416320c4300528275416b60207010e8017c0dd60d3b015e8353c16ea00f506b38020606de0100802fc04a41f490057841080ce409ce02e9046e800fc0fa2111101828112c088e044f01b180da4024e077100528031c065a07f501038086c048e00d3002b8017c01fe008101f782f4c0b160591018082fcc06220ee303e68059610ee081e8040c2084067204e701748237406c600a508888113c08960207010b828640442036903d580c14088e0f33056880b4c203e008d05fe83ff40f6a0765084c8277c135609b1002c830ac137606b9031081a94188609cb0040827541f5e09d0802cc139c06c603a505db830a400b100ff819681f44200201a90792802a6069606fc804ec0144012211110000800fc012e0821019c8139c05d208dd03d581f440896044902238113c089a06d1004e8206c101e08190415820b4105e00a901f780af40da60b75064c80e9401fe0ce503f681fd4055202ad058c81a8c12c60d93018083b7c04320d6900acc11740db500ff83cc80604070e0b0d066b807d4121a06da8054c1f4409ce02e90799802a40d9a00f181d283ea4117d00a983cc80604035a023103518091c065a101b0103402761042036301b48049c065a06a304b180c04069606db052783b7a012f0821019c8139c05d208dd03d581c640fa2044b022380ff4012e0fdb00b18352c052e062506d080aac056e02b50375838141ff60f250621810a405e609d505ad822fc088600f1000781b7c080a040705078237a012f03fd041080ce409ce02e9046e81eac0fa2030502258111c089e044d030e81b4402ca0159056881b4c11c60ffd015580ad41dc206a306218027413aa00970415820bc0fda04290446822fc0886046f03668061c1076083d03cc808c416820247056e80834110604af026f81b6a012f06a304b18208406c60369076f8473a007f07d108888112c088e044f02268139c05d20821019c8349c1e1a0efd063681ecc11ba00030417801a40f32018101188091c12aa00a501cb4000e1042036301b480294065a02070638839e4043208e5047780d2c1ac60cb68000c024400a2044b02248113c089a04e70174820840672000103ed818240f4a061b030f818540c4e00ed044883bf4222602db06798049c1036018a8000c01440122111101828112c0892044702278113409ce02e9041080ce4012e07a703d58000c103608190415820b400020b11030981a440d2e0c4306a48275416b6003f007f80fbc059e069905ba803d41ace036f00808087412aa0d9305ae802a40d160143859181a8201ff0613034881e9c16220c4305ad80ba41a920697027380b741a76029f034a833cc025200f1034982da4074a08bf010e8223412aa07ed005483782007f0613034881e9c16220c4305ad8275405d20d49034b81eac222204e7016a80b6c0192029f03db81a6419e600f5034980e94071e0ce501c481fb4086a073b001f80b840286021d007f804e40252048101cc81a5202870d93010782d740d1601ff03508136c066e0079826e822041491003f854180d0c15fd0001802880244222204e704c08112c08920339041081134089e030501748025c0006082f024b82794105a082b040c8203c103607ab03d3800041a92003f00048251c042e021d003c80b7416ea01d706b380dbc0062010103128353c034200c5807a8318200f300a70167842840ebe076503ac81d8c13da097f04cf8261413ee099504c78262c13fa09f904f98261c13de004d04f4400fe067202e900008352400a2009108888139c1302044b022482084089a044f01828025c0006082f024b82794105a082b040c8203c0ed2081b03d581e9c05aa02db01f780a7c0f6e0079058c81dc4014a0f63010381d940e92075903b18085c043a024704f6808c404660af100468267c0ef2099b04cb82644131a09ff04fd827d4018a00a1061480614124a109904ee826a4135e09cf04e4803e4185609bb031081b84137a0c4304e5826e413aa0b5b04e0825fc17020057001f827c413d100f9840c80e941e2100c583d3818941a9e01a106218275416b600f5007f804bc02760a9f036f401e607de07ab03d3844440896044702278113409ce0821003c8028401f20c2b031081b84188609d505ad8402401ea06e905ae80854043a00ff009c804ec090203190717819f40ede0071006282ddc19cd00f982258111c089e04e701d283394071207ed05418106c068601ad07bc402860302113e803cc1eac0e3207a7017480ce40c4a0f4106a783fec03420c4304ea82d6c201200f5037e8314c043a00ff0097804ec19ca06de8000c01440122111102738260408960449019c82084089a044f018280ba4012e000304178125c13ca082d041582064101e0769040d81c640f4e06b50335818740da20e030889801e4014e094700be84644042e024700ba80614030e018103b280234046606cd03bc80e94087e0ce5016781fb403ae073b0000830fa00f30339017481134012206d108898380c1042044f02248112c060a005102738025c0006082f0416820ac10320769040d81eac0f4e1111016a80b6c07de07b70369801e4014a0f63010381d94048e090f04ad8061c124606cc803cc1134012206d10028844440896044f027380ba406720b19003c81b3409ce02e901d283394071207ed020d803e200f3044b02238113c089a079900c0806b4161a019700fa81b6a000704e7017480d8c06d2077103bd8031c00060691034b83524014202db0032802a400f100a1830981a440f4e0b11062182d6c0d2e04e7017480a7c0f6e07b50679802840d25000381748139c06c60369006381dec0ee207ab08888029402f20d4900938081c05aa02db010b8086c043a021f01108091c052e029f03db81ed414320f9700468034c0eca005f002b84264033a02310578808cc0ef20b4500e78000c137606b904e58272417020aea8001c04bc17fa014306a78000c162501cf827380e94039d) (ReplayFast.packedGroup 2 0x21d01108091c0eca0035050c8052c119e008f084c81dfc0f42078303bc8270417560b45038a827241666093f03898271c01e601010005c002c020d00ff83e880ba40f32018101c3808c419ae024703fb825541b2600a5007f836fa025307d1027380ba41e660d3b0050803c418560621036e8310c13aa0b5b002f8087412aa0d93005281a9401ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x339046e8025c013a0057040d820641056082d04178034c025203ef015e82dd41ace036f01d2803fc19ca07ed039d81fd40fee0b19022080294030e02070614836b4042e) (ReplayFast.packedGroup 0 0xd61042))))
def a20 : List (Nat × Nat) := [(0,0x7883a41c20c105a02a414e0a204c825811008604001e40c0011), (1,0x8003e01cc0c306082f01700a9053828012e08a043021010007903a01a00b0035), (5,0x14806401a00b00490230110022009), (26,0x2000f807883a41c80e106a03201840c105a02a414e0a2050026412e092045022010c08504001f40f2074034018006a011), (31,0xf107483841a80c105a02a414e0a204c825c11408604202000fa079), (44,0x7c03c41d20e106683101820bc05c02c014e0a4050023011408003e81e40d806802a8130092038), (47,0x14806401a00b004f0248044010007), (60,0x8003fc1ec0f107783901bc0c205f02cc14407e), (64,0x2900cd064031410a06802c012408c008), (80,0x3f01a808003e81e40b0055026812406a014), (84,0x1a80c105f82bc0fc054), (98,0x2bf024811408602b812408e00a), (120,0x4001e20e106c03341740a004e025c114060), (124,0x2f80f107083341880c105e82000fa0790360154098035), (127,0x2000fc07c03841ac0d006683141840c105c029c14409c04c825c11408604001f40f207403401800b00550268124078035), (161,0x10006082e016e0b405001f8080034), (172,0x1e20ef06402bc0fc048), (178,0x3c419a0bc05802a814808c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d08484002609ce03390174820841026036901b18201c0ea2081703de80024017e001901fd812ec09721127089080b5200330339041080da405f607bd03d881e8c0f5a07af034e818b40dae0bbd068281be411ba0c4308898275c16b6072d00718281c238a097707f282e6405b6070d00f780a8c1b360fe88004c0ba4067204e704108204c06c6077101b48031c0ea2081703de81e8c07e60b7d016e801940b42003d05cf811fc075603af000c82e5412fa109503bd800940d22068b033c81a540012009f05a9400961026036303a8825dc014611b8800cc1ec40f46069d036b82ef422ae0f948001c0004002602e9087d820840672044b0001819341b8e0f9b04704000e00020f01087d8112c0d3a062d03d181eb40f5e0339041083e340f620bbd06218275c0e9a044d036b81124089e001700098139c05d20b5b03968000c0f7a02b103dc80abc061e070103578204c102a03630482800540df200e3001b8055c238a0a09085783f9417e201390386835bc0dc9001583b8818b40f4607ad03d78310c13ae072d036b82d6c0e9a03f3077881b94025e00df0857841bc05420be48001c1eb4000210fb0225818b4089a06d703d780ce410420f8d03d882ef418860b5b078081a740f4609d703a681124089e001700098139c05d20015018782b9c16d60d05034281dbc000608190415820b4105e09050386800640df211130071847141fc90019831681e8c0f5a09d7039681b5c16b6074d03d780fcc1de20b7d069d81b94005e06ef00978037c14160a0905fc82c120007072d034e81d3409ce02e9046e81e8c0f5e0003037c8444c01c60d8b08e2825dc1fca02db03868465c05450015839681a740e9a04e70174823740dae07a304098000c0df211130071828241b160977016a80b6c07fa00fd05c2804ec227606e48001c0ba409ce036303a6823740f460ef105be843bc0dca0b9704b7400060672082107c68005c21f60013027380ba41e020015000c800041ea2095701858042c102e081303a880d8c06d200030196801640906090702428178c1a4e0f5d00128447c22360ce306364009600060f0d00188009200b30b610019c0c641cf1003187868078c07e604e7019c80ba410420369001d8349c1e1e03ab01bb821ac028d002581f98139c067202e9041080da40fea032d03e8831dc08220a1d05ab82fd417360443084f8209c09a603ab083d83e4c1a4e02f1018c8051c000b01cd02414000e05d2033902738208406c60369006383c34014a0771046e8000c18da01e707018444c0112114f010b80194176a02d5069380fbc07f60d1707b18082c039a01f500124000e05d204e701b18029411ba03f3077882df405ba096f02d08036408fe10a101d5800ca00030019000a80ce410420f8d000b843ec002604e7017483c04089a044f02238112408960305000083cbc006a000503e88000c1dee10970320801640c8e01e700468206c1032082b0416820bc01220031032180e9419ca07ed07b980aa40fee0b1907008405c088200a50623830a40f260d708018c058c03ce07ab03e882084067202e9046e80284053e003105ba8294c1ace0385007f4016605d20ef70320818fc0c06063703d581f4410420f2f027380ce407e60ef1014e80b4c0c8600a700b78016403c6079901be81054087e044301d781fdc011a0819041682a541c120b91061b82eba011b0821019c80da420321015032840166053a02e9019c80fcc05a60ef7041083cbc09ce0091032780d8c0b3608ca8001c3c0421f60013017480064002e0339041083e34002a0001001a800140fa20f2f02258111c089e044d02738042c1d0207b3040c8421c0d7e0efd00f38000a006b0f0d077b818ea000b0f01001a8027422220821000980ba421f60017019c83e34002a0019000083cbc0896044902238113c089a04e704c08237401a607a7038c83bdc0c6e0603031f819040c8e0d490889801641036080f040c820ac105a082f024b8028413ca064301d2833940fda073b07b982c64014a0f6304aa81d94042e02470788808c404660af1004681edc030a0779061f80b6c000a01d6802cc0ba41dee06470226819040f4e1111041083cbc060a044b02238113c09ce033901b180da4014a04d104aa83d8c0442076505fe805dc0f9a03a5043b80164103e0ce503db8209401e7093303f64034e013a00350780843ec00260017019c820841f1a0015000c800040896044f02268139c05d20d27008583bf418da0ff1040c8444c030203630052836d2013b00350780843ec00260017019c820841f1a0015000c800040896044f02268139c05d203f305be80b74053a0d27078683a041fe20d49046e8078c128e03ad03cc8015e048e0051870d810fa006b0f01087d8004c002e0339041083e34002a001900008139c05d2009101b4800d402aa0f0c801ac43ec002602e907808005c0672082107c680054003200010048800d4060a044b02248111c00ae00508048c2064105e08e103274015e0f5607a7041080ba41e5e04e7019c80da402a604d1043a8232c1f620c2105168079c093604c704298101411260ff5054180cec0f920e008028c0ce421f60013000b800641e02082107c68005400020035022581124089e044d027380ba41a4e010b063b83bf418da0ff1040e8206403ce1113006d8464c007f11db020f836b2006b02e901f980b74053a0c77074080eb417e90001822581124088e044f02268139c05d20821019c80144012211110000800d40f4a061b030f818540c4e014701b482c641036082f06708062a006b000103e8801440122111102258111c089e044d027380ba40672003f03d5800d416220613034881a5c188609d500b182d6c00ae081b040c820ac105a082f004780e9401e203ef016280af40d320b750023803d406de0bd3008082c64043a0c5f06c9833940d160097866881fb2011f013503484015e1042036301b480cb415fe068b017980d2c008a100c801ac014401220001001f81eac0fa21111022581124089e044d027380ba40069) (ReplayFast.packedGroup 2 0x875040f83fd406220a31042983e2c122d001981f980026053a02dc8001c00040672082107c6843ec002604e7017483c040f5e07ad03d88000c122a09570185823dc11fe02fd03de81eec05f6081303a88201c120a036301b48031c00120fdd079883cb41e5603fb025d812e40eda009b046e80b5405ba05a3043c81684007a096907a282abc0132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31827380ba406d20363000c81be40c5e06d707e880b5405b603fd03db83a84074a0877040f83fd4158208730240800be0b92038e8012c139c06d206f9034e818bc0e1a) (ReplayFast.packedGroup 0 0x37806c8014c1f7e07230016c1d8c0059))))
def a21 : List (Nat × Nat) := [(0,0x30415209904402000f2028), (1,0x304152099044021c100028), (2,0x10007883b81d80e805801e40d2049), (4,0x6c03541700a004c8258110085), (10,0x2bf04001f00f107083541900b8050026412008804381e00d006002b810406a011), (12,0x7083541700a004c8258110085), (18,0xf807883901c20d406082f01700b4058029c1480a205002300f8078), (22,0x880240060025010004401c008), (23,0x1e20ec06803341940c406082300e2041), (24,0xf807883841900c105e02e01600a70520288132096046022010a07d03c01a0030011), (25,0x3bc1cc0bf05b029c10c084), (26,0x7883841680a00440218068010), (27,0x28211808802d012007d02c015408203801a80c004001900a0044010007), (31,0x4001fa0f807603901c20d405e02d010007c03c81d00d005802a8110070014), (40,0x17c08003841b00d5068028010007d03a01b00c003c), (43,0x17908003841b00d5068028010007d03a01b00c003c), (44,0x1de0bf05c02d81520a70440218108028), (71,0x1980c805a01f40d005802a80d0022008), (72,0x7883841820bd05002200f8010), (75,0x7083681740b805b82701320940490228110018), (121,0x1c20da06682f01740a004f025012408a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd8000843ec0896062d03178000c19720719032f80ce410420f8d036282ef418860ae1040280c3c089a06d7078081a74089e001700098139c05d20fd100068003c1fc606f9001280da41032082b041781c34007a03ef01fe80af40e020ea105ba831ac008e08d7002181a1400e20cf0801ec18bc0dae0cb907e88197c01e20d3b037283f341a810025831781b5c19720fd1032f80cb40d5e0045003982f4c1ab203ef06d081bba001f062f036b832e41fa2062d038c8197c0d8a0bbd062182b84100a04e7017482084067203f3077880a740dca02d30397804bc00960025040c820ac105a0a9505ba834ec02560fcd037782c640206000f00664009605d202d302738237406c6097703b882f941a11000d887d8112c0002062f022681b5c00060cb907e8818b40e32065f019c820841f1a06c505de8310c15c20805018781124089e001700098139c05d20f01000c83f8c0df20025040d820641056082f0386800f4163207710044815b40b26006502d08286c18160ea101d281204011a03ef016781c0419de0c6b00068010c0d09008d827380e9419ca02e9016e834ec0f6e038f02cc824d2011310fb00098139c067202e900008000c1e02082107c681134089e04490225832e4100a030f00128206c1032082b041781c34007a0b1903b8800640df2069d00f583f8c0c5e06d707e8818b40e32065f036282ef418860ae1046e8005c05aa02db01f780ff40f6e07010750831ac074a004303428003401120b7f02ba815ec071e0ce506a2815cc073209348044c18bc0dae0cb907e881c3407fa0ea101d280fbc0cbe004d01c780e2419ca0187021a81fb40e7602e1014780e6409020793009c808c4047e0fd48026c04bc181100438009843ec074a044b0317811340dae0cb907e8818b40e32065f019c820841f1a06c505de8310c15c2080501878113c002e04e70174828f405e606af0021835640dde0b8d02308110415aa0403068e400f621f6044b019c8004c05d20cb9000c81be4089a0fe3031781b5c1fa2062d038c8197c10420f8d036282ef418860ae1040280c3c089e001702738013414360ea101d28014c07de02cf0380831ac007a068500388003419dd0053845f822341809004d887d8112c067200130174832e4003206f9022683f8c0c5e06d707e8818b40e32065f041083e340d8a0bbd062182b84100a030f02238113c002e04e7016a80b6c07de03fd03db81c041d420c6b01d2800f40d0a0071018080d0c0fda0ce50201804bc17e20799008d83f4a007b10fb0225818bc089a06d7065c83f440c5a0719032f80ce410420f8d036282ef418860ae1040280c3c089e0013051e80bcc062e031903578355c006f004306ac4009605d20019037c818bc0dae0fd1027380d8c0ee2002503e681ed40f9206e5016d83f6c0063006506054009605d204e701b181dc40d3a0019037c8444c0c5e06d707e8818b40e32065f036282ef418860ae1046e800940062056d0032825dc01460a1b006b80354006d) (ReplayFast.packedGroup 3 0xf0d00f180fcc0672082101b18029406d2030902248113c11ba0289014380a2c189602d9046080a64212608d5065b8009421be0e1b0123808341526004380fc8354a004b08550273821d40822081f059e8383c104a0ccd01a0841d417de0c708007c0fcc09ce02e901b48237418ee0875020882874213e0443041381fec1082000d0166805bc12ee1205010d83afa001b0c4b016c8000e053207ec8000c43ec002604e701748208406720f0100008000c001a0f51048a80c2c1e1a0cb9040b8204c0ea208dd01fd812ec0972036301b4821a4065e00c70638839e400b2009b017980d2c090605a102f080b541d52058f02c38424401320b988006c000c000200130174843ec08960cb9000683bdc0c99))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b80f38058c008f00db05c840096050a028301748139c1de20cad009780c1c089e0f0d041080ce4001e00250022c05bc024d0025814280a0c05d204e70778832b40f32) (ReplayFast.packedGroup 0 0x32c11a408ea0c7707e4810fc03c60415070d808dc04820b9300898037c1b1d))))
def a22 : List (Nat × Nat) := [(0,0x1820a904c8220100028), (1,0x6d035417409e04c825412408a), (6,0x3681b00d505d02e014009e04c8258114018), (7,0x7c03c41c20d506082f01700b0053026412c08a044821810808003e01e40d006002a012406a011), (18,0x7c03c41d20e106a83041780b4054828813209604502241000790300150092011), (24,0x6402400d005802a81340920410180064022008), (27,0x6402180d005702a813c0920370130044010007), (30,0x10007c03c41c20d806402e814009c04b82180fa07803401800aa011), (33,0xd8061825810c08403f81e40ee056), (34,0x4001f00c105e02e01600a004001f40f206802480d4032011), (35,0xf806402000f207403401600aa0500268124070008), (37,0x7c032010007903401540a004d02480e006a008), (38,0x32012006802c015409a049018004401c008), (41,0x8003841b00d006682fc1740a004e0248114060), (50,0x2000fc07883b41d20e106c03541980b00550298140090047022c10c08404001e40d8060028013409203c01a80c002200c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2321 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2321 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2321 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 39, outRef (192+i.val) < 2321 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 231) : outRef (i) < 2321 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 231 → wantedMask (newAt (0+i.val)) = get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 231 → wantedMask (newAt (64+i.val)) = get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 231 → wantedMask (newAt (128+i.val)) = get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 231 → wantedMask (newAt (192+i.val)) = get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 231 → wantedMask (newAt (256+i.val)) = get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 231 → wantedMask (newAt (320+i.val)) = get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 231 → wantedMask (newAt (384+i.val)) = get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 231 → wantedMask (newAt (448+i.val)) = get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 231 → wantedMask (newAt (512+i.val)) = get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 231 → wantedMask (newAt (576+i.val)) = get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 231 → wantedMask (newAt (640+i.val)) = get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 231 → wantedMask (newAt (704+i.val)) = get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 231 → wantedMask (newAt (768+i.val)) = get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 231 → wantedMask (newAt (832+i.val)) = get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 231 → wantedMask (newAt (896+i.val)) = get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 231 → wantedMask (newAt (960+i.val)) = get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 231 → wantedMask (newAt (1024+i.val)) = get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 231 → wantedMask (newAt (1088+i.val)) = get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 231 → wantedMask (newAt (1152+i.val)) = get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 231 → wantedMask (newAt (1216+i.val)) = get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 231 → wantedMask (newAt (1280+i.val)) = get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 231 → wantedMask (newAt (1344+i.val)) = get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 231 → wantedMask (newAt (1408+i.val)) = get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 231 → wantedMask (newAt (1472+i.val)) = get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 231 → wantedMask (newAt (1536+i.val)) = get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 231 → wantedMask (newAt (1600+i.val)) = get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 231 → wantedMask (newAt (1664+i.val)) = get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 231 → wantedMask (newAt (1728+i.val)) = get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 231 → wantedMask (newAt (1792+i.val)) = get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 231 → wantedMask (newAt (1856+i.val)) = get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 231 → wantedMask (newAt (1920+i.val)) = get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 231 → wantedMask (newAt (1984+i.val)) = get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 231 → wantedMask (newAt (2048+i.val)) = get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 231 → wantedMask (newAt (2112+i.val)) = get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 231 → wantedMask (newAt (2176+i.val)) = get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 231 → wantedMask (newAt (2240+i.val)) = get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 17, newAt (2304+i.val) < 231 → wantedMask (newAt (2304+i.val)) = get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2321) : newAt (i) < 231 → wantedMask (newAt (i)) = get4 s23 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7682
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7682 < 231 := by omega
    have rr := routeEq (i-7682) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7682+(i-7682) by omega]
    change Replay.Sat f (wantedMask (i-7682))
    rw [ne]
    exact good _
