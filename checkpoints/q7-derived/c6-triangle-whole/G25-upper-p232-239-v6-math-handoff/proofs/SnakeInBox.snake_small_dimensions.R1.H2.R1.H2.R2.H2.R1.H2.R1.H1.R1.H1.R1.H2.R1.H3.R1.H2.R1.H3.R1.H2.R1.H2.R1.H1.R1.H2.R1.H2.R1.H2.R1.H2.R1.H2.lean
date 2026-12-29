import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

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



namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x24c0937303892d24e8c1324bccf924d0c0b5e117695d287952c4c79f5e0d7685d2461d158c5772b785585ded7725d9d7615d20a4d5d1c2562c942532c91746059ca510594a4c0588a49130575e5d157441eac7ae09107ad1eb02431928158055c2af0ae42b10ac021c07d01f504fc139 else 0x4e6141e4dd91e64629189477d1eb47891743f34fce3f3d7a95ea17a65e597905e2d7825dc17523f957a55dbd7513ff4dc036fcdc23e817a45e2576e5d40d1e3480d2d34b0d303bd8f8e5e797885ddd76d5d8d74f3214bb73a74f9b3e50b002c2ce632c1488a22548885e1976b5d3416c) else (if page < 3 then 0xf603d60f503d20f3101e40610103ff8ffc3f98fe23ec4fa83e5cf8f3df0f153c10ede3ae8e653854d5532a0c9330a4bb92cccb0d29649ca22607b9195059b0ef82c1097820105bc11358e56475cd56fb581559055496f55ae53fd502540635e9564337939e557d55e48fd1ed537119e else 0x1acc6b21ac46ae1ab06ab1aa86a81a9c6a51a906a21a846a01a7c69d1a7069b1a686991a5c6961a546941a4c6901a3c68e1a306821a0468019fc67e19f467c19e867919e067719d84561150453114844c110c43f10f843510b44261094420106841910544030ffc3fe0f783dd0f703db)) else (if page < 6 then (if page < 5 then 0x2f08bc12d70b5a2d50b512d28b492cf0b382a70a972a48a8c2a10a7829a0a65298ca622984a6023b08e523808de23748db23548d423348cc232c8c223008bb22dc8b622d48b222c48ae22a48a822846d81b5c6d61b546d31b446d01b3c6c91b206c61b046be1af46bc1ae86b91ad46b4 else 0x4e015d853792324865216463517345e11153f80fd82cc8e712cc4650221487d2204afb33d4af41824a212880ca33288a1d096424b056413e04ec1415f84fe83ee8fb73ed8f3b3cd4f3439e4e7639d4e483918e243598d613574ccd3314cac2fd0bf32fa0be72f94be22f70bd32f34bcc) else (if page < 7 then 0x3e417d316814cb1800cee2fe4b6c2ac0d8c3d3c6e43dccf063b54e863e68f993e6003f393cff83fc0ffa405900e5f757d85f457d05f3d7cc5f2d7ca5f257c85f1d7c65f0d0080074cfd368516a1e60dfc5cf15685ccd6aa540d7285c7971c50a97005a9967f4e8967d5b696d84db565f else 0x480115d457109a5b588802208f18377c3790a5c1cd05e817d37f4e000c5c3150c7433b3164ea6316cc5e0e2817909a9581561146b52b95945c452d8471520c55614185c341d63be94314ad91b046a54ab46ed2d259b96885ac126e5f6c14710ed0211afcf645f546e50060121499c57e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1198f4d07904d8533950930fc5ca4f94f855f64c1601781e53d880613aecfdb5f70ec83ca8bc72f20f742db4ab133bcbfa3634e503a1ce882db8ab23638cf02fecec529b8a6f3cb0f055bd955c179c27d27c421118d0a411e9921048951cb46586b61add15a458d164556d1685bf541a else 0x2bb422c1618d4128e818a473d4da0a3429f4dbcb34445805a3650aef296cc603be431a28b862d09b484f2b7cddd31688503704d1c46501d90418d163f0040a0f8c6873ef0cca2a280540e88dcc00b80e93694d0c0d2435e05c8d873e0c24e3f216123d8c3855f58a103e194ca2951181) else (if page < 11 then 0x35056534cc2930db84c4365426e28c4cd527f82a22b04bb048e4f393fdcfb93ce806701300910ce4c915450b1446196bb4e190374fd5298455902329756e64a18d84552037c5780b0928bca263ca49c5342cfca2114b5f018cddc119c6e63af890727589d722651ca30bcfdd0e9ce0f else 0x93ed3f4542741006303850fdc30c02a60a583a63064fcb0188fde27b0f4555b94af2c554f704bcf9140bc06a414158d5ad93395351408575d06553e8fd53f516d25c617df535431910e4bbb48e923e3374fc93f1d575061c3763fd4d375f50053167c7a130dc34218a827809c02e8)) else (if page < 14 then (if page < 13 then 0x24c47a433dc39132614c64fb03952e4ced418e02ac1e6d16108bc38612c55ee09353731e789351320a3e21c00f249f5337465c0aa020d52d2648e3807a408413fcde937a941731497c43f188535488b1234bcc4939680cd3fa912901b53d60ab4a1800d41974a343163278c5d3cfc01e else 0x242c4ef13b826f146c2ff29c553c14109761ce50804b4c98143805021434503443452414bd3d224282eb15e0dfe37e4c8e42953b9497c5330b942fd135548b128c49c5040532048d03a1d8d0ca2c88aec48140fd37a0c5532e051d50f45de14781a914a4f4a50dc52503080bd008c05b) else (if page < 15 then 0xbc829543381a4403100b12981892be811a12404dc22485610bc509e14e8365364c77114180470eac30d0d590af12f44bf12f90aa33e04fe42e486642a4078430c51903b80c4026c52113ccaf544b10d714c49820bf947114c10f5154095224c8080572808603f00d50e1c97d0328993 else 0x2e8ea33fcd05d541c3211c1073c1cec8541c1904b4d18f561d55326258436b4ca90862ae8838030c95702c8955247c32f25807191c6c0a3345072b25fc61918ad013268850e260c36413e84f90214082136c35b0d6852612845ee44040b31c9471a0b2439316104840cfcc8c1dac2c8)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x263004314882fa133c4de156456b01205110b2c76a13243881c701a50c0007b407422a07bc4cd427448542e031212f093b16285880c240870b28362221c9d800e80490d4c30a14507274068bff0eccc14417095928a0c3441b81081be897937141bd033c59e44290540ca874c2ff8980 else 0x1cbc7cf034108524fcb961fc9546093cdeb4c000bc567d3a73da00b61bf53061bf84e9139c87b21d90b717543c4271087721e92c617d546c18d887f21e4c6a1be05dd29f4c2d02dc04e21e0b9b3d9c0c72e38b850228b861278b822dfcb7b30e0ba42df131a1400c540dd4052035c70f) else (if page < 19 then 0x385ce011c154d913ed5851c909c81e2050c32010ac1614c7d43acc6231ec03731f0d0f34403304c1c96c221088c1c5076f0cd8c3d25b431f13dc4f64284b9d134cb80147c4f40e80b842e04b832df495d27012a821cd4194e3d0412dd144d249c92a1d20864214888e02d48361c58f5a else 0x13448515130045258c04612003632b9cc874b513bb4ed896242080b825a52e34bc89c34b5935a314c9c113e0c3e13f4aeb245483936f892921c82504184c094108c0a41f505e410d060418d3d81d9112131e85810c301a11d95448432432c132d19a12440981c806ef4a7531943886ed)) else (if page < 22 then (if page < 21 then 0x567528c1d6c86f064808f1554aca2b587522b4d3ee2824acb2b1cbab1d689362b3086c02a42940dbcae4578403c592d341520c042025c02f21202f642b903b2c1d57f141c2e61cc45370d400a41c000be029c91c1f00c8d3060c0f560c3250ea04dd41882f0213913641182ee3d4c0d2 else 0x210887e5b1400059d8e165ea82732cec4781258a640f4c3d110843fd0d1904a4ac50a2011002147404a01c7471e4360fd212090b21cd82e735d0027054c90942ed0ba1e1d0a059890a70395089440c8743454b872dbd4a7427c21624788754f504ce02940a63a900ab1be4327211c05c) else (if page < 23 then 0x56cd4a24bed3f356b974056955fc523971759d56315cfd3d74b21484520131d51d148a445d5304cf554556795ec58b568f59ed71d163128a446971f548d5784d09582526d49a102c42c0f2c3d0104c3da2ff409f1e183f80f5c0e00d3c68a37fc09d0cdc92b0d808400d394b6301cae3 else 0x3ab4f203e74c223e30c230ef0e6952fc20003980f90ed03ad252cfac5cf94e544e15d052e166057454ba52e55cf58a17154b1c10d039ced7397d6b5394d10f5b653825a456df0ea56a25b6d2cd4b2858b0ec058e30915994d1559b57a56a95c3928f52753e453056c84d497164cb55b2))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x53a537d4ab11043a5d65029f93812ec50715b5034b1b74f413fc4f6d34c912e57e09514c0d34c59a4dc441bc7905b5511b5c6d141525493e5b0549e5a715aa41cd36e5a31273523c8f14f6952852213f42f908a019d0e1f38656a739b825c05b825b0440112041ca23449d6dd5c8114b else 0x4c7d4d720fcbc90f85330248c94654a4109577810b38f95154248a70546d517374506643a50ed01d50d24fe53d33da959554a94a6311503c42450f6569cd0538fcd031608675135cb4438f44ca03cc27711ec55f1568ece01c0ecf4cbcd3f451d14830407a0453948d47011283dfcb90) else (if page < 27 then 0x43d72203791cd42d113b4c8d4a352b0bbe20ecf6f3080ee63b88e2b55514e756c14d12e651d2401568511e94dd4d213a951c0ee74dc149052cc2ed46ad3594d8c945528149f4534f7e3de85985c8d50b5b8ceb63b84f7d045d14c5b88fed15e4c035a1039753305995b90ee30465724 else 0x5250f80330cc3a49bcf2f3e1054f29d0ee5548566b43d16720d55302522551d165d4ee29cd7cd43953742e307a2421d0d624751a74be13db4ca4fad30451b8439d0f30e2d51c40b0d0d3cc549c4a994993adc843318d0724c103cf0318d350e0cf821330cfe529149759a81185b5d600)) else (if page < 30 then (if page < 29 then 0x439108c58d96e7456540b52a01e601cd2f74c790d30eed0534e6949150356010f34f47450cf7944012c957550d14354d7f44b52c0444d0f843f4f7b31d81154480c961e58092185c0ed1860a6a2510ed01e8d0093ef8f3745114144260b430d1cc682ba80dc15b95b53b7d65c4ca1520 else 0xe309c7451529f4e1c0ae0718c3c253494220e8c773818c7831e546e0e493e141690fe3b64edd164568640a0d78423942c32d03b844ace1301dcf2d3ddccdb3fb900d3d0cee04528da034f93f65bcc1ed07a0b3636291c70b8c9683c909332dad1224a9c6854a8d308438cf364c05401) else (if page < 31 then 0x4e2039d4a70c690d34c5100700df37bcdf337d40b025309500d0d400414929341b15a94f700e11894594365c84d42d4af04300114164924e3c84c2630714b20e08e9f31ac6c031d48dc436c6450e3547e4b992dd31853a444fd37154bd2f54bf8c274f8cf2e4a5166757dd62f11a0cf6 else 0x112f13690dd42d90de0d7012901f056d0444d9b3660d020bbce3238cce3a38995ff35bd40202fccf3317068d253cc7f362c59038ecc6c0de95964b556714fbd4110df4ada03615774fa13e602bd3dd4f7883c1340e2500ecbe0)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2f38bcf0ad4c6d0ef44e41bc4c682f40ace6134c6c2c65500505d0f432acb202c7c515519c96f0f80b9661350426134c666134e7516e06ee16a026b3258e86126400014590f21460887145c976110497c2f443c131c06af4d805b62e4c44213784fa1ac53471ad46b211f85a71ad06b0 else 0x147984d61346e3613550e2fb984d12445a91bc11290e4852109c984d37d06fa6134be24c145271af831e2e304f95a946f32d2c6b3125831f1bbc4ec4c7184d53d08bd514519813d534a01f184d2ccc3eb126837f139849859c4ff422f05b222c8b9f2e8c37c43c4079613534b143cc2d) else (if page < 3 then 0x467052f2d0c410545984d613584d613584d613584d613584d613584d613584d144c8860ecd379613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d505984d0f9184d136c500449984d613438a14813494d30e5e34ad84d1c0c99e else 0x613584d613584d613584d613584d613584d613584d2e7584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d61343f1613584d22414fb6134511512c8890f4137d317834e317c43f2e703de613584d613584d)) else (if page < 6 then (if page < 5 then 0x613584d02bd84d2cf984d138584d61355102cdcab02bc984d613584d333984d589916f02e0aaa6134c5d0ba951313f04fb145184d2ce184d613584d35c02ee408184d318039d144912e144184d317184d613584d613584d31e984d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d6135097613584d613584d613407a10c984d613584d613584d613584d613584d613584d613584d511d84d0d0984d0d7584d25f984d613451f13d184d613584d613584d613584d613584d0bc584d613584d613584d613584d613584d613584d138984d138184d) else (if page < 7 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d6134b9e613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d21f184d6134aa8613584d613584d613584d613584d613584d613584d613584d613584d613537f613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d) else (if page < 11 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d61343dc613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d457984d613584d613584d)) else (if page < 14 then (if page < 13 then 0x613584d613584d613515c613584d613584d613584d613584d613584d133984d61342be613584d613584d613584d613584d61340a8020959f27d8ea8078d84d14dce7939e9488331584d61348a6613584d613584d6134425613584d613584d613584d613584d613584d613584d613584d else 0x254c5251490268154c2fe2afd5b014f09c31dfd0ee4d149dc454c53a151453b45f855c15a144625482eb16d184d399ccfe445942d4b405670b8c2fd61354fe12fc4b8520456c61350aa1ea513d2de4b4749d80fa3980cf034a055552c061c155c1a5159984d52a455e03040bc613584d) else (if page < 15 then 0x6134290450419e41f107b1308183613411712b0504236584d0bc110f15c8367380c7b714f80440ec430c0d5912013644da613511b35a453644b08ad446807444d855103ac0c3026855914a984d467514a15a89f10bf14e215a5168162184d613408058f008503e40d40e2c9cb03249fc else 0x2e4f1341990cc55e43211d287931e488ab1d3184d4ef8fc61e6d39e26b836d4e890f72c2887d03089a402c09a2259c32f26b475e1d800a16134771273065619a908327ac54627bc36514c85310210081140c35b0d6855d12f462c45c80b11dac75f0b1839817084a06134cfc1ec42c5)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x276804115682f913c850716445a301145490b207b0613438c1d8819f0bfc077613422307a584d44384a144ac311136098717205c60c200860b1c3632378a2500e00460d4c309153076d4228c6b0ee8c85432c9a629d4cae43701051d009c638d41b703385dc45ed0c30ca879031a89cd else 0x1dd4813033d0f6262cbf820d95b8613584d2ae00bb584541b3f600b41d0d37c1d1451b14648c422fd12a184c3cd28448c0230d33818cd4dd19c88c72308cda1cf861b2b2cca202d404b2304bff3f5c0c62fc0bf90228bfb12ecbf52f8cbde32a4c082f7d39214e4cd60dd83e30358755) else (if page < 19 then 0x4064e6f1d2d84d14cd84d1da8a151f34544613511d170ccee4574cd033b003533b4d8036043304df89b9233184d1d847b50cd8ce726e831d14b452e4448c0113dcbe4155852c0ea8bf72fb0bf62f849aa283584d613548a500d0b12f5d4bd25c49731e308aa22948d502cc87a1d6cfca else 0x13cc89852f804326d584d12703642cfccf74d1942f50a89b461340b626d984d4da4a104d353d13344a0e14c0cb214d4b44258087e613497222e984d4340c7842c8c7943ad0cd42cd0cf434984d1ea919033ac5bf0c2c19b1ead4b944f032c13b520b12b40971d987354c393916134733)) else (if page < 22 then (if page < 21 then 0x58392fd1e848b7063008e1634b1b2ca47982c994602958b1c2c5d84d1e809822c748b4029c28f0dc184d594984d61353b953d584d025802d223c2f5447d0ab61355f114fd84d1ddc56f0d400a21d180bd02949642010cfd322184d57d43250eb8505434c2ef22591a742d82ec3f0c0d1 else 0x4de184d0f6c3e50f8984d254584d613448f12c984d613584d613584d0d290ba4c8d113010802049044bc1d8c764452d84d12791231df02e5378c0250538950613512d1f311115b65118038d0fa45d984d3618be52f4951d444020f25988be61344f0028c0a43c500a91cfc3272238058) else (if page < 23 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d2add84d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d) else (if page < 27 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d)) else (if page < 30 then (if page < 29 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d) else (if page < 31 then 0x613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d else 0x184d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d613584d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xfe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02f9d84be7611f9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a6e12f9b847e6e1119b02d807c03801b80c804c016e20310148047880c405e011e203101780a7101780a40232f096cbc2532f08fcbc23b2f088e202f015809e5a111ec05e02b005eb01780b4057780b405600bec05e02d015ca42239c06e027003e701b80bc04fb80bc04e007ce037014809ef014809c00fb80bc0520278403e01d008c7c23b1f088c742230807c03a01bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802eb80dc03e017ae01f00b801f700f805c00f0807402200d9a02d00e80366807402200db403a011006da01d006802f1014804401324052011004c9014802400f48044012007,0xac00a920a640a360a0909db09ad09800952092508f808e208cc08b6085207ee078a0774075e074806e406b60688065a062d0617060105eb05d505bf0592057c054f052104f404c704b104830455042803fa03cd03a00373035d03470331030402d602a9027b024e022201f401c60199016c013e011000e300b60089005b002d0000) else (0x14209f04d825f6c17609f04dec826412e0959904b82541136e09904b821e7c132097043d8824411a089c90548264113920990488226a4132089043c081f40f20718103f81e40e30207f03e81c6fe17dbf85e6fe171bf84eefe137bf84befe12dbf847efe1118103f81ec0ef7d0b8df423f7d088c081fc0fa07bfe07b03580efe81ec0d603bfe07d03d80eff81f40f606bbc85c6f212fbc847ef2111ee06702b80dff81dc0ae037fe07703380dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee214fb884bee2129b8847ee211db88446040e2069018fd03881b405bf40e206d026fd03881b40d70207903881a7881a4092029f207103480a7c81c40d2049e206903380a7e817409a01dfa05d02d8076e816c09a01da784be9e11fa78446b812408e007,0x939090a08db08ac087d084e081f07f007c1079207630734070506d606c006aa0694067e06680652063c0626061005e105cb05b5059f05700542051404e604b804a2048c047604600432040403d603a8037a034c031e030802f202dc02c602b0029a026b023d020f01e101b201840156012800fa00cc009e0070005a0044002e0000)) else (if page < 3 then (0x17409804800e8030010ae04c024005c01800856026012002c00c0042a013009001400600213c0980480078030010808207fc0fffa07dfb03dfc81e7dc0efea075ef037f681b7a40d3ce067e5032ee8177640b3aa055d1028e48126fc07f72039b3019d880c6bc05f5a02dab015d480a69c04f420219d00ecd806e5c02f220118f007c680362c0171200987003c28017ec1d60db05dfe83ec1d60bbff07e83ec1d70107c83d41b3f20f706b82dff41da0eb056fc83a41ce0a98083841ba0d9fd06e836c19bf20d90648267e41c20d904cf083641ae099be05e02ec1640aa04d00ebec17e0bb055fb02f81700b7059025806d7e0b7059825fac1760ad055f582bc15a0abaf05682ac117620a90528227a41520a7052f382a414e087,0x8d10888083f07f607ad0764074e07390724070f06fa06e506d006bb06a60691067c06670652063d0628061305fe05e905d405bf05aa05950580056b05560541052c0517050204ed04d804c304ae04990484046f045a042b03fc03cd039d036e033f031002e002b102820253022401ce019f0149011a00eb00bc008d005e002f0000) else (0xf805b02600f003600c7802d813007001b00638016c09803000d8031740b604c00e806c018fe05702600fc02e00c7e02b813007c0170063e015c09803c00b8031e00ae04c01c005c018e005702600c002e00c5d02b813003a0170062d815c09801b00b8031fc0ac04c01f8058018fc05602600f802c00c7c02b01300780160062b01300730160063c015809803800b0031c00ac04c0180058018ba056026007402c00c5b02b01300360160062b815809801700b0031fc0a804c01f8050018fc05402600f802800c7c02a01300780140063c015009803800a0031c00a804c0180050018ba054026007402800c5b02a01300360140062b815009801700a0031580a804c00b0050018fe04f02600fc01e00c7e027813007c00f0063e013c09803c00780313c0980398078031e009e04c01c003c018e004f02600c001e00c66027813004c00f0062e813c09801d00780316c09e04c00d803c018ae04f026005c01e00c56027813002c00f0062a013c0980140078031fc0e004801f80c0010f807002400f00600087002400e60600087803801200700300043801980900300130021fc0ba04801f8074010f005d02400e003a0087002e812006001d0043f815c09003f00b8021740ae04800e805c010f005602400e002c0087002b01200600160042b815809001700b0021e00a804801c0050010e005402400c00280085702a012002e01400438013c09003000780215c09e04800b803c010ac04f024005801e0087c026012007800c00426012007300c0043c01300900380060021c00980480180030010,0x120c11c3117a113110e8109f1056100d0fc40f7b0f320ee90ea00e570e0e0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908bd0874082b07e207990750070706be0675062c05e305a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce009200490000))) else (if page < 6 then (if page < 5 then (0x3c016c0ae03800d805dc00b6057018006c02ef807002b00f006001678038015807003000b3801900ac0300120059c00ba056018007402cf005b02b00e00360167002d815806001b00b38015c0ac03000b8059740ae05600e805c02cf007002a00e006001470033015006002600a3801900a80300120051c00ba0540180074028e005b02a00c00360147002b815006001700a3f01580a803e00b0051c00ac0540180058028cc05602a009802c0146402b015004801600a2e81580a801d00b00516c0ac05400d8058028f007002780e006000f78033013c070026007bf019009e03e012003de00c804f01c009001ee006402780c004800f66032013c04c024007bc017409e03800e803dc00ba04f018007401ef005b02780e003600f7002d813c06001b007b3016c09e02600d803dc00ae04f018005c01eba057027807402e00f7f02b013c07e016007bc015809e03800b003dc00ac04f018005801ecc056027809802c00f5b02b013c036016007ab815809e01700b003dfc0a804f01f805001ef005402780e002800f7002a013c060014007ab015009e01600a003dfc0f004c01f80e0018fc07802600f807000c7c03c01300780380063c01300730380063f81c009803f0180031f00e004c01e00c0018e004c01cc0c0018f007002600e006000c7803301300700260063801980980300130031fc0c804c01f8090018cc064026009804800c7f02e813007e01d0063f017409803e00e8031f00ba04c01e0074018f005d02600e003a00c7002e813006001d0063f816c09803f00d8031f80b604c01f006c018,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476043a03f103a8036c032302da0291024801ff01b6016d012400db009200490000) else (0x5e8256ec16e0b3ad0548296ac13608bab046822e6c11a08ba704b821e5c1120878b043c38217e81e40ebec0e7ec0d602bf606b025ed03580aeb811c02ff407a01df405a01df407601df2039014f901c80df901b80a7900af2025cc04bc80cfb01b80ced0148096580ac0172c03600b9c02e0079c012007b802400f6007ed4757fe07e03e00fc07c03c7f03f01e007e03e01c3f81f00f003f01e00e1f80f807801f00f0070fc07c03800f80780307f03c01c007e0380183f01e00e003e01c00c1fc0e006601f80c004ce006601cc0c004cf007003300e00600267f03c019007e0380123e01e00c803c01c0091c00cc0640180098048fe07802e80fc07001d7f038017407e03000ebc01c00ba0380180075fc0f005b01f80e0036f007002d80e006001b7002e816c06001d00dbf81f80ae03f01f005dfc0f805701f80f002efe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005de00e005701c00c002efe06602b80fc04c01770032015c06002400bbc01740ae03800e805dc00ba057018007402e,0xc370c220c000bde0bbc0b9a0b780b560b340b1f0b0a0ae90ad50ab40a930a720a510a300a1009f009cf09ae098e097b0968095509420922090208e108c008a0088008610850083807ef07a6075d071406cb0682063905f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 7 then (0x1d58e060e403c81c40d4069dd86affe07903901c40dc06803201780a805001f00ec06002200973831c1700b00548292fe07401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00305a82bf8260031cb0e060e40326ec36183680b5b60d5e0d402a6b03438330099d58e5a0ea03574038b83a80d5cf8e2a0ea0355540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c76b07f01fbb583f00f9cf8e2fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698affda41fc0fc03f01f2aa02181080060025f810007f03e81b80bc03b01bdf810007f03e81b80bc03e01df303581900c70434e80f403e01e00ec05401abf01fc0f4076037017807dfa0f907af783ac157f60ef075f683ac197d20e7053f5839fac1cbce0e5dd06d826fec1ba0dbdd06d832fdc1ae0c7d906b825f641ae0c7db06aeb8357d01780b80590290129ea0bd,0xb8d0b340b1c0a5f0a1609bf098d095b092908f708c508930861082f07fd07cb079907670735070306c406920653061405ef05ca05a5058d0575055d0545052d051504fd04e504cd04b5049d0485046d042e03ef038b032702eb0294023d021b01f901d701b50193017e016901540132011000ee00cc00aa00880073005e00150000) else (0x6d027813809b0456b02d813c0970436b02d81300970436a02701300950427e03e01ea0e406a4e817407f02d80f807603200edf010007d03a016c07601dbf02000fe07a03b01b80bd7c04001f40f407403600f25c06e01f00c005e0260074b007803001680a804800c9400e0060029013009001110028008002200e006002220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20030010004401c00c0044400a0030010004401c00c8003f41e80eb05d82b6000fd07a037019a0adfe05f82e816c0ae04f4001c20de06e0340141fc0f007783a81cc0ae8083f81f80f80780383c01620ae05602a0121d00b80548298148088ca055026811c08c045fd03b81d80eb06502abe81bc0dc06d83281350007f83e81ec0ee06f4a00d003001480980117804001e40ec06802c7e03741b40d40660273b81600af055029811da00b0050024411c088d0050024411c08c0444001c20de06c0340141b00b80500264128088e005082781380980484001fe0f6077037817df00f007483981c80c8fc07803b41d40e40667602f01600ad0520233a01c0e3c03e01b808003e01a008801ed81200360086402a01300890430213301900ba04c00e8031d00dda06a0330193811ac6d30260031550014006002554042802800d780b005682a814808cb802000e206e0358134060011,0x12a7126b122f11f311b7117b111710c0106910120fbb0f640f0d0eb60e5f0e080db10d5a0d030cac0c550bfe0ba70b500af90aa20a4b09f409aa0960091708cd0884083a07f107a8075f071606cd0683063905ef05a6055d051404cb0481043803ef03a5035c031302ca02b2024e021f01d6018d014e0136011100df00ad00640000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xafc0900086b10700182aa00a402200a004c001f40e206e02680c004001d008e682f01600ad0550292000f907a03c01c80d806402e0151d58e0617003f81f40e20640280124061550027f20c905802a4148099ed46af03e81c40da066e7c6edbf02000fe07d037017807602feac7032aa04b80dc06401f00c005e0290070012aa012402200a004f6a35781a80cc064eac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0153811abc0e7da8e07ac41ae05a02a74007001a80cc0640305f905b02b806c02ec6c0b605700d805dc501c8064ba60ac0165d305400a2fd82d806d7ec15c02ec6e0ba01d65f0640123448330099ab819804cbf00ac0165f805400a32e02e80758d016c036c680ae0176b106b03500ac054ba20ac05400b00517e81580a801600a38b03901c00640306d907003680c005afe07c03dc1cc0d9cb05702b01571c02680f004001d00d00523805c01e007c03a0140064a009203801800a404c02497812805401a00700300177103b01780b0057023005a3e07603701a00ce04601347c0f405e02e016c09401abc05782b415208c045e802c014009b048822f9c1700b005482901116e0b00548290132087d505b026006c018e505b026006c018b604f026012e086b605702a014e086e605702a014e086ea05d02b81580abe605b02b814e086fe07e03ec1d40dada05d027813809b,0xfe00fbb0f960f570ee70e9e0e2d0dad0d950d4c0d000ce80c840bea0bab0b6c0ad20a860a610a490a1709cb098c094d0928090308de08b90894086f084a0825080007db07b60791076c0747070806c9068a064b060c05d005a1054a04f3049c044503ee0397034002f702ae0265021c01e001a40168012c00f000b40078003c0000) else (0x2e008003c81c40dc05001800a6e807c03c01d80c806002f013006802200bbf40ac05401c4062011bc02000fa079034015c0713605b01d807c03b01c00dc04d1002800c003a0110070023a01700b005682a41110007e83b01d60dc05802b41491c02e008003a01a0066e01f00f006e02f01680a805200cf405e02dc1640ad05482532e02e815c0ac015db828013e099044021776155023c05e02a00f806e02000f80380090007f03e81d00dc05e02680f8077d58e0617004001f40e206e02800c00538d016c0ae054009fab1c0c2e00e403e81e40e206e02800c3ab1c0c2f00e403f81e40e206a03201637017807c030017809804001f00b003af012804001e40ec06801800a404d7105b02000f207602c00f806e016dc03e01d80c005e02d01200380197c08e02000fa05b01d808003b7004001c40ce05001780a6f807f03e81d00e206b01e5c00fa07103701a00a00308f82000fa05b01d808003b7c04001fc0fa07403600eef008003e81e40b005701bec032416e0a004c821e5003701780b40520089600c005a02a00e8016f007f03e81e4092037e7e0fe07801f80e174813c09000f0042e902601200180085d204f026003c018e7e0fc07801f00e1c00d505b018006d69c16c0a801b00a358955023c0d402f015007c02000f807401c0048003f81c40ce05e02800f806002f0074001f40f407403881b80d806802800f3901a80c8037017809c02400a0025001e00c004001d00d004401c005bf02000fe07d03b01b807c03bbf01fc0f2071037017807c0378f017807c03b010007c03a00e9701b806e03001780a403e00e88014004001d0088038016008db05f02f01760b205500eb9f1c540d40669600ec06002d0120074017ac41e0070fd07c83a01c20c905c6b103501980c92e03881b807c03701780a401dd5cd632c03e81c407602f0168093ab1c0c0fa071036819be41ce0b705802a41498d8ba20ae05400dc04fb00b70500264122087,0x164615e21558150c14b5145113fa13b1134d13031294123e11ff11b6112910b910390ffa0f7a0efa0e7e0e0d0d9c0d2d0cc90c720c1b0bc40b6d0b160abf0a760a2c09e209980959091a08db089c085d082107e2074806cb064e05df0570050c04a8044403e0037c032602f4029d0278022f01fd01990181012a00de009500490000)) else (if page < 11 then (0x18d0aa80b604c822410802f0138012000f207403881b80b00500148047f81f40f207603701a007c03b01c5f023808003e81b009a02000e8033400f807603801780b40520260075540b0817807c03b00f8074023fc0fa079037017809a03e01dee01f00ec05e02d01480380197f04001e40ec07101800a404d7c0b705902a413208701b4a00f206701800bc0520249601f409a03001680a40192802480dc05e02d014eaf07e01c40da066016e682ec1600ad052022fa083c01c007003073f07f03e00fc078e7e0f807801e00e1abc1c0073030756381955025c07103200f807603001780380092e03901b80c803e01b80c005e02d0090038009d58e0655409701b80c803e01780a40220048f017806e02000f806801d8d015c0a804800c7341780b005682a81533a05d01fc0fa03e01d80c8055c20c9050026412c0878003f41d60db066ec035416e0a004c825b781ae0a004f827011c08a0427e83ec1f20d905d82674015a0a9050024411d9a0ad046821a2810c084c6c5d1077026411c08401b00b8058028ed610007f83e81f00ee07303781adde0ae05602ac11bfa0db05f02ec16409f01d4001f20f407083241532e03700f805e02a014803a000ff07d03e01bc0d605f02dba01bb40e206a03480a6e208003c81d80d0030014809afd17441580a8012eaf07001a80cc0640305d204f0270130090010c001fc0f207403701a00bc03e01bf0307801c32e04e817407301f00f003e01de005f82c4158060016756381955025c06e03200f806e0300178038009d58e0617c04001f40f40740388198079740120010ba009800c76a2d381680ac054ba009e00f5d02d3808ae916a4045748b4e09e011007be01e00e406402e01600a90520222000f207603881b80ca05001c00c35881cf2e04b81740ae05601b807c03000763405b02b80fe03f,0x14f91486141613a7133612c7126111ff119d113910e3108c10350feb0f9f0f560f170ed80e990e670dcd0d350ca80c510c120bc90b650b1c0adf0a960a3309ea09a10972095008d0085d082107cb0781072a06c6067a061605d7058b053f04cf04aa044403fb036102e102bc029702580233020e01e901aa013a00ca00b2003f0000) else (0x480110060024010005002400c0048003e41e80c90548267b583f01f0081038f5033019609bcc065827012008d04265c09b02e816c0ae05400e002d9701740b604f00ffab1abc0e70007903b01d00e206e03401400700309601b007603001780b40199701740ae056027813803e01800800199701740ae056027813806e01f00f00640300076b10bf035010007f03c81900bc05401f00bfb51cfc1e0070aa812e037019c07c03001780b401c004dd8073aa8023e820fe07001f80c10007e83d01e00e406e03301780acfd07c83841bc0d005065c09d02e813c09c01f00f006402ac705b02a014f74007602d0128074036006d6207903881a80d3900a804c025c112084eac7032fd155025c0ac05401b80c803e01800bc01c004de06a02f814009f04c8238109fa0ed07302b7841ba0d6066f303341780ad0548247981c80cd05d82c015a0a4f906d0364133740b6059f7039017c0b005782a411c084ea07202dc1520a7eae072ed47410396d03581a9d40e607276839ffe83981c80bb05802b41491e01f00ec04001f00e805801d9781740b604800cc0219781740b605700cc05d960bc05802b414808beb06682f01600ad054822f9c17c0b805b82c812c036ed46ed07801c3b51abc1e0070ec07282f01740b005702b6800f806002000f806802c0110070022d80ec06e01f00e006e03201800bc04c00eed610007703901bc0d405f01f80f1dac1fc0fc04001e40ec06e034017807c038ed4741357f4008f01c80bc05401f00dc04001f00e80380097e04001fc0fa06e03201780a8037011007c0253a07703b01d60ca05d00f807803b01b806b1a02d815007f03c81c40dc05e02800f80610007f03e81b80bc03b017808003e01d0075b01fc0f2071037017807c037019005a000fa071037017009a04a01800440197407a03700f807603001780b401c00cdc05001f00ec05e02d010007402200e,0x15a3153414ea14ab147c143313cd138e136912ec12951215117b10ee10bc103c1024100c0fcd0f5c0f130ea00e710e180dd90d900cdc0c790c4a0c1b0bd20b7c0b4d0b2b0ac80a8c0a740a4f0a2d0a0b09f3099d093908ed08a10858080207ac077a074806f2067605ec057904ec04c7042d0395030a027d01f3017600f9007c0000))) else (if page < 14 then (if page < 13 then (0xd6217e06a02000fe079032015005e01fcbc5d109d02e816c0ae05600f807801ae0617e04001fc0dc06402f00f8076037b603c81b80ce03e01b80c806002f0075e026c0b604001e40e805701f00dc065fe0f9070832416c0b005702a41490007e83e41c80d406682dc152099d6212e078019007603701800bc01dac42e008003c81c40dc05001800b75885e01c20d904c82000fe06802a65c05d02d810007f03c81b80bc016cbc5d109602e815c0ac0540032740ba01e00ec06e02f016806b2416c0b005702b41520990436e02800f805e02d0100044017fc0f207101f00dc05e0290075200f20670278124032011fd07c83841bc0d005d82de5803001780b404801d005fe83e41ce0e105682a41293a05d01fc0d603b017806a6c0b603c815c07603700fc700b804d01d807c03a0119b02d80fe07901d80dc04d2c038813405a02900ec7007601f00e804400b6e0b005682a412208de805d82e015a0a9048d782b4152099043dd00b082e810807a030813c07c03c01d808003e01900257e08f017809e03e01d80dc04001f00880133c18a0bb05b82c015e0a9cba1c50b0038010006102a813c0419741e20d1067813009155023c05e02280f804001f007003401355023c05e01d80dc04001f00880123c05702780f806e02000f804758997438a17e06a82000fe07d037013c07dac42fc10007e835418a0bb04001fc0dc04f01f7142000fd070836c17c0bc05d826ae008003c81c40ce05002780c39f169fa09abc1e0070b002000c2055027811404001dd6065d07e83e41c80b005682a75817442580cc05602a007803001576b0bc03f81f008003a01a006f8d8ba212805b02b81580a802480c2f008003c81d80e2057024f56381955025c06e03200f806002f014807c009dac1c20de06802800f8078b805b028013c099042f5638198d0aa812e05b02b80dc06401f00c001c004d806a82dc14009f04ce5c09602e815c0ac05400325807b03580f006002d01257e01b807c02e00a0026e03400f806002f014809801c008d005802b4140099048823b7017807c02f01500a403e01a00b003a740ba03681ac07c03c01d80cae007903881b80d805001874107c03800f0060aa8099048822400c004,0x194018c0184017c0174316c5165515e4157114fe148b141813b2134e12eb1289122711d0117a112310cd1076101f0fc80f710f270edd0e940e4b0e0f0d5b0cce0c780c050bb90b390ac60a6209d5093b08ca0866084e081c07b8075206df0679060605af051504bc047303cc0383032a02d30287021801c2014600e2008b004c0000) else (0x1ac4cba1c507f03501980c804001e40c204f017808003fc08cba57e0e281b80bc04f01f00c005e029010007c023c08cba5540e281b80bc04f01f00c005e029010007c023fc0d804f01f00c005e02d0150038019ac0cba5540e2844009e02f0168080023c08cba5540e282000f206e030813c060029010004401d7e82000fd07883901c20cf05800b00510007e83c41c80e106782c0153ac42c00f804001840b404f010007c023ac410007d03a01840ac054028013c076020d6208003e81e40ec061028013c07002000cf141f20cd05d82a014009d04c824010997c38a0fd06482dc1580a004e826412197c2c00f806282000fe07903081500a004f02280838a0fd07703901a80d005d82dc13e0848003f81b80c2057028013c07602000f8046fc1740150098048018409e03e01b80c003e011d6265d31a155038a0f807202d813c08404001fc0c2050027808003e011e284001fa0f907883901b00d405b821358997caa81c50a7044010807f02f014009e0300100047581974ba01c50b003f413e08003f81e40c2050027808002397c38a0fd07c83c413a099b0047810007f030816c0a004f017808003f97caa811006282000c205e027811406002000e804401d7e8ba21c508003c41a80d004200c405e011bf021010007f03e81e40dc05e01f65d0e285f81f808404001fc0f206e032017807d8d038a10007883501a00ae0480210063c507e83c41c80d404f8274132084d6065d0e283f41e20e406a027c13a099fd06a831413e09d04665f0e285801f008003f81e40c205e0280080023974ba01c507c0380100079030817809e030014808003a0110076b032e8714100079030817809e04c01800a40400110076b032e955038a14e08801b80bc05002780c005e02000e8047f41ac0d4067833417609fe046af2aa02000fe061027813406002000c8046aa01c40a004f01f00bc05a02a0100064023a80cf05f02bc14009f04d58010007f030816009e020008d5400e804401a006cf06682a813e09a046022c109abc25e0e004001fc0f204f01b80bc033f20ee06782bc15a0a904e8213581978c6a17007f83e410007103701b40cc04f01800bc05a02beac7030b802000fa071037813c060029d6065d0e2838419e0bc05802bc15a0a90454600b004501c0080032005e8070235785f81a808003f81e40c805402780fb2e87142e00f807282000e204f01865e31b17e41ca0c504e8264074036ed465d2aa0714100071028013c06002d0100046000fd070833c18a09f04eeb032e87142e011804001c40d605002780e006002000c8053581974aa81c5088013c06002d0100046aa04400a004f02280c0040011004702357858010006102c014009e04501000479f03901c0060ff06783141760a004f8277811ac0cba5540e282000f207103701840bc04f018008002355023c05e02780ec06e02000f8012aa04b025011e02f013c08a03e01e00e006002d014809004001f002756381955016c06e03200f806e03001780a402c00e00400135784b80e406e03200f805e02d014808801c004,0x22c52211215d20a9202d1fad1ef91e791e151d951d081c7b1bfd1b7d1ad61a5819ce1934184c17ce171a16591600157514c1143413c3132912a9123811b8116f10d510070f530e920e3c0da20d150cbf0c5b0c1c0bb90b390ad60a08098808fb08a4080a07970724068a0633057204f2047f03f203c0036a02a90236015b009a0000)) else (if page < 15 then (0xd1065d088038414009904b014009e030014807402200ecf04001fc0fa07603a01b80a004f02680f805a01d0067141c80e106a03401760b7057827410974013809802780fc070030016808003e01100465f0e283c41c20b003e65f0e283c41c20a003e65f2aa0714220030010006402310027813404001d00880380117804001fc0f207403380e005355022004f026808002200e004001b2f955038a110018008003e019008e5f2aa07142200300100074023ac4cbe1c50be03e010007f03e815803b7809402f81700b705902000f207402480d8060029008c4009e04901800a403a0110077141f80e106a032417c0bc05d82dc14009c04c82135887141e20e106a02800fe07d03c81900a804901e00c0052024008eb12e805fc13c09804001fc0fa04f02280f807602000770307202000fe07d03c81900bc04f02680f8077da8cba1c50be05e010007d03c819009a03b00cdd00e283541760b704c824010802100f80472f955029c11006282100dc05e02781140600200088038009ac42f81780a7035010007f03e81e40dc05e02b81500a004f024803bab1cb4cbe5540e285f029c0e106a03401760b7050026410808003e81d00dc05e024004401dac4ba009e04c02000fe07d03c817809e04501f00dc04001f0077703901c20d4068033c18a0bb04e8264109974ba01c505b02000fe07d03c817807c037010007c03a011d625540e284780fe03e01b808003e01d008eb032e974038a11e03f817807c037010007c03a011e407083741a80c5054828013a09904265f0e2847c1740b604001f40f203e01d80df5884780a804f01d80dc04001f008f142000e407083781a80a004c82132f871417408003e81e40c203e01d80dc04201de283e01c00d406682ec1520a004e8264109c0cc6c5d109702b8158072032013c07c0370090044009c507883901bc0d405682a413e09d04265d2aa07141c006e03000f805e02d010004620050022808002200e002eb12aa05e023c07d03c81840bc05402780f806e02000f801358955010007d03a01840a805002780ec04001f00d805c009974ba01c50b0838013c03e01800bc040011eac7033581974aa81c501f00bc05a02000f8046d810007d03c819c07c03b01b80a78a0f807002a4140099042f141e20e406a02f814009f0426b12fc04401580a8028013c040011d6216007c02000fa061028013c08a020d6065d0e282000fa0790308140098030014808002200ecbe1c5078839017c0a004fdf82aa04401580a8028013c040011f1072033c17c0af056821358197438a11104001f40f203001680a4023c00cd05f02e015c09c030007f8019a0be05c02700c002f00fe5f2aa044018a04f02280c005202000f8044009ac0cba1c508003f41e20ee0586af2aa04441c80e004202000fe064030015009e03e010007c022004d620e406a031410007f03c816009e04501f00e0040019002dd009682e80dc04f01f00f007603001780a8052004cbe5fa2e8955038a12e09604a01580a803c81b809a02f014803b58997c38a0e406a02000fe079030813c07c020d5e16104001fc0dc06402780f806002f01680a403e004cba1c50b0035410007f03c818409e020,0x2424237022bf224121a7215b210f20a920451fe11f6e1efb1e951e151d631cff1c5a1b7f1acb1a311997190a1849176e1645157714ed142c139f12f8127b11ee117b110a10700fe50f310eb30e260dcf0d0e0c4d0bc00b260ab60a5f09fb09880908085407fb0788073206a5064205df054504df04040343029c01ce013400800000) else (0x1d58e5a5fa2e8955038a12c06a02f81760b705702b015009904201f407402f00e8012e803541a00c806282f81760a004f826012208e04202000fa06102f0143b583c41c80d406782f80fc078e283b81c80de06a03401900be05c02dc1640ae0540238109c5064031c17c0b805b82c815c0a8d6208003e81e80f204f01f00ec04001f00e806401dac0cba1c504001f40f20610100074033ac4cbe17c0bc04601fe0e406a033c18a0be04001f40f20610228080033ac4cbe17c0bc046018a08003e81e80f20610228080033ac4ba009804001f40f2061027811404001dd6065d0e2858410007d03c808003a019e283fc1dc0e407003501a00cc05f02ec16e09c04c8238109e20e4067831417c0b705782472e974038a0cc064027013007d03c81872f831410007d03c81840bc05002280c005a0290120067c41c80d406783141520a0048e5d2e807141c009e04e026010007d03c818407c02f01079033813c07c03801800bc0520240077883901a80cf06282b4140091f1072033c1980c505b02bc14009904882132f871425e07d03c80c005e02d014eb132e955038a11e070015807c037017808003e01dd6265f2aa03e018a08404001e40c2054028013c08a03e01b808003e004d6265f0e283500fa07903080b4052020cba5540e284781c003e01b80bc04001f00e801358197438a08003e81e40c205e01680a40410007f03c813c06e030017809803fabccbe5540e283801a808003081780b003e010007c03200ed6265d2e807141c009e04c02000fa07901b80bc041ac0cba1c503e81e40c205e00e8067811ac0cba1c507001f40f201d00ce5d2e8155038a09c037017807c03c01780a404001f00e80640098d015c09e01f80df58197438a07f03c818406e01f00ce5f0e283f81f00e4070035010003e0106af2e815541fc0f806782d810005e02780f8070037013008003e016cbe17c0bc04d81fc0f8072031416c08003e81b80c805e02280f806e016cba1c508003e41aa0b703f6b132e87142c008504001f40c205e028008358997438a111070020007c03700f804758997c2c00c504001f40c205e0280114041c08d5e5d008f027813805602a013c06e0200076b032e955038a161070018407c030010007c023c08d6065d2aa071410006101f00dc06002000f8047811abcaa811e030815009e03e01b808003e0110025540e285840c205e02800f806e030010007c022004d6065d2e8155038a11004f02701200300100074023d00e0465d2aa071410007f03e81900bc05402800f804001f00770232e955038a08003f81f40dc05e02800ec04001f0076b12e8071422009c04c0140060020008eb132f955038a03e01d80c005e02000c80468813408a03001680a404001d00a7141fc0f807203781a80d006682f81700b705902bc109ac4aa80d404001fc0fa06402a013c07c02000f807400997caa81c504001fc0fa07901f008003e019cbe1c50bf82000fe07d03c807403397c38a08003f81f40f202000e806402200ecbe1c505b01f40f203e01d80dc06002f00765f2e8071413809804001f40f2030008e5d2aa07141aa07d03c80c004001d00c8046e80f406e01f00ec06002f015006801d7e01e20e406782f815e0900470210063ac425e08003f81e40dc04f01f00dc033ac0cba1c503e81e406002000e806402200e,0x25b524a623be2358229922282181210120191f651ed81e581d991d361cb61c021b9f1aeb1a6f1a0c1982190f186817801700166615d9156914a81401138e131b124d120e119b111b10400f580eff0e720df20d650ccb0c310b8a0ae30a3c099508c7081307930706069705e5053104a4043103a403170297020a018d010d008d0000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x1ac42c00f804001fc0c205e0278134041d58e0655403201840a004f02280ec06002f010007c02200e0025d004f027012007d02781340760300100047e813c09a02d014808002200eaa8110030813c0600290100074023ac42c00f804001840b804f0100074023d58e0612e032013c07c03701780a4023d58e0612e032013c06e03001780a8023d58e06072034019009e03701780b405201f0090038009ac4bf00ac05402400d005002780e00520260100047ab1c0c0c805e02780dc05e029010007c0320110077f03d01b80ae04f02480f806e0198e01f409a03b00f8074023d58e066362e882a00fa07902780f806e02f01680a801dd58e0607d02f013c07c03701800bc05a02a010007c0335500f204f02480c005a0290100044011f409e04d01800b4054020008803aaa02100fe06e02f014009e04501780b404001f00c8044009dac1fc0fc07c02077013c07c03b01800bc03a019008802eaa013c09a03b01880b403a01900880274484701fa0e106e80ec03e01d008c001fe0fc07c03c41c80e106a034019e0c806282e8130084cbe5d00e283f01f00300100074032011e284001c80e106a027c132084d6214e08c03b81c20de06c834019e0c906282380dc05e02a014009e038010006402800ed6265f2aa07141a805e01f00c004001f00e80463e07f03081780b604f02680ec03fac4bf010007e83e41e80e806a03141760ac054027812008503081500a004f01f00dc0238d01f20f1067831415c09001880472f955038a12f04201b80bc030010004401d5500a004f01d80dc06002d0148080022004d6255408e01840a004f01d80e006001d00c804401dac4cba5d00e2838013c09c04c02400bc03e018008001dac41ae06102e811403b6c07602780f807003701800bc04c023afc55405b01d80bc04f01f00dc04c02000f802800997c25812806282d810207903901b80c804501f00dc06002f01680a805201200700135816c09e03e01d80b404001f0076b032e974038a10007e83c41dc0cd02800e005a029008803b581974aa81c503700f806e03001780a4040011ed46af03e81c80c8061028013c09202f01680a403e019d620f807203801a80cf05f020758997cbf45540e283501580a804001fc0fa03e01800beaa033c10007d030817809e045017807403200f8003f81f40d806102e013c07602fe283e41dc0e406a03401760b704f8238109740aa816104e02600fa06102280dc052020cba5540e284b81fc080037017807c03701800bc052026c6816105b02b815006e02280f8061fa0f907883901bc0d4068033c18a0bb04702132e87141fc080037017807c03801b80c0052026002eb032e87141fc0fc07002000c202d014808003a019d6265d0e284bc1c008003f81f40dc05c01f00f0041ac425e08003f81f40dc05e02e015008a03e01e65d2e8071413805e01f00bc05a029010007c032008d625d008f027813008402a013c07c03b01000132e974038a09c02f00f807002f01680a404001f00c804b8a0ff07c83c41c80d40580213f41f20f107203501a00cf062826411c084d626af2aa071425e0e004281840a803e01c008003e0190076b032e87142c00fc07002000c205e010006758997cbf41c506a02b015009e04001fc0fa03e01800bf2f87141fc0fc070020007c020,0x255d24dd240f2382232022ad222d21ad212d20791fd21f2b1ebc1e651db11cfd1c7d1c0e1b4d1b0e1a921a12199f18e0186017fc16e0164615d514b9144613b9132c128511d11185110810610f520ee30e220d880cd40c6e0bba0b200ab00a25099808e4087107da0733068c05e5054b04a4040a035602f2026801a7011a00660000) else (0x358997438a0d504001c40c202d014808003374038a0e406a02c012201e00e6b12e8047813c09804201780ae04f01d8080009f20ee07203501a00cf062827413209104265f0e285f810007f01d807f589974ba01c507c027813007103080c005bac4cba5f80e283f01dc0e406a02a013c09104702100e206101800b403997c38a0fd07c838418e0a99d02e807c03b01900b403a00bd6217e03f81f40e206e03201780a803ee106a8314152099048eb12e8047813c098042015009e03e00e8013fc1f20e106a033c1760afcbe1c508003f41f00e106a031c131d58e0665f07203601a00cf05482440f207103481935897401c80d404f026010808003f81e40c805402780f804001d0026b132e974038a09e04201780aa03e01c00b404001d00ce5f0e283841a80b004c82472f831410007d03c81c40dc06c028011405a02000e806758997438a0fc07c03540e20300168074023ac4ba010007f83e41c20d4067831413c07d038814009e04501800b403a011d6265f0e284001f00e106a028013e07101800b403bac4cbe1c508003841a80a004001e40e203e01800b403bc20d406782f813e0990426b132f955038a08003f81e40e203f01d80c005a02000e8064029b6c38a17e08e03f41a80be05d82e016e09f04802000fe06e02f00f004001d00a0042e907142000e4070835013c09c0480210043ac4cbe17c0bc04b018a08003e81e40e206402a011406002d00ef563819b6ccbe5fa2e887142000fd07c83901c20de06802ec0e206e01800b403b97c38a10007e83e41c80e106f034016e08ed6211f04001fc0dc06702f015009e03e01e008003a014cbe1c507f83f41f20e4070835013d7103f819c0bc05802b813c092016e0665d0e282000fe07d03881b80d806902e015407c03c0180077589a242f80e106e82000fe07d03881b80d804f01800b403bd58e0665d0e285c01ca08003e81c40c8030cbe12c06282000f207102280c005a0290100074033d58e060e405f02dc15208003f81e40e206c03401900b004f01b00c004001900a634072033c17c09104200b80510007903881b80d806802a8114070030d625d008f027813008402a013c07c02000e80132e9740aa81c502f01700b003e01c00b404001f00e806402800e00276b07e03e00e206802a813c06002d00eeb107e039019e0af04802100f207103401900a805002780f806202deac70332f83901bc0d006782c015e0ac05482100f2071034819358955023c08403f815009e037010007c009d58e5a6890b803f41f20e106f033c0e206e034014009e030016eb132f85c01c80c504001c40c804f02280c005b97caa8110062813c08a0300168080022004d6265f0be04b018a08003e81e40e206902280c005b550220050027811406002d0100064023740aa811004f0260120084028013c08a030016eb106782000fe07903b01c40d0058027811407c030016eb1067831410007f03c81c40d806802c013c08a03e01d80c005bac4cba1c507083701a80cc050026410007f03c81c40c805e02a00f80610007f03e81e40e206b02f013c07c02dcf04001fc0e206c035817809e03e01d80c005bc507f83e41c209d048eb10b004781f0080030813c07c03b010007c023d58e0617004001c40d8064030813c061ac41a808003f81f40c805402780f805e02d013003b5895501a808003f81e40c805e02a00bc04001f00e8038009974aa81c506603200fa07903700f805e02d01480135883f81f80f803f81e409e03c01d80dc03a019,0x27aa271d26b7261d2593253a24ad23c5236c23082288223f21b2215c20e920421f671eb31e5a1da61d191c241b7d1ac91a7319a518961809173b163915ac14f8148514141346128511f81151104f0fe90f6c0ed20df70d770c9c0bce0b410a7309d9094c08a50825078b06d70609052104a4040d03c3032902a902020141009a0000)) else (if page < 19 then (0xcbe5fa2e885c01c20d006483141600ad04c82000fa071037013c08bcb4d6217e07e83841aa0c505682000fe06e02f00fb2e871423e0d504001f40f207101000740330007e83d01d60e605e02c015a0a4d6265f2e807141a809c01f00c004001f008c001fa0f4070833415b97caa81c508f017807c02000f8066e9071415a09e04e02600431c036816c09a0450100074035c0c1c808003f81c80e206402f014009e02f00f804758997cba01c508802781380900187703901c20d4067831415a0a004e8264109ac4cbe5d00e2844013c098018004758997c38a17007f83901c20d404f02000e2030ee06782f815e0ad0548213ab1c0c2e00ff07203841a80cf05f01c40dc0500186b132f87142e00e106f034014008003f81c406155025006802280c005e02900b8028009ac4cbe5fa2e887142e00e407083781a00ad04001fc0e2030d6265d2e807141fc0e404f027013008404001b80c803e01beb132e974038a11e07f027813809804202000dc03e01beb132e974038a0d404e02000fe07903401900bc03e010007c03200ee284001fe0e106c0264123ac4ba01c50be827813008401f00dc04197c38a17c0bc02000fa07903880ec03b7c04001f40e8071026807758997c2f817807e03c018a08003c811403a019d6265f0e285f02f00fc07802000f203700ceb132f85f02f014e07e03c01c80c504001e40d006402f015009e04500c803b58997c2e00c504001e40e206e0278114061ac4ba01c508f046013c09c04c01e406e020e284b823c0be05e02ec16e06e02f00f806002f00f805801dd58e0665d2aa07141c80d504001c40a002d010007c023ac4aa80f803881840bc04f02280b404001f008fe833c1520a004f8274132084cbe1c50be04e817407f03e81c40d206101f00ec06402dd625d007e0380100050027811406002d0100074023ac4cbe17c096031410007f03e81e40e206e030811407e030016eb132f955038a0e404001c406002d01000475895501f008003881840bc04f02280c005a02000f80475885f825c07f03881900c204f01f00c005e00ed625d004c02400fe071030813c08a030016eb12e80440130090030814009e04501800b75885c00f2071030813c08a030016f563969b6cbf45d108003fc1fa0f9077035019e0c504e81c40dc04f01d80c005bac4cba5d00e2827813009004001c40c202d0105d006a831417609f04c0184043bc0d405f02ec14009f04c823b5895502e206402780f807603001780b403bfe0fd06f036c19e0cd04d7f83e41bc0d7067832412d960c5056027011a084d620d404001fc0fa071032018409e03e01780b7fc1fa0f907703781a80c505482775885841c80d406782000e206102f013c08a02f016807f5885f825c08003f81c40c806102f013c06002f00feb132e87142c00d504001840bc050010006758997438a16006a82000e2061010007758997c2c00d406282000c2054027811404001dd6265d2e807142c00d404c02000c205000eeb12e804781a809e04201780a804f01f008003a004d5e55408f04701c005402780f807602d010007c03bac4cba1c50b0035010006102f014009801d00ceb10e283c01c80d50560274102061,0x24202345229e221121a0211320c920561ffd1f991ef21e7f1df51d821ce81c921beb1b511ad11a10194f189b17c0176916e916691612157814eb13f6136912dc121d116910cf106c0fb80f110e430db60d020c680bdb0b4e0adb09d9093f08d9087607e90793073d06f4065a05ea0536048f0402038202e8025b01b4010d00730000) else (0x55408801c40c204f014808003a011d6265d2e8071423c11c06a02780fe05e01d808003bfe0fd07c83901a80cf06282a413bac4cbe5d0062827810808003881b80c205e02a013c08a030010004401c004d6265f0b8058018a08003881b80c205e0278114060020d6265f2e805c418a09e04201b80a804f02280c004001100700132f9974ba05540e2847023009c04001f40c205e028008003e01d00c804758997cba00d4062827012008003081780a804f02280c004000eeac70332f85c018a08003881900a004f02280c00538d01a80cf06282b815a0a004c82440e2031cbe1c507c832015a0a004e826412197c38a0f905682a414009d04cea83141700ad04f8274133ac4cbe0c503c81c40c806102a013c08a0300107603301780b005682901380900426b12e8052022009804801a00b0050027812404001d0026b12e8071429811c08c027013007903881840bc04d01880838a0d405e02c015c0ad050027c12c091d506282a413e099048dd00e282b413c061010f141dc0e406f032416e0b005702b415209e04e82432418a0b805b02b41520a004f0264129d58e0617007202000fa079038814009e030ba41c50568278138061010d7e0b081780a004f01f00ec06e030010007c023d58e0617004001f40e20500278124061ac42c011e04001840a004f01d80dc04001f008f5638185c010007d038814009e030014eb10b002000f2071030816009e02000feb107c02000e206102780f807602f010007c03b7c04001f40f207103580ef2e955038a12e07280ec06002f00feb132f955038a07f03e81c40d003e01d80dc05201d9d02e80f403e01d80bc03a00bcbe1c507c83b81c80de06802dc1600ad0548238109ac4cbe1c503f81f40e203b01c00dc05f97c38a0f907203781a00bb05b02c015c0ad054826012008e04265f0e284e826c07f03e80ec070037017e5f0e283e41c80c805d82c015a0a904c024010997c38a0fd07203781a00b005782b415208e04265f0e283e01e00ee07203781a00bc05b82c015a0a904c024011c084ee07203781a00cf064831416e0b005682a411c084ee07383781a00cf06482f01600ad0548238109c20c905b02c015c0ad054827c133ac4cbe1c507e03c00fe07901b80bc033c20cf062827c122085d6265f0e283b81c20d0050027c10808003f81e00e2030d625d00e2844013809802800c0023d58e0665d2e8155038a0e406a82b413007d03c81c40dc050018004401ddaccba5540e283f01f00d503881b80a00300148064022008d6265f0e283f01f00f001b80c003397c38a0e407082c015e0ad0548277901c20de068033c19a0c505802bc15a0a904e821358997438a0fe06a832010006601f00ec04001f00c803b2f871410007f01d807c03a011e282f81760b705802a4148087d6217c07e03e016c071027811407c03b01b808003e019008eb12aa07141c80d405f02f01760b7056827813808402a00d803e01900b80131b17441fa0e406a034018a0ae056824411c08003f81e40e204f018808003e019d625d00e283901a809e04c021010007f03c81c40a803e01d808003e01d00cfe83901a80d006282dc1600ad054824411dc80e106a033c18a0b004e82478a0ff07c83901c20d4050021358997caa81c508e04600fa029010007c03a019,0x253f24cc242523b522c0220c213e20561f881ee11e541de11d7b1d251c8b1c1b1b671aa61a2819df199318ee187117e4178b16f1167115d7155714d7143d13e6137312cc126811c1114110730ff30f590ebf0de40d400ca90c390bb90b700abc0a49096108a0082d07ba0716066205fc059804d703e202e001eb016100fe009a0000))) else (if page < 22 then (if page < 21 then (0x2000ff072035019e0b7057f7036c1a00cf06302ec14009d04a024411d550100071037014009e04d01e00dc05a02900ceaf07c02000e204f02680b405201dd5e0f804001c40c804f02680e005a0290088038011974aa81c50b883800e206001d80b40520110026af07c02000e2050027813407802d0148046000fa074028813408a03c01800b405397438a0e0068028012208e04001f40e206002680e005a029d0048823810007903881b00a004f01680a4042019cba1c507c034014009104702000e206c032014007603801680a78a10007f83e416e0af04ce5d0e2838010007903881b80ce060028012406002901268028012208e03c81c40dc04f02680f006002d014eaf070034014009104702000f207103701800a004f01e00dc06002d014eaf07001c40da06603000b6000e206e027812406002d0148066000fe07903a01b80d004f01f00dc03fa00a0048823810007903881b009e03c01800b4053abc1f0080038813c09a03c01800b405201de046af2aa04dc0f204f01f00dc04001f00c80135783e0100071027813407803001680a403a00ce806ed097019009e03e01800bc05202600775638181f40f207103701980c803c01d80c00530007f03e419e0c9063831416d5f8aa813605b00f806e032014807c0140048003f41f20e406a032c1920bc8003f81fa0f406683141740b005682478a0fd07c83501760b704fdd008881b80bc03e01800bc05202000f804401c004e0465d2aa07141c80d405f02ec16e0ad04f027010805401d00d803e01900b8012aa01b809e03e01800bc05202000f806402800a0025d02aa071423c09e04c01c40a803e01b80bc05202000ef0232e955038a11103701780a003e010007c02200eee07203841a80cf06282b413a0990427141f80f907003501780a8050027413209004602135783e00e206a03480a78a0ff07582f81760b7056dd007703901c20d4067831415a099042008403e011aa811002800c005202000e804401d0007103701840bc05002781240600290100066e8035019e0be04f8210042011e046af04001fc0dc05402780c005e026010007c01d55038a11c05f02ec16e0ad04201f409a02000f80740320048003881840bc050027813408a03c01800bc04001d00cf403811974aa81c507001b80c805e02800ec06002f010007c009da8d5e55403901900a804f01d80c005e02000f80640098d015c0a8038813c092037012007efc07141c80d405401c406201e00e7c83c01bc0cf064831415c0ad054827411c084018e5f0e285f810007f01d80bf5885f810007f03701900bc05401b80bfb583fc1fa0f907203781a80cf06482b72f87142f814e08e04600fa07103701840bc04d010007403200ecbe1c50b082000e206e03681a40bc05002680c001dd58e0665f2aa07142f814808e02000fa071030817809203b018808003a011f907703901bc0cf06683141780b005682a411c084cbe1c508803e41980b0054829004001d008803b5885f023808003f81f40e206d030815009e03b01000777018a0bc04f827410bc508003f41e80ee07203781a80c806302b412208e0426b132e955038a0d504001c40c2030010007402200eeac70332e98d038a17005702a010a080038818758997cba00e406a033c18a0af056827813808404001840bc0540278114040004,0x259e254724bd242323b02309226f21e2216520a420001f321edb1e271d831c9b1c421bd21b551ab11a24198a18f0186317c9176516d8167415f6159f14f813f6134f129b11f4117710d21086102f0f880f150e7e0e180d710cb00bff0b310a7d0a0a099708f3089a081a079a06cc06250530048c03f2033e02f50243019c01020000) else (0xd620fe07e01e40e206801c00c005e01f00eeb107f03f00f207103701a00bc03e01c00c003b9d3b122712aa04400a0030010007c02200ce005881c00c002e016554038818409e03e01800b403e01900b0047881a009e037014807c032011bf40e005881c00c002c01458826005c02c00c0042c413009001600a0030010c6c5f905880b8058010bf40b104f00a003c010e046af08f04700fa04f01f00ec04001f00e803b8a0ff07203801a80d005d82dc15209c04c82381090007e83e41e80ee070037819e0cd062827411dfa0cf054827c13a09904255409704780e205e02780f806002f010007c02200e00255403881780a004f01f00bc04001f0088038010004e283fc1c80c905d82dc15a0a90446342aa02b80e204f01f00ec05a02000c80472e87141c008003f81c40dc06402f014009a03001780b404001f00ce5d0e2835012208003881b00bc05001b80c005e02000f80678a0d405d82dc15a0a904f8213b583f81f0081038f0232e955038a11c08c03f81f005001f80ec06002f0100074032011f906f033c1920a9050027c132084ed465d0e28380100071032014006002d01000678813c07c03b01780b404001d008803b8a0e406a02f81760b805b82b415208b01d554037014008a03e01800bc0400170088038014004ba009c04c01e40e205e028013c09a04501800bc05a02000f805800fabc2e016007002000e206e028013c09204501800b404001fe4070835019e0c505782b41520990427203781a80d006783141600af05682a41320848003881b809e04d01800b404001d00d6a033c19a0a9050027c13a0990424001fe0f9072035019e0bee607203781a00cf065032015e0a90500274132084afc55407c833418a0bb05c028013a09904200134019e0cd054828013a0910424001fa0f907a03901c00de06d834019e0cd06282bc1092c038813407603001780b403b97438a17807f02000f207102d0160092037cba1c50b803e010007103701900a004901800b72e87142e00f804001c40c805002480c005e02df907083701a80d00678283501920c505682a414009e04e8264109b80d804f02680c005e02d010807c01800b8003881b00a004f01b80c005e02600fc001c409e04d01d80bc05a01df906482d81520a004f82673c0e2061028013c09a02d014808003a011e0465d2aa07140dc05802a014009203e01800a404802000f8064009d00e2e70235795500fe05402780bc05a029010007c0320049843f30e283b81d00de06803280d005e0287403811abcaa80d404001fc0f206402a013c07c02000f806400997438a0e004001c409a02d014808003a019d5e55407c02000e206402f013c09a03b01680a404001f00c803b57833c13207103081780a004f02680b405202000ee5d2aa07141c008003c81c40dc06002f0140092030014809001c004,0x20301fa31f091f011efa1ef21eeb1ee21e7c1e331da61d441ceb1ca21c4c1c001bb41b1a1a7519dd198718d3182c17bb172e16531592152e14ef141413a4130a128e1203115c10810fc00f430eac0e2f0dbf0d680cc40c2a0bc70b150ab10a24098a08f0089a081d0794071706b4065e05d404f9043803ab02dd0250018200db0000)) else (if page < 23 then (0x40017c0bc05c02c2000be05e02e014142099048dc8267fc1de0af8083fc1fbfe0bf057ff82fc16ffe0bf04fc041fe0e18083fc17ffe0bf05dc041fe0f9a104f82667c12208fbf05b827efc15e09fa104f82478414209fbf05d827e2410b620af054d882a4123720a9bf05d82befc1760b7bd05df48344193d20c9063f4839688134023ba0cd046c68217b41cb620ad054d882bc15b620ad048de82b6000bc05c02c01417c0bc05c02c0141ac4cba6362aa03fc1e00e1050027813207903880bc0580290100042fc02c4058010aa80f0038818005e02c0108074030010bf40980160084030010d6065d078038415c0a004f82640580280087f83901c00d4050027c10806000c0043ab1c0cd605f92aa03fc1f80f803880f806002fdb46af2aa03841520a004c82100a803700f805c009da8d605f92aa03f81f808003c81c407c030017807c03a01aed66b032e83c01c20a004c81e40e202f01600a003e01d00863607082b813e08503880c4030010d626362fc95501a80a004f82000fe07d03c81c40c803e01e00c005e004d6265f0bf82000fe07d03c81c40dc01d0075fa04f027013002c01080635899742fc08003f81f40f206e02f00fb5795502000f907a03c01c80e006a02a014009904201800a803700f805c009978bf210007f83e41c80d403880bc05201f00e806801d9742020f907803800c0030017807f5819742020fc07c03840f007101800bc03e00ed605f92aa03800f207103000bc05201f00eeb032e84041f80e103c81c405e02900f807401d97c1f20e10506b131b835014009f03f81e40e2030017eb132e83e01e00a004c821410007d03700e0060029,0x12f312b6127912571242122011fd11db11b9119711741151112f110c10ea10c810a6108410621040101e10090fe70fc50fb00f8e0f6c0f570f350f130efe0edd0ebb0ea60e910e6f0e4d0e2b0e160dd90d9d0cc20c900c100bc40b370aba0a20097908b807f70784069c060f05b605360441038d031a028001f30159012700a70000) else (0xbe051de05fe206f035ef03380bf881bc0cfbc0d602fbe00fba04d025c0417e0a1d2049004c8016a005bc03e00ff804401ffc0be01ffe071037c041fa0f9e5052d28216020bd058de82c4143fa0bd8082fc163010588286fc1620a1bf05e82c7e41730107c8387b81bc0d0065031811d2400ba005b2055ca049d5066cd024f203501980c80426c83575412baa0c9f506ad380dc05e028012808c00edd066832f741ab9608faf048823e881240237804401fc40a2011e206f017df82c415f620af048df82dc15f720b7df065ff83841bf920b0050026412208e8002f81600a0e10508266020e1050f083781b80d80687083441230107e838784142091e105f02f01700b0,0x818080407f007cf07ae078d076c07580737071406f306e206d006b006910670064f062c0617060205df05bd05a8058505620540051e050904e6049d0489047804640450043b042703eb03d603c103ac03970340031e030902f402d202b102910270024f022d020b01e901d401bf019d01540124010200df00a30081005e003c0000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0xe805682a414df40be05d82a812ba80be050027c13408ee406f03401940c6057821328136000fd07d03d019a0bccc06402b815002e014720330190095eac70303881b40cc02d9f0478213841be0d48003f81f40ec03b010007c03a00ef8066032013007800c7e03801980c803e0183b584040f8078eac70303881bc0c96e037d805c02801320858003fc1c80d405f02df761b0c0be01fbe05682641230005f02f0170091ff07c83901a80bebb01dc8823c1091e03f80bc04001f00d7f837c1a9a00a0048823810bfe0ef0725e02c015a0aa042c0015a0a90505f80fe07d03880ec03fca0cd8002f81780b7050728327bc1c80afaf0478213d01760b7052025334193d80ad05482337c1a809f8082780fc07c030007a000bb04f82678417c0ad054c001c20be05e02e013f0007082f81760998082b80f807803000bac413c07001600a003d6209e04c00b005001e00c6702b811eb812408fd60db065eb02d812ed812c0179c08e0079a04b005d5002e5002ca005ca02595042f28357d41cbca085,0xc000bd10b950b4c0af60ae20a980a4f0a2009d409b20990092008d7088e085c081d080807cc07820750072106e406a8069306710627060505c905a7056b053b04f104dc049f048a04680446040a03f503c603a4035a032a02fb02b10274022a01e1018b016a01490127010600e500c400a3008f007b00680054003f002a00150000) else (0xf9070833413e091cd06582f01600ad0524001780b8058008403e01dc680bf01b00bb301900980480060021f20c905482901232e03880dc05e02900feb102f815003f0005f02b41532801c00c0052026002c001fc0f907283841700b69601b007803001680172f8130091d80ad05502a7341600ad05002441097e8ba20ec05500b0051d00e605b02b815a0a9ef07202d815c0ad05582a75885f00fe07d03881a80cc05601e77039017c0af05482381090007c83c01c80cc06402e0150084e405f02bc152084aa802f00780135017c0b7050027c109000708350192099fe07c838413c099d5e0fe03881bc0c99a0be05b82c015fa20cd05682a6000f90708334141d58e0617004001f40e206402480c3401600a00488230109920b00568280122084e405f02bc15a084ff07c83901bc0d4057df80fe07a037015c07c037d5c04c0246b10bf02000fe07d03d01b80a803e01bdc010007f03881b0060011e005402840c002800f0062aa044009203001000740238d016202e0166b032e8130091fc0fa07101d807c03a0118800c005a0200088016aa04400a003001000440191e02f00f804001f00b00465c07f01b80bc0520119701b807c03701780a4023abc1c007f02f8152aa004401e004e046af03f817c0a9d00c905482901237804001e40ec05501c6482173410b7e04001fc0ec05e01b80be7407a01f00f007603700d6ae042fc838417c0bc04fec02801320960445c0280132096042eae032dc00e206b034014006002d,0x112c10f010a71050101e0fd50f990f4f0f1d0eed0ea30e4c0e020ddd0dae0d650d190cd00c7a0c070bb10b400b040ad20a890a4c0a1009d109950966092908b6086d082407e8079f0748072306a3064c05f6059d056b053904e4049a044103ea03a00349030a02d80299025d021301fe01e90192013b012300e700ab006f00570000)) else (if page < 27 then (0x9a005d6065d072f6a357955025c07203200f80760300178012b41520a60446a02f814009f04c8212d81600ae0548217901a80b00548280123fa0e105f02e0141fe0e106c034014197817e0b701d00d805d1c02a80ec04001f00ef5635783c00fe06f03276a35781bc0c802fcbe05a02b65f02af803940e004c0247282f01600ad0556482e01600ad054829a000ff05e02dc161d80b005682a8149d58e066b032e85c010007103700c005bd00ad05482239f84041c207e03e65f0660322d80ec05e01f00dc04c02000f8058023580a8052ff838415e091f807083781b60d00668320131fe0fd05c028013fbb00b4056f405902b4152094e106a827e000e106a82822004d018008003a01100768024411c08c0446c028013209604a4001f20f40648280132094e046af02f815003ffe0fd05b8282000ff05e02dc14197c10b97c0cbac010a065d6065d02880472f8396000f907803541700a8cbe0d5d6065d03881475819740abac0cba065d6065d002eb032e82175819741abdac1d80dc03e01e381839010007f03901c40c805e02800f805e011eac70335819742e008003c81c40dc05001800bf5819741980c8f206702480f806e030017803b441920b805802a4149ab80a2011d5c0d5d5c055d5c005d5c0e5,0xe980e840e5f0dd20da30d5a0d1e0cd50c990c5d0c110bc70b7b0b3c0b170aff0ac30a870a3e0a0109c50945091608d708b20835081307e407810745072006e406c20692063b05ff05c3056c052d04fe04c104a90491046c043a042203d803c0038e03690344031f02fa02d5029601fc0162013000ce008500600048003000180000) else (0x3fc1fa0ee072038413f9741e0070035019bc016c09002880db2e83f81f80f0070018007c030ec05802b414808ccba0e003501980c1cf80d40668003881b007c03001780980237e016202c01470232e81680ad920c705c02c015a0a98003fc1f40ee06a02fb901760af05682135704001fe0fd05f6b108f0150076037010007c01dc20b00568264123fa0e105f02e013f760af05682a72e83c00a2011d705f02e016e0b20535fa2e882c4058028e2c6b032ef203301900bc05c02c8148084e505e02e0164094b801e40e206e02680c005b0007f03e81b80bc03b01b806b341960a004c8244109dc0d406802f814009f0424b80dc03e01780a804c01fcd0500244116088d6065d0580280132091fe07e83e419209f04ce5f05802b4140091cba0fe0660320108071037df810007f03c817806e02fb704f8264128088ee05f02c015e0a60427202f81600af05682125c07f01f00c005e02a0077603a81740ae05682a7901980c805c02801320880425f80fe079038817807c037fe07803800de060fd07082e01600a0e105f027c12c08e8002f01700af05065f03881467406b01d80dc03e01dcbe17003f81f40e20500185682a411e0848002b4132091e10508078030010d6255408f02100a803e01b808003e004cbe17103f81f40f207102480f00712e03380f806002f014803b2f81a80cd1e03f80ec03e01d008eb032e81fc0fa07903700ec06f0007e83841a80c90505f02e015e0ad0504001fe0fd072035017d97c00bb081a9fe0f907203781a80b7,0x117e113510f610ba105410180fd90fb40f510f1f0eed0ea40e5a0e1e0ddf0d790d3d0d010cd20ca00c570c180bf30b900b540afd0a9a0a5109fb09a40968091c08d30894083b07e407a8075f071606bf0676061305bc05800544050804cb04a6045c040303d403a4036802e80275021e01f901af014900ff00c30079006100490000))) else (if page < 30 then (if page < 29 then (0x1fa0e40708350140084af054027c1220848003fc1c80d405dfe83e81f20e106b7282f01600ad048821be41ca0e104cff83841b80d40680282aa005c014009aa801f0078013901a80d00580280132091d406802a413e091d405b828013e084a200fff06a027c13208e0427f83e41c20d8050027812fc20df04feb032e84001c20998003fc1c80d405bdd2050824003c01800865d06a827c0c1780ba05802b815a085cba085032f2032c17c0b00578212c0140091047fa03901a80cc06402f01700b2ee06f02c015e0a004f8213501760a004f8213e81780bb05b8268075ae0b8050026410bc80bb05802bc15a08ee407083501a2084ff07202bc15a084e405b82c015e084cba0cc06401972e85c01980c804001e40e206e0186b0066032000b600ae0500278122085d6213605b01680b203e01c00dc0653a01f00f0076032015006ae804b80e406e03200f806e03001780b4024004d5e11e07003500a803e017807c0340168800c00400110070016d807603801b809804001f00e805afc029811002c0146af07f017c0a801fd6207f02f8153b583f81f80f804001b807603700d76b08081f80f9fc0f006603200fc070f007003301900700307e03e01780b80590217f81f80da05d82dc135c80d406882441098d8ba20b101700b35784781c005401f00ec04001f00e803b2e85c01980c804001e40e206e03200c35785c01f008003881b809a030014eb12aa04b80dc06401f00dc06002f0024b80dc03e01800bc054011ff07c82f81780b0cba0e502ac001fa0fa07282f3901a80b00568280123ca0bc05c02c015a0a9,0x1249120011c41187114b110210d3108a105810260fd00f940f580f440efb0ea50e830e440e070dbb0d890d400d1b0cd20ca30c400bea0bae0b650b290ae00aa40a680a2c09fa09870955090c0899084207a8072806de066e062f05f005be054b051904d00487043e03f503b9037a02fa027a02070187013000f400cf009200490000) else (0x65d2aa04b80dc03e01b80c005e02d007568244043f80f805e02e0164085b8050027c13409904b023b541700a004c825b5798d0aa80f007003301900bf05402000fe064030015003e01d00d00131a02d815c0a803700f8070030012007c01197025c0ba05b02b81580a801f00c32e83800be01fd5e0e002f815003fabc23c0e002a00ec05e02000f80772e85c01f00d504001c40dc030cba17e07f03f01e00e404001c00dc03ed6065d0b803f01f008003881b8061dacd6065d0b803f01f008003881b8061780b7058028013f8d8bf212e06a02f817606e01f00d806002f0074001c20de0668280133bc0d405d828013e08e0427f839016e0b00578213801980c803001572e8330190055f006603200a2011d5c0cc064720330190099048821c109fa0f905e02ec16e0ad04c80eb781a80b704f8244109fe0fd07002ec13c09ccb80fa07b0210074036f804801e005e00fe105b0278132085af04280ff1b155015c09e0078013801980c80328183c01980c803801971b17e41760a604b00dbb59ac0cba10007c83bc0f8078ed60ff07703901bc0d405f01f3f81c00cc06401f80c1ac01ca055d5042df810007f035817807c03bbc02000f206802a80e3f41c20be04cfe83e41d40d8a701b80bc04a02480380135500dc05e01f00c005e02000f803801a009d6065e2e8823807402e0167702ec15e0ad01d5b82bc1520a40445540880140060027010007402200eba011004f027012004d0180083f81c00cc06402780bf3a03f816c07803b01b807f1a02ec15e0a404600b2c0140091042db828013e0990475d005b823803c018de04f826812c08e8003f41c20de04c8246000f907203841a80a00426882440e0060cc06402a4132091fd070835019a099,0x13e71367134512fc12a6126a118210f51082105010110f9e0f380eb80e450dc50d890cef0ca50c4f0c060bca0b980b5c0b370ae10a7e0a3509ec09a009640928090608ba087e084207f60790072a06e106bc06a70650060605d705a8055104c4046b042f03f30380031a02d1027a022e01ff01c30184014800fe00a70078003c0000)) else (if page < 31 then (0x6482e01600a9053026412dcf825c03e01d80c005e00edd06682c014009104775638199742e00cc06402000fa07103200c3589974aa811e06a033019005e01f008003e01d0075c010007d03881b809a030c6c55409702b813c06e01f00ec06002f0030013ab1c0caa812e03200f807603001780135785f81c80e004001fc0fa064030015007dac42fc0d404001fc0f206402a00fb5885f810007f03e81900a803ecba55409b03f816c07901f00ec06e01d00d80136183f81c005f00fe5d07f017c03fdaccba0fe03e80f807803b01b808003e01d0077f83841a80d006682678417c09f04c8238109a00ad04c824411ddc0e405d82c015e08e0427f83f41c80e106a02bff41c20d004f82675897e825c0ac05402780c803e01800bc0099701740b605702b015003e01c00c002de00e002880475799742fc0e407002000fe07903201800a803e01deb032e85f82c00e004001fc0f203e01d808003bbc0d4057827c132084cba17007002000e206001800a7781760b7056827c134084cba0cc0640017580330190051008eb032e83301600a90488233c01980c803f81c00bffc0f003780bfc01c006f03000be000fe0708354141ac4aa812e03700f805e02d014803b589978ba20bf05401fc0fa07103701900bc05402865f0b802000fa07103200c26010a04c02400632e85c010a08003c81c40dc030d504f013009001eee07202bc15a09f04270232e955029c06e028007c036017cba55409703800dc06403000f806002f016803b901760af056827f841a80c904f82701300918003e41920a004c8250123d58e06170066032015808003e81c40dc0500187282f01700b204e0263a01700b00548217d01640ad05482539416e0b005782a7541520a004c8247941600a904c82472e83c00de02fd6065d08003841bc0a004cf803800e006a0330183fc1c80de06c83501a00cc050027012208eff07e83901c20d405f4001fe0ee06f02ec16f0007f83901a80be05dff83841aa0a00084001fc0fa07902c00f8076037,0x170716b11658160f158214db148413ea136a12dd126a1204116a112b10f9105f10160fcd0f910f3b0ef20eb60e290da90d7a0cd30c390bf00b8a0b340b020ac30a6a0a2109f209b609790906085f080607ca0764072806df066c05d20596054004e9044f040603ca038e0352031602da02a8024f0206017c013300e9009f00630000) else (0x7c03801700a004c82172e9550220085018008003a011ee07082c015e09f0427082bc13e0990427082ec15e09f04270232e95502fe06e02f014007c02000f803aaa04400a00300100074022006aa811e03f80f806e02000f80740220049701c406e03001780a8023c006002d015800bda8d5e17e04001fc0c805401f00efa01c08d5e17e04001fc0dc06402a00f8077ac42fc0e404001fc0c805401f00df2e95502200cc06400c004001d008803b2e8214098048d6008502601232e8354098048e507001800980488003fc1dc0e406f035016ffa0f907202ec16e0af04200ea000e10668266aa04b823c05101f00c005e02000f8013fc1f20e105b80dbab1c0c2e008003881a00a0030bf00fd05780b0050018e040e002f807fb519742e00fc07c03c0100030cbc63507702bc15a03ad600850288047580354098048cba17007c035410007103200c25c07101f00c005e0260076482dc1600afd505c02a01400990486b032e84001fe0fd05f4001fe0f905f02dc1337c0bc05d82dc15409acba55409701b807c03001780b405200eed617007e03e00e202d014d5409701b807c02f01680a4009ac0cba0be05802bc15bfa0af05682a41336e0af05682a413355017c0bb05b82b410801f00e806c0090007c838413e099d6065d080038413e099cba55408f021407c02000f8076aa04400a0030014808003a011e006a8180098048aa811e02f00f806e02000f8028009abc1fc0e0057017c0a802e,0x10cf108610200fd70f9b0f5f0ed20e6c0dec0d950d590ce60c590be60b660b340b020ad00a940a3d09da09aa092a08ee0888083c080a07a40758072606f4068e0637060805bf0573052904e00460040703a10355031902dd025d022001d4016e010800cc00590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2035 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6114 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400100000000000000000000000000000000000000000000000000000000000180020002000100004881000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6115 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6115 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6115 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6115 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6115 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6115 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6115 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6115 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6115 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6115 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6115 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6115 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6115 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6115 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6115 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6115 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6115 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6115 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6115 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6115 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6115 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6115 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6115 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6115 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6115 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6115 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6115 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6115 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6115 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6115 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6115 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 51, refAt (1984+i.val)<6115 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2035) : refAt i<6115 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6115, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2035) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6115, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2035
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf8845cc22e415e508b7857a822de116e0af6845ac22d415f108b3845982bea116308b1057a422be115e0af88456c22b415e508ab845582be211530afb0454c22a415f108a7845382bea114b08a5057c4228e15f208a3845182bea11430af90450c2bd4114308a1057b4227e15ee089f857c8227e113e0af4844ec2bd4113b089d057b4226e15ea089b844d82be211330af5044cc226415f10897857a8225e15f20897844b82bea112b0afb044ac2be4112b0af5044ac225415ed0893844982bca11230891057c4223e15f2088f844782bea111b088d057941e960f4a0af2840cc206415e50733839982bd210870843057941d4e0ea60af88430c218415f1079983cc82bd20f6307b105794213e109e0af2841cc20e415f107fd83fe82bda0fc30af703f0c1f8415f5080b840582bca0ef30779057c41df615f2077d83be82bea0fcf0afb03f3c1f9c15ed081d840e82bd2106b0af5041ac20d415ed074383a182bca108b0afb0422c211415ed0869843482be20feb07f5057c41d3e15ea074f83a782be210930849057c420ce10660af88435c21ac15f1077183b882be210ff087f057c4216610b20af88412c209415f1076383b182be20fbb07dd057c41d6e0eb60af88437c21bc15f10881844082be210e70873057c41e0e0f060af88432c219415f1087b843d82be20eb30759057941c5e0e2e0af283d5c1eac15e5078183c082bca105f082f057941fee0ff60afa8429c2bec10a70853057b41c6e0e360af88391c1c8c15f10863843182be2110f0887057c42056102a0af283a5c1d2c15e507a183d082bca0f130789057941f0e0f860af28444c222415f1080f840782be20e9b0afb03a6c1d3415ed077b83bd82bca0eaf07570579420b6105a0af88408c204415e50857842b82be20ed7076b057941dce0ee60af2841bc20dc15f107b7857a81ede0f6e0af68398c1cc415f1079583ca82be210830841057c41ce60e720af88441c220c15e5072f839782be210ef0877057c420fe107e0af883e7c1f3c15e507eb83f582bca0fe707f3057941e8e0f460af283a4c1d2415e5074783a382bca0f1f078f05794214610a20af283d6c1eb415f107d583ea82bca0fef07f705794208e10460af283e5c1f2c15f1086d843682be210eb0875057c4222e11160af883a0c1d0415f10827857a8209e15f20827841382bea10e30871057c4207e103e0af28404c2bec10130809057b41cee0e760af28418c20c415e50737839b82bca1077083b057a41d160e8a0af683dcc2bec0f7307b9057c41cf60e7a0af283e2c1f1415e507bd83de82bca108f0af90423c211c15ed08f9857b823e611f20afa83f4c1fa415e5075183a882bca105308290579420ae10560afa83bfc1dfc15f107c983e482bca0e7f073f057941d7e0ebe0af283edc2bdc0fb707db057d41c960e4a0af283ecc2bec0fb307d9057b41d860ec20af283bac1dd415e50719838c82bea0f2f079705794213615f6084d857b82136109a0af883fcc1fe415e5078583c282bea10370af7040dc206c15f507b583da82bca0e57072b057941d7615ea075d83ae82be20fdb0af903f6c1fb415e9087d857c821f610fa0af48390c2be40e430721057a41f4e15f207d3857a81f4e0fa60af68410c208415e907af857a81ebe0f5e0af683f7c2bd40fdf07ef057b4217615f2085d842e82bd20fe30af703f8c2bec0fe307f1057a4204e10260af483f1c2bd40fc707e3057b41d9e0ece0af283c8c1e4415e5077783bb82bca1097084b057941e6e0f360af283e8c1f4415e5078b83c582bca0faf07d7057941e4e0f260af283b4c1da415e5071d838e82bca0f1b078d057941ffe0ffe0af28401c200c15e507a983d482bca10030801057941ece0f660af28393c1c9c15e50807840382bca0f3b079d057941f7e0fbe0af283f2c1f9415e50879843c82be210bf085f057c41db60eda0af883e3c1f1c15e5072d839682bca0f4f07a7057c42036101a0af2838fc1c7c15e50735839a82bca0f7707bb057941f060f820af28402c201415e5083d841e82bca0f3f079f057941f360f9a0af2840bc205c15e50711857a81c4615ee0711838882be20e1f070f057941c360e1a0af88385c2bdc0e170af90385c1c2c15e90709838482be20e0f0707057941c1615e60705838282be20e070703057c41c0615e60701838082be20dff0af9037fc1bfc15e506fd857c81bf60dfa0af2837dc2be40df706fb057941be60df20af8837bc2bcc0def06f7057c41bd615f206f5837a82bca0de706f3057d41bc60de20afa8377c1bbc15f106ed837682be20dd706eb057c41ba60dd20af28373c1b9c15e506e5857c81b9615ea06e5837282bda0dc706e3057941b860dc20af8836fc1b7c15f106dd857c81b760dba0af2836dc1b6c15e506d9857c81b660db20af2836bc2bcc0daf06d7057c41b560daa0af28369c1b4c15f10755857c81d5615ea075583aa82bda0da30af50368c2bdc0da306d1057c41b3e0d9e0af28365c1b2c15e506c9836482bca0d8f06c7057941b160d8a0af28361c1b0c15ed06c1836082bca0d7f0af3035fc1afc15f106bd857981af60d7a0af8835dc2be40d7706bb057941ae60d720afa835bc1adc15f106b5835a82be20d6706b3057d41ac60d620af88356c1ab415f506ab835582be20d5306a9057d41a9e0d4e0af88352c1a9415f106a3857d81a8e0d460af28350c1a8415e9069f834f82be20d3b0af9034ec1a7415e5069b834d82bda0c8b0645057c418a615ea0629831482be20c7b063d057d41a5615f20695834a82bca0c6306310579418d615f20635831a82bca0d130af90344c1a2415e5063f8579818fe0c7e0af88320c2bec0c830641057b41a2e15f6068b834582bda0d330af3034cc1a6415f10693857981a4e0d260af88342c2bd40d0b0685057c41a3e15ea068f834782be20d230af50348c1a4415f1063b831d82bd20d2f0af7034bc1a5c15f50687834382be20c870643057c4197e0cbe0af8831bc18dc15f1062f831782be20c670af90319c18cc15ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf28485c2bd412170af70485c242c15f10909848482bca120f0907057c42416120a0af88481c240c15e50901848082bca11ff08ff0579423f611fa0af2847dc23ec15f108f7847b82bca11eb08f50579423ce11e60af28478c23c415e508eb847582bda11d308e9057c4239e11ce0afa8472c239415e508e3847182bea11c308e1057c4237e11be0af2846ec237415e508db857a8236e11b60af6846cc236415e508d7857c8235e15ee08d7857a8235e11ae0afa846ac235415e508d3846982bca11a308d1057d4233e119e0af28466c233415e508cb846582bca11930af50464c232415ed08c7846382bca118b08c505794230e11860af88460c230415e508bf845f82be2117b08bd0579422ee1176) (ReplayFast.packedGroup 2 0x494c2be412530929057a4249e15f20927857b8249e124e0afa8492c249415e50923849182bda123f091f057c42476123a0afa848dc246c15f50919848c82bda122f0917057c42456122a0af68489c2bec12270af50489c244c15f10911848882be2121f090f057942436121a))))
def a0 : List (Nat × Nat) := [(788,0x2c0080030815404001d), (791,0x5c0100079038819c0a0030), (792,0x8003f41c20db05f02f017609a), (793,0xd6217e08003f41aa0bb04001fc0dc03e), (794,0x6b132e85f81aa08003f81f40dc03e), (795,0x4780ae03e01b808003e011), (797,0x55408f017807c02000f803801a009), (798,0x65d0788344098048), (799,0x19742c00e004001840aa020), (800,0xbb05b82c015e0a9), (801,0xafc11e02f00f8076037010007c022004), (802,0x5d00b082e810807a03080f807803b010007c032004), (815,0x2900790338124032011), (834,0x155025812808f017807c03c01c00c005a029012008003e004), (835,0x2aa04780bc03b01b808003e004), (836,0x7023581974aa808003c81c40dc06102f00c0040011), (837,0xff05d828013e09d), (839,0x702357858010006102c0140040011), (840,0x15502200500180080022008), (841,0x3581974aa811001800b4040011), (842,0x6b032e85c023008003881ac0a00380180080032014), (843,0x10007e838413e09d), (844,0xed465d2aa02000e205001800b4040011), (845,0x32f18d8bf20e504e8264074036), (846,0x19742e00f807282000e2030), (847,0x1d00e046af0bf035010007f03c81900a803e), (848,0x23005801c0080032005), (849,0x6b032e83841780b005782b415208a), (850,0x75638185c010007d03881bc060029), (851,0x1ac0cbc6350b803fc1f208003881b80da06601800bc05a02b), (852,0x3e41dc0af05682a413a084), (853,0x6af097838010007f03c80dc05e019), (854,0x33415409f04d0230116084), (856,0x58010007f0308160040011), (857,0x1a80be057828013e09a), (858,0xaa807102800f805e02d0150080032011), (859,0x1c08d5e55404001fc0c204d0180080032011), (860,0x1fa0d606a033417609f), (861,0x6b032e955029c11003701780a0030017808003a011), (862,0x35819741000790308178098030014808002200e), (863,0xcba5d007c03801000790308178060029010007402200e), (864,0x197c2c00f804001fc0f206102f0140040011), (865,0xfd06a827c13a08c), (866,0x6b032e83f41e20e406a027c13a099), (867,0x7e83c41c80d404f8274132084), (868,0x63408003c41a80d00570240108031), (869,0x19742fc0fc04202000fe07903701900bc03e), (871,0xbf45d108003c41a80d004200c405e011), (872,0x197caa811004001840bc030010007402200e), (873,0x2c011e04001fc0c205b02800bc04001f), (874,0xcbe0fd07c83c413a099), (875,0x6b032e97402c00fd04f82000fe0790308140040011), (876,0x358997caa814e08802100fe05e02800c0040011), (877,0x10007e83e41e20e406c035016e084), (878,0x3589974c6855407c039016c09e04202000fe061028008003e011), (879,0x17e0ba00a804c02400c203e01b80c003e011), (880,0x10007f03701840ae05001d808003e011), (881,0xfd07703901a80d005d82dc13e084), (882,0xcbe16007c02000fe07903081500a0020), (883,0x65f07e832416e0ac0500274132090), (884,0xf906682ec1500a004e8264120084), (885,0xd6208003e81e40ec06102800e0040019), (886,0xd6208003e81d00c205602a0140076020), (887,0x6b10b003e010006102d008003e011), (888,0x4001fa0f107203841600a9), (889,0x5fa08003f41e20e407082c0058028), (890,0x3811974aa808003c81b80c2030014808002200e), (891,0x3581974aa811001780b4040011), (892,0x7f03600f806002f01680a801c00c), (893,0x3811974aa806e02f00f806002f014808003e011), (894,0x3811974afc06e02f00f806002f014808003e011), (895,0x35899741fc0d4066032010007903080bc04001f), (896,0x32e85801aa08003f81e40c2020), (897,0x6af0b082000fe06e03200f806002f01680a403e004), (898,0xd6265f072035010007f03c818407c020), (899,0x197cbf45d12aa04b825812805602a00f206e02680bc05200e), (900,0x2e804b417406e01f00f007603001780a8052004), (901,0x35883901a808003f81e40b003e01c0080032005), (902,0x35795502220e4070021010007f03201800a803e010007c022004), (903,0x1ac0cba10007e83c41dc0b0), (904,0x65f2aa0440060029010007c022004), (907,0xd6065d08882000fa07901800b4052011), (908,0x1e20e405f02bc15a084), (909,0x2fc15502200ac0540140040011), (910,0xcbe0f107202f814009f), (911,0x6b032e82000fa0790308140098030014808002200e), (912,0x35885801f008003e81840a0020), (913,0x35897e02200ac0540140040011), (914,0x3c41c80d405f028013e084), (915,0x1f00e00548280132085), (917,0x1d58e066b032e955007c02f016808003e011), (918,0xcba5d00b0838013c03e01800bc040011), (919,0xd6255404001f40e806102a014007602000f806c02e004), (920,0xd625540bc04780fa07903081780a803e01b808003e004), (921,0x220050010004401c005), (922,0xcba55407001b80c003e01780b4040011), (923,0xf107203781a80ad054827c13a084), (924,0x70331b174425c0ae05601c80c803e01b8048022004), (925,0x1f00e006a03341760a90500274132084), (926,0x197c17408003e81e40c203e01d80dc04201d), (927,0x8003901c20de06a0280132084), (928,0x35884780a803b01b808003e011), (929,0xcbe11f05d02d810007d03c80f8076037), (930,0xe407083741a80a90500274132084), (931,0x3581974ba011e03f817807c037010007c03a011), (932,0xd6255408f01fc07c037010007c03a011), (933,0xcba5d005b02000fe07d03c817807c037010007c03a011), (934,0xee07203841a80d005d8274132084), (935,0xd625d004f026010007f03e81e40bc03e01b808003e00e), (936,0xeac72d32f95502f814e07083501a00bb05b828013208404001f40e806e02f012002200e), (937,0x35885f02f014e06a02000fe07d03c81b80bc05702a014009200e), (938,0x32f955029c11004201b80bc030010004401c004), (939,0xba00d505d82dc132090042008403e011), (940,0x1da8cba17c0bc02000fa0790320134076019), (941,0x1c0c1c808003f81f40f206402f013407c03b), (942,0x35897402fe09e04c02000fe07d01f00ec04000e), (943,0x35883c41c20d405001fc0fa079032015009203c01800a4048011), (944,0x7e03841a80c905f02f01760b70500270132084), (945,0x440092030014807402200e), (947,0x6b132f85f01f008003f81f40ac01d), (948,0x197caa8110018008003a011), (949,0x32f9550220030010007c032011), (950,0x2aa044009a0200088038010006), (952,0x44009a02000e804401c008), (953,0x197caa81100180080032011), (954,0x65f078838414007c), (955,0x65f078838416007c), (956,0x174013809801f80e006002d010007c022008), (957,0xe407083501a00bb05b82bc13a084), (958,0x4001fc0fa07603a01b80a004d01f00b403a00c), (959,0x68832e84401c20a004c82580a0030014807402200e), (960,0xd6065d03e81e406002000e806402200e), (961,0x6b109782000fe07903700f806e019), (962,0x5f8078839017c0af0480238108031), (964,0xcba55406a81f40f20300100074032011), (965,0x65f2e8027013008003e81e4060011), (966,0xcbe0b603e81e407c03b01b80c005e00e), (967,0xcbe08003f81f40f202000e806402200e), (968,0x32f85fc10007f03e81e403a019), (969,0xcbe55404001fc0fa07901f008003e019), (970,0x6b12aa035010007f03e81900a803e010007c03a004), (971,0xfe07c03901bc0d4068033417c0b805b82c815e084), (972,0x28813406002d014808003a014), (973,0xd6265f2aa00f80760300178080032011), (974,0x6b12e8044013809802800c0040011), (975,0x70232e955010007f03e81b80bc05001d808003e00e), (976,0x1d00e0465d2aa02000fe07d03201780a805001f008003e00e), (977,0x3581974ba05540880278138090018008003a011), (978,0x2aa05840c205e02800f806e030010007c022004), (979,0x3811abcaa811e030815007c037010007c022004), (980,0x3811ac0cba554040018407c037018008003e011), (981,0x1ac0cba5540b083800c203e018008003e011), (982,0x1c08d5e5d008f027813805602a00dc04000e), (983,0x6b132f858010007d03081780a0020), (984,0x6b132e84441c008001f00dc03e011), (985,0xd6265d0b0021410007d03081780a0020), (986,0xcba10007c835416e07e), (987,0x32f85f02f013607f03e01c80b604001f40dc06402f00f806e016), (988,0x1abcba055507f03e016c08002f00f8070037013008003e016), (989,0x65f07f03e01c80e006a020007c020), (990,0x35819740fe07903080dc03e019), (992,0x1974ba055404e01b80bc03e01e00bc05202000f8074032004), (993,0x3811ac0cba0e003e81e403a019), (994,0x35819740fa079030817803a019), (995,0x3589974ba00e004f026010007d03c80dc05e020), (996,0xd5e65f2aa03801a808003081780b003e010007c03200e), (997,0x4001fc0f203701800bc04c01f), (998,0xd6065d04001f40f206102f00b4052020), (999,0x1974aa811e07000f806e02f010007c03a004), (1000,0x6b132f83500fa07903080b4052020), (1001,0x1ac4cbe55407c021010007903081500a003e01b808003e004), (1002,0x3589974aa811e070015807c037017808003e01d), (1003,0x32f84bc0fa07901800bc05a029), (1004,0xf1072033016c0af0500264122084), (1005,0x1e20e406a02b4140091), (1006,0x7903380f807003001780a404800e), (1007,0x65d2e8038013c09c04c02000fa07903080f805e020), (1008,0x1e20e406a02a4140091), (1009,0x32f82000fa07903081780a003001680a4048019), (1010,0x65d2e8033019009c04c01f40f2061), (1011,0x1e20e405f02dc15e091), (1012,0x1fe0ee07203801a80d006602f81760b704e026411c084), (1013,0x6b032e858410007d03c808003a019), (1014,0x6b12e8026010007d03c818404001d), (1015,0x358997c2f817808c02000fa07a03c8184040019), (1016,0x1ac4cbe17c0bc04601fe0e406a02f810007d03c8184040019), (1017,0x6b032e82000fa079030808003a019), (1018,0x35882000fa07a03c80f807602000f807403200e), (1019,0x64031c17c0b805b82c815c0a8), (1020,0x1dc0e406f03501a00c805f02e016e0b205702a011c084), (1021,0x1dac1e20e406a02f80fc078), (1022,0x5d006a83401900be05d828013e098048823810808003e81840bc050), (1023,0x3ab1cb4bf45d12aa04b01a80be05d82dc15c0ac054026410807d01d00bc03a004), (1024,0x197c1fc0fc070020007c020), (1025,0x6b132f97e81a80ac054027810007f03e80f806002f), (1026,0xd6065d0b003f01c00800308178040019), (1027,0xd626af2aa04bc1c0085030815007c038010007c03200e), (1028,0xfd07c83c41c80d4068026411c084), (1029,0x3fc1f20f10720350160084), (1030,0x65d2e802700bc03e01c00bc05a029010007c032012), (1031,0x1ac4ba011e04f026010805401f00ec040004), (1032,0x32e974013805e01f00bc05a029010007c032008), (1033,0x1ac425e08003f81f40dc05e02e015007c03c), (1034,0x358997425e0e004001fc0fa06e02e00f8078020), (1035,0x35819741fc0fc07002000c202d014808003a019), (1036,0x32e83f810006e02f00f807003701800a404c005), (1037,0x1fa0f907883901bc0d406802ec11c084), (1038,0x31a058416c0ae05401b807c030), (1039,0x65d2aa04b81fc080037017807c03701800bc052026), (1040,0xba05540b0827013007d03080dc052020), (1041,0x1f20ee07203501a00bb05b827c11c084), (1042,0x4001fc0fa06c030817007602f), (1043,0x55404001f40c205e017807403200f), (1044,0x6b132f97e8aa80d405602a010007f03e80f806002f), (1045,0x1ac41f00e4070035017c081), (1046,0x76a35781f40e4064030814009202f01680a403e019), (1047,0x1ac0cba55403700f806e03001780a4040011), (1048,0xd6065d2e804001fa0f107703340a003801680a402200e), (1049,0x35816c07c03b016808003e00e), (1050,0x197c25812805b02040f2072037019007c03701800bc05a02a014804801c004), (1051,0x2bf155016c07602f00f806e026010007c014004), (1052,0xb603b00f807003701800bc04c023), (1053,0x6b106b81840ba01d), (1054,0x6b132e97401c009e04e026012005e01f00c004000e), (1055,0x358955023806102800ec07003000e806402200e), (1056,0xaa805001d80dc06002d0148080022004), (1057,0xcbe55409782100dc05e018008002200e), (1058,0x18d01f20f10570240062011), (1059,0x35897e02000fd07c83d01d00d405d82b015009e04802140c205402800f806e011), (1060,0x8f81fc0c205e02d813407601f), (1061,0x1ac4cbe55406a017807c030010007c03a011), (1062,0x1ac429c11807703841bc0d9068032411c06e02f01500a0038010006402800e), (1063,0x4001c80e106a027c132084), (1064,0x65f2e803f01f00300100074032011), (1065,0x10007f83f01f00f107203841a80d006402e8130084), (1067,0x55402680ec06202d00e8064022009), (1068,0x6e01f00ec06002f00e806402200b), (1070,0x55404201fc0dc05e02800bc05a02000f8064022004), (1071,0x3e813406002d015008002200e), (1072,0x55403c812406002d0148080022008), (1073,0x75638181f40bc03e01b80c005e02d015008003e019), (1074,0x75638198d8ba20a803e81e407c03701780b405400e), (1076,0x3f81e80dc05702480f806e019), (1077,0x3ab1c0c0c805e01b80bc05202000f806402200e), (1078,0x35897e01580a804801a00a00380148098040011), (1079,0x75638181c80d006401b80bc05a02900f804801c004), (1080,0x75638184b80c803701800bc054011), (1081,0x75638184b80c803e01b80bc052011), (1082,0x6b10b003e010006102e008003a011), (1083,0x2aa04400c2030014808003a011), (1084,0x1f409a02d014808002200e), (1085,0xba009e04e02400fa04d01d80c0040011), (1086,0xeac7032aa01900c205001d80c005e02000f804401c004), (1087,0x6b10b003e010007f030817809a020), (1088,0x1ac41fc0fc07c01fc0f203c01d80dc03a019), (1089,0x32e95501980c803e81e40dc03e01780b4052004), (1091,0x358835010007f03e81900a803e01780b404c00e), (1092,0x75638185c010007103601900c2030), (1093,0x1ac42c011e07c02000c203e01d808003e011), (1094,0xff07c838413a091), (1095,0x10007f03881b00d605e01f00ec06002d), (1096,0x8003f81f40f2071035817807c02d), (1097,0x6b132e83841b80d4066028013208003f81e40e206402f015007c030), (1098,0x35882000fe07903881b00d005801f00ec06002d), (1099,0x1ac410007f03c81d80e206802c00f806002d), (1100,0xba05540880278130090042014006002d), (1101,0x2aa04400a00300168080032011), (1102,0x1ac4cbe17c09602000fa07903881a406002d), (1103,0x32f95502200300168080022004), (1104,0x6b132f85c01c8080038819006002d), (1105,0xeac72d34485c01fa0f907083780e206e034014006002d), (1106,0xd6255408f02100fe05401b808003e004), (1107,0x1d58e0665f07203781a00b005782b015208403c81c40d2064), (1108,0x1ac41f80e4057824010807903881a00c805402800f806202d), (1109,0x76b07e03e00e206802a80c005a01d), (1110,0x32e9740aa805e02e016007c038016808003e01d00c805001c004), (1111,0x1ac4ba011e04f026010805401f008003a004), (1112,0x8003c81c40dc06c0340154070030), (1113,0x18d01c80be048821005c028), (1114,0x1d58e060e405f02dc15208003f81e40e206c03401900b00360180080032014), (1115,0x197c25808003c81c406002d014808003a019), (1116,0xeac70332e85c01ca08003e81c40c8030), (1117,0xd626890be03841ba08003f81f40e206e03600c005a01d), (1118,0x1c0ccba08003f81f40e206e03601a40b805501f00f006001d), (1119,0xb881fc0ce05e02c015c092016), (1120,0x32f83fc1fa0f907203841a809e), (1121,0x6b108f82000fe06e03381780a803e01e008003a014), (1122,0xcbe10007e83e41c80e106f034016e08e), (1123,0x1d58e066db32f97e8ba210007e83e41c80e106f034017607103700c005a01d), (1124,0xd6265f0be05e025808003e81e40e206402a00c005a01d), (1125,0xba410007203841a809e04e0240108021), (1126,0x36d85f82380fd06a02f81760b805b827c12008003f81b80bc03c0100074028010), (1127,0x1ac4cbe55404001fc0f207101f80ec06002d0100074032014), (1128,0x1c20d405f027c132084), (1129,0x6b132f84001c20d405002000f207101f00c005a01d), (1130,0x358997c2000f8070835014009f03880c005a01d), (1131,0x1ac4ba010007f83e41c20d404f01f40e205001800b403a011), (1132,0xd6265d07e03e01aa07101800b403a011), (1133,0x32f82000fa07903881b80d8050016808003a019), (1134,0xcbe0e106a02c0132091), (1135,0x6b132e974013c08402f015407c038016808003a019), (1136,0x35897401c80d404f026010808003f81e40c805401f008003a004), (1137,0x3ab1c0ccbe0e406c034015209103c81c40d2064), (1138,0x32f84001fa0f8070835018e098), (1139,0x1fe0f907083501760af), (1140,0xd625d008f027813008402a00f803a004), (1141,0xe106a82a4132091), (1144,0xcbe0fd07c838418e0a9), (1145,0x6b132e97e01f80ee072035015009e048823810807103080c005a01c), (1146,0xd6265d2e803e013c098038818406002d), (1147,0xcbe17e04001fc07601f), (1148,0xf907703901a80d004e8264122084), (1149,0x1ac4ba011e04f026010805e02b80ec040004), (1150,0x17401c80d4058024403c01c), (1151,0xd6265d06a82000e206101680a4040019), (1152,0x35883c01c80d50560274102061), (1153,0x1ac4cba16006a02000c205e028013003a019), (1154,0x357955023c11c070015007c03b016808003e01d), (1155,0x358974023c0d404f02100bc05401f008003a004), (1156,0xd6265d2e805801a809804001840a001d), (1157,0x6b132f85801a8080030815004001d), (1158,0x6b132e85801aa080038818404001d), (1159,0xd6265d0b0035410006102f0140040019), (1160,0x35885f825c08003f81c40c806102f00c005e01f), (1161,0x1ac42c20e406a02000e206102f00bc05a01f), (1162,0x7f83f41f20ee06f035015209d), (1163,0x1ac41a808003f81f40e206403080f805e02d), (1164,0xcb056027011a084), (1165,0x1fe0f906f035c192096), (1166,0x1fe0fd06f036c19a09a), (1167,0xd625540b8819007c03b01800bc05a01d), (1169,0x17401aa0bb04f82600c2021), (1170,0x1ac4cba5d004f0260120080038818405a020), (1171,0x7563969b6cbf45d108003fc1fa0f9077035013a07103700ec06002d), (1172,0x1ac42e0079038818406002d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3890088c2bd40223034f0088c2b2402230af70088c044415f3033b057cc0cfc15f30d27057cc34bc15f30945057cc39fc15f300c1057cc034415f3034d057cc13e40ecd0111828a8044602960111819b8044606e20111825a80446096e0111859a80446166e0111857f804461c06011185c2804461c0a0111859e804461abe011182ce8044602220b8e857bc348c15ef0f39057bc0cfc15ef0b85057bc0cec15ef0aff057bc0cdc0a150af580a582bd616da0af5878182bd615ea0af7819d82bde067e0af7869382bde1a5e0af786c282bde1cf60af7872e82bde1cfe0af7866982bde088e0af7822582bde069a0af7803681e3215eb0515057ac0cdc15eb0371057ac12dc15eb0b35057ac2cdc15eb0b8f057ac380c15eb0b69057ac2cf40b390af3816c82bce01260af380b682bce00a60af381c582bce08b60af385cf82bce15e60af5819f82bd61a4e0af5869782bd61a5a0af5869182bd61b460af5873f82bd618d60af581a682bd60bf60af5839f82bd605d60af5879982bd616da0af582f782bd601a20af581a782bd6015e07668579c0b6415e700930579c05b415e700530579c0e2c15e7045b0579c2e7c15e7033b0579c0cdc15e70b2f0579c0d3c15e70ac90579c029c15e70c6b0579c2bcc15eb04b9057ac2f9c15eb0f65057ac2bfc15eb007f057ac2e1415eb0d8b057ac3a0415eb0f77057ac02941c750af380b682bce07160af3822d82bce15920af3816c82bce01260af3802982bce173e0af385c382bce07620af381a682bce15fe0af3858082bce0a220af3862782bce1eba037081d8c2e141d1100a785bc8029e012600a780b68029e00a600a780a28029e173e00a787578029e176600a786028029e177a00a787748029e1f4600a786d78029e1e8a00a7805380ec6026203b1830080ec6005e03b08576c2bb415f10aeb857582be215bf0adf057c42b7615ba0af2856dc2bec15b70adb057b42b6615b20afa856bc2b5c15f10ad5856a82be215a70ad3057942b4615a20af88567c2b3c15e50acd856682bca15970acb057942b1e158e0af28562c2b1415f50ac3856182bca15830ac1057c42afe157e0af2855ec2af415e90abb857a82aee15760af8855cc2be415730ab9057a42ade15ee0ab7855b82bea15670ab3057c42ac615620afa8557c2abc15f50aad855682bea15570aab057b42aa615520afa8553c2bdc154f0aa7057d42a8e15460af28550c2a8415e50a9f854f82bca153b0a9d057d42a6e15360af6854cc2a6415f10a97854b82be2152b0a95057c42a4615f20a91854882bea151f0a8f057942a36151a0af88545c2a2c15e50a89854482be2150f0a87057942a16150a0af88541c2be415070a83057d42a0615020af2853fc29fc15f50a7d853e82bea14f70a7b057c429e614f20af8853bc29dc15f10a75853a82bca14e70a73057c429c614e20af48537c29bc15e50a6d853682be214d70a6b0579429a614d20af28533c299c15e50a65853282be214c70a63057c4297e14be0af8852ec297415f10a5b852d82be214b30a59057c4295e14ae0af8852ac295415f10a53852982be2149f0af70527c293c15f50a49852482bda148f0a4705794290e14860af28520c290415f10a3f851f82bca147b0a3d0579428ee15f60a3b851d82bda14730a390579428d6146a0af28519c2bdc14670a33057d428be145e0af88516c28b415f50a2b851582be214530a2905794289e15ea0a27851382be2144b0a2505794288e14460af88510c288415f10a1f850f82bca143b0af7050ec287415f50a1b850d82bca142f0a17057d42856142a0af28509c284c15e50a11850882bca141f0af70507c283c15f50a0d850682bca14170a0b057c4282614120af68503c281c15e50a05850282bca14070a0305794280615f20a01857d8280615ea0a01850082bda13ff09ff057c427f613fa0af284fdc2bdc13f709fb057d427e615f209f9857a827e613f20af684fbc2be413ef0af504fbc27dc15ed09f5857c827d615ea09f584fa82bda13e709f30579427c615f209f1857a827c613e20af684f7c2be413df0af504f7c27bc15ed09ed857b827b613da0afa84f5c27ac15e509e984f482bca13cf09e7057b4279615ee09e5857c8279613ca0af484f0c278415f109df84ef82bca13bb09dd05794276e13b60af684ecc276415e509d784eb82bca13ab09d5057b4274e13a60af884e8c274415e509cf84e782be2139b09cd057c4272e13960af884e4c272415f109c784e382be2138b09c5057c4270613820af284dfc26fc15e509bb84dd82bca137309b90579426de136e0af284dac26d415e509b384d982bca136309b10579426be135e0af284d6c2bec135b09ad057b426ae13560afa84d3c269c15e509a5857d82696134a0af684d1c268c15e509a184d082bca133f099f057942676133a0af284cdc266c15e5099984cc82bca132f0af704cbc265c15f5099584ca82bca1327099305794264613220af284c7c2be4131f098f057a42ad615ee0ab5855a82bea131b098d05794262e15f2098b84c582bda1313098905794261e130e0af684c2c2bdc130b0985057d4260e13060af284c0c260415e5097f857c825fe15ea097f84bf82bda12fb097d057b425ee12f60af284bbc25dc15e5097384b982bca12e309710579425be12de0af484b6c25b415f1096b84b582bca12d30afb04b4c25a415ed096784b382bca12cb096505794258e12c60afa84b0c258415f5095f84af82bca12bb095d057a4256e12b60af284acc256415e5095784ab82bca12ab095505794254e12a60af284a8c254415e5094f84a782bca12970af504a5c252c15ed094984a482bca128f0af504a3c2bdc128f0947057c4251615ee0945857c82516128a0af484a1c250c15e5094184a082bca127f093f0579424f615ea093d849e82be21277093b057d424e612720af2849bc2bd4126f0937057c424d615ee0935849a82bd2126709330579424c615ea0931849882be2125f092f057c424b615ea092d849682be212570af50495c24ac15f1) (ReplayFast.packedGroup 3 0x111057dc0d4415f70bc9057dc331415f70117057dc333415f70e75057dc34fc15f70ccf057dc31c415f70e63069c42be6066a0af9821f82be6165a0af9828b82be61bc20514857bc05b415ef038b057bc116c15ef0b83057bc2e2c15ef0b8d057bc366415ef04b7057bc2f9c15ef0337057bc0cec15ef033f057bc34b415ef0d63057bc361415ef0d23057bc33c415ef0af3057bc0d3c15ef0ac9044242bce06760af3819f82bce1a460af386c282bce1ac60af3869682bce1a5e0af3869382bce09160af381c582bce1cf60af3872e82bce088e0af3822582bce00da0af387b882bce00960d968088c0b64022300930088c05b4022300530088c0e2c0223045b0088c2e7c022305df0088c2bcc0223))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x61d81a7818761eca061d8696818761ac6061d86c28187600fe061d8256818760096061c857bc2f2415ef0bcb057bc145415ef0b05057bc0cfc15ef033b057bc0cdc15ef0371057bc12dc15ef0b35057bc2cdc1665011180298044615f20111819c80446067a0111857b8044215f7038b057dc116c15f70af9057dc0ce415f7033d057dc2e3415f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11180298044615f6011180888187606a2061d85e5818761792061d86928187615ee061d85c1818761b32061d825b8187617ce061d819b818760676061d857981876067e) (ReplayFast.packedGroup 0 0x11181c58044608b6011182458044615f20111819c80446067a011185cf80446028a))))))
def a1 : List (Nat × Nat) := [(83,0xcba55406a828013208003c81c405e029), (136,0x6b12aa03c01c209e03880bc0580290100074030010), (472,0xfd0708378132091), (1173,0x6b12e80440130090030814006002d), (1174,0x6b12e8026012007f038818406002d), (1175,0x1ac42fc12e03f81c40c806101f00c005e00e), (1176,0x35895501f008003881840bc030016808003e011), (1177,0xd6265f2aa039010007101800b4040011), (1178,0xd6265f0be04b010007f03e81e40e206e03080fc06002d), (1179,0x1ac4ba00fc07002000a0030016808003a011), (1180,0x65f0be04e817407f03e81c40d206101f00ec06402d), (1181,0x3f41520a004f8274132084), (1182,0xd6255407c01c40c205e016808003e011), (1183,0x7563819974aa80e406a82000e2050016808003e011), (1184,0x25c11e05f02f01760b7037017807c030017807c02c00e), (1185,0xd625d008f046013c09c04c01e406e020), (1186,0x358997c2e008003c81c40dc030), (1187,0x358997c2f81780a703f01e00e404001e40d006402f015003200e), (1188,0xd6265f0be05e01f80f004001e406e019), (1189,0xd6265f0be05e01f80f004001e403a019), (1191,0x65f0be05e010007d03c81c407601d), (1192,0x6b12e805f413c09804200f806e020), (1193,0x2000ff0708360132091), (1194,0x3589974ba00d404e02000fe07903401900bc03e010007c03200e), (1195,0x6b132e974023c0fe04f027013008404001b807c037), (1196,0xd6265d2e803f81c809e04e0260108080037019007c037), (1197,0xd6265f2fd17442e00e407083781a00ad04001fc0e2030), (1198,0x55409401a006002f014805c014004), (1199,0x1ac4cbe17007083781a00a004001fc0e2030), (1200,0x3ab1c0c2e00ff07203841a80be03881b80a0030), (1201,0x1dc0be05782b4152084), (1202,0x1ac4cbe17007f83901c20d404f02000e2030), (1203,0x358997cba011004f0260060011), (1204,0xee07203841a80ad0500274132084), (1205,0x358997cba011004f0270120030), (1206,0x381839010007f03901c40c805e02800bc03e011), (1207,0x4700da05b026808003a01a), (1208,0xba40ad04f0270130021), (1209,0x32f955023c05e01f008003e019), (1211,0xd6265f2e8035013803e018008003e011), (1213,0xcba11f06a82000fa079038808003a019), (1214,0x3969ac42fc0fd070835415a08003f81b80bc03e), (1215,0xcbe5fa2e885c01c20d006482c015a09904001f40e206e), (1216,0x1ac4cbe55408e04600fa029010007c03a019), (1217,0x3fc1f20e40708350140084), (1218,0x1c80e106a02c013a091), (1219,0x1fa0e406a034016e0b005682a412208e), (1220,0xd625d0072035013c09804202000fe079038815007c03b010007c03a019), (1221,0xc6c5d107e83901a80d005702b412208e04001fc0f2071018808003e019), (1222,0xd62554072035017c0bc05d82dc15a09e04e02100a803600f806402e004), (1223,0x6b10be03f01f00b603880f8076037010007c032011), (1224,0x2f81760b705802a4148087), (1225,0x197c10007f01d807c03a011), (1226,0x6b132e83f81aa0c8040019807c03b010007c03200e), (1227,0x3901c20de06803341600af05682a413a084), (1228,0x32f83901c20b005782b415209d), (1229,0x358997c1f80f807800dc060019), (1230,0xed665d2aa03f01f00d503881b80a00300148064022008), (1231,0x7563819974ba0554072035415a09803e81e40e206e02800c002200e), (1232,0x358974022009c04c0140060011), (1233,0x6b132f83b81c20d0050027c10808003f81e00e2030), (1234,0x70827c122085), (1235,0x6b132f83f01e007f03c80dc05e019), (1237,0x3b81ce0de06803241780b005682a411c084), (1238,0x3b81c80de068032416e0b005682a411c084), (1239,0x32f83e01e00ee07203781a00bc05b82c015a0a904c024011c084), (1240,0x197c1fa0e406f03401600af05682a411c084), (1241,0x197c1f20e406402ec1600ad0548260120084), (1242,0x65f09d04d80fe07d01d80e006e02f), (1243,0x197c1f20e406f03401760b605802b815a0a904c024011c084), (1244,0x6b132f81fc0fa07101d80e006e02f), (1245,0x32f83e41dc0e406f034016e0b005682a411c084), (1247,0x358997caa807f03e81c40d003e01d80dc05201d), (1248,0x32e955025c0e501d80c005e01f), (1250,0x1ac41f0080038818407c03b017808003e01d), (1251,0x6b10b002000f2071030816004001f), (1252,0x75638185c010007d0388140060029), (1253,0x1ac42c011e04001840a003b01b808003e011), (1254,0x75638185c010007d0388140092030), (1255,0x15f82c205e02800f8076037018008003e011), (1256,0xba40ad04f02700c2021), (1257,0xeac7030b8039010007d03c81c40a0030), (1258,0xc905c02d815a0a90500278132094), (1259,0x7703901bc0c905b82c015c0ad054827813a090), (1260,0x5d005682780c2021), (1261,0xd5054827c132091), (1262,0xd405e02c015c0ad050027c12c091), (1263,0xd625d00a6047023009c04c01e40e206102f0134062020), (1264,0x6b12e8052022009804801a00b0050024808003a004), (1266,0x6b132f81e40e20640308150060020), (1267,0x1aa0b8056827c13a099), (1268,0x197c1f20ad054828013a099), (1269,0x32f83e41900ad0500274132090), (1270,0x63406a02b815a0a004c82440e2031), (1271,0xeac70332f85c01000710320140060029), (1272,0x6b132f97401a809c04802000c205e02a00c004000e), (1273,0x65f32e9740aa811c08c027010007d03081780a002000f8074032011), (1274,0x6b132f97402e209e04201b80a8030010004401c004), (1275,0x1ac4cbe1700b002000e206e0308178060020), (1276,0x358997cba009e04202000e206e03081780a8030010004401c004), (1277,0x3fc1fa0f9072035015209d), (1278,0x3589974ba011e08e035013c07f02f00ec04001d), (1279,0x2aa04400e2061014808003a011), (1280,0x358997cba00e406a02bc15a09e04e021010006102f0150040004), (1281,0x1d58e0665d31a05c015c0a804282000e2061), (1282,0x3589974aa80d504001c40c2030010007402200e), (1283,0x10007e83d01dc0e406f03501900c6056824411c084), (1284,0xdc05e027c13a085), (1285,0x6b10be047010007f03e81c40da06102a00ec04001d), (1286,0x197c2200f906602c01520a4010007402200e), (1287,0x3e41dc0e406f03341780b005682a411c084), (1288,0xeac70332f95502f814808e02000fa071030817809203b018808003a011), (1289,0x32f858410007103701b40d205e028013406000e), (1290,0x197c2f814e08e04600fa07103701840bc04d010007403200e), (1291,0x76b07f83f41f20e406f03501920ad), (1293,0xcbe17e04001fc07602f), (1294,0x3e41e00de06482b815a0a904e8238108031), (1295,0x2fc03901a80a803880c403c01c), (1296,0x31a02b815007102480dc04801f), (1297,0x76a35795500e406402a00ec06002f010007c032004), (1298,0x1d00e0465d2aa03800dc06402f0140076030017808003e004), (1299,0x4001c40c205e0280134078030017808003a019), (1300,0xaa811c05f02ec16e0ad04201f409a02000f8074032004), (1301,0x3811abc10007f037015006002f013008003e00e), (1302,0x17401a80be04f8210042011), (1303,0x2000e206e03081780a004901800a4040019), (1305,0x17401dc0e4070835015a099042008403e011), (1306,0x1fe0eb05f02ec16e0ad), (1308,0x7e03e41c00d405e02a014009d04c8240118084), (1309,0x7703901c20d40568274132084), (1310,0x3811974aa811103701780a003e010007c02200e), (1311,0x5d02aa047813c098038815007c03701780a404001d), (1312,0x2aa01b807c03001780a404001f00c8050014004), (1313,0x1c08cba554072035017c0bb05b82b413c09c042015007403600f806402e004), (1315,0x1fa0f906a02ec16e09f), (1316,0x10007f03f41e80cd05d02c015a091), (1319,0x2000fe07c832418e0b6), (1321,0xe806ed097019007c03001780a404c00e), (1322,0x1abc1f0080038813407803001680a403a00c), (1323,0x1c08d5e55409b81e407c037010007c032004), (1324,0xd5e0f804001c409a03c01800b405201d), (1325,0x68028012208e04001e40e206c01e00c005a029), (1326,0x8003f81e40e806e03400f806e01f), (1327,0x4001c40dc04901800b4052019), (1329,0x6af070034014009104702000f207103701800a003c01b80c005a029), (1330,0x68028012208e03c81c40dc04d01e00c005a029), (1331,0x65d07002000f2071037019c0c005002480c0052024), (1332,0x2000ff07c82dc15e099), (1333,0x19741f00d0050024411c08003881b00c805001d80e005a029), (1334,0x68024411c08003c81c40d805001680a4042019), (1335,0xcba0e0068028012208e04001f40e206002680e005a029), (1336,0x8003e81d00a204d01e00c005a029), (1337,0xd5e0f804001c40a004d01e00b4052011), (1338,0x1974aa817107001c40c003b01680a4022004), (1339,0x35783e0100071032013407002d014804401c008), (1340,0x35783e010007102680b405201d), (1341,0x1550100071037014009a03c01b80b4052019), (1342,0x1dc0db06803181760a004e825012208e), (1343,0x2000ff072035016e0af), (1344,0x32e95501c008003c81c40dc06002f0140092030014809001c004), (1345,0x1abc13207103081780a004d01680a404001d), (1346,0x1abcaa80f804001c40c805e02680ec05a029010007c03200e), (1347,0xcba0e004001c409a02d014808003a019), (1348,0x1d00e046af2aa035010007f03c81900a803e010007c032004), (1349,0x9843f307703a01bc0d006501a00bc050), (1350,0xe807173811abcaa807f02a00bc05a029010007c032004), (1351,0x3811974aa806e02c01500a004901f00c0052024010007c032004), (1352,0x71030814009a02d014808003a011), (1354,0x2000e204d01d80bc05a01d), (1355,0x8003881b00a003701800bc04c01f), (1356,0xdc06c02680c005e02d010807c01800b), (1357,0xd406482b41520a004f0274132084), (1358,0x1f20e106e03501a00a0), (1359,0x19742e00f804001c40c805002480c005e02d), (1360,0x19742e00f804001c40dc064028012406002d), (1361,0xcba17807f02000f207102d0160092037), (1363,0x8003f41f20f407203801bc0db068033415e084), (1364,0x34019a0a90500274122084), (1365,0x15f8aa80f906682ec1700a004e8264108004), (1366,0x7303901bc0d0065032015e0a90500274132084), (1367,0x2000ff07c83901a80be), (1368,0x6a03341520a004f8274132084), (1369,0x8003881b809a030016808003a01a), (1370,0x1c80de06a03401600af05682a4132084), (1371,0x7203841a80af05682a4132084), (1372,0x6af0b805801c008003881b80a004901800b404001f), (1373,0x174013809803c81c40bc05002680c005e02d010007c02c007), (1374,0x2aa01b80a003e01800bc0400170088038014004), (1375,0x1c80d405f02ec1700b705682a411603a), (1376,0x7101f00ec05e02d010007402200e), (1377,0x1da8cba0e004001c40c805001800b4040019), (1378,0x7c83781920a9050027c132084), (1379,0x3811974aa811c08c03f81f005001f80ec06002f0100074032011), (1381,0x3501760b705682a413e084), (1382,0xcba0d404882000e206c02f014006e030017808003e019), (1383,0x32e838010007f03881b80c805e028013406002f016808003e019), (1384,0xc6855405701c407c03b0168080032011), (1385,0x7f83901920bb05b82b4152088), (1386,0x2aa01c40bc05001f00bc04001f0088038010004), (1387,0x55409704780e205e01f00c005e02000f804401c004), (1388,0x1fa0a904f8274132084), (1389,0x2000fd07c83d01dc0e006f033413a08e), (1390,0x7f83901c00d406802ec16e0a904e026411c084), (1391,0x1c08d5e11e08e01f407c03b010007c03a00e), (1397,0x1c40d0037014807c032011), (1398,0xaa807103080f806002d00f806402c011), (1401,0x6b12fd95502000ff01800bc04001f), (1402,0x3b595501fe0e105002600f203001780b0030010), (1403,0x3e41c20a004c00b0030010), (1404,0x5f807080b0030010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33d00d1c2cf40347059d00d1c2d340b150159823e80566046a01598584810fa02ab0c5700aac2dac1b35011185bc80446028a011180ac804461a0e011185db80446176a011185d980446177a0111868b804461f460111877b8044607460111871c80446067a0111809d804460c02011186698044606720111801780446066a0111821f804460a220111862b804461dda011180a98136201230af90048c0ce40123033d0048c0d04012303450048c04440123037d0048c0d1c01230d210048c35f401230d170048c346401230d1b0048c347c01230d1d0048c11ac012303430048c334c012305b10048c0cfc0123033b0048c221401230b8d0048c397c012301790048c196401230e7f0048c05d401230bc90048c2db401230b2f0048c3d94012305170048c0dbc012303710048c30a4012301530048c024402ab035100aac0d4c02ab055f00aac116c02ab059303d040246068e009181a180246067e0091819d80246171a0091819c80246067a0091868b80246165e0091828b8024606de009181b8802461852009180a98024605f6009186eb802461cbe009185b6802461eca009185e48024602ea009185bc802461a3600918669802460682009181a28024606fa00918235802461a3a0091868f802461afa0091869080246173e0091858e8024605760091822d802460b26009182f8802461fb60091834f802461aa6009181758024603460091805280246019e009184a6802461956009181b08024602aa00918048825e60a12097981ea825e601da097980b2825e60a7e0c3080d1c054c0347033900d1c0cf403470f6500d1c127c0347059100d1c068c12f30b4d01ba40f6e08b603db819c80f6e067a03db87b280f6e1a3603db866980f6e1a4203db85cf80f6e1dca03db858f80f6e014a03db805580f6e1e5203da8442c0cdc110b05150442c12dc110b03710442c2e0c110b0b3707014196600a6065981a38196606860659819f8196606760659868c819661a2e065986be81966171a0659872f819661cfe065985e48196602f20659858382c2a02f3033700bcc144402f304b900bcc2bfc06e1011185cf8044602960111809f8044607160111822d80446022201798442805e606a2017985e5805e617920179850c805e615ee017985c1805e61b3201798572805e6096e017980bc8196602f6065985f381966066e0659817d8196619de0659859a819660676065980a9819661c020659819f819661a5e06598696819661ac6065986c2819661a46065981fc8196619e2065982568196601ae0659833a81966069e0659847681966069a06598191819660cb2097984bc816ca0ceb0c6b033ac36740ceb0bcb033ac2cd40ceb0e01033ac0bec0ceb0d81033ac311c0ceb06750638c283c17710a1985c6828660c3a0ccc8442c0e2c110b045b0442c122c110b013f0442c05b4110b0885050cc2e0c14330b8b050cc2e3414330d99050cc2b94143304b7050cc05e41433017b050cc33bc14330be7050cc0cdc14330b51050cc2cd414330153050cc0cec14330e01050cc0cfc14330d2f050cc34b414330d63050cc361414330d23050cc0fe414330367050cc33c4143304ad050cc01a4143300d7050cc286418e3034f0638c2b240cfd0a19819d82866067e0a1986918286616a20a19859a828661c020a1986778286602a60a19817d828661cf60a19872e82866088e0a198225828660b7e0a19816d8286605960a19800d828661b420a19878c828661c660a1981af8286607ee0a1980a38286602420d588442c05b4110b038b0442c116c110b0af90442c2864110b0afb0442c1504110b033b0442c0cfc110b0d270442c34bc110b0d2d0442c358c110b0d850442c39fc110b0cd30442c17ec110b0c710442c05dc110b01790442c05ec110b0cf10442c310c110b08850661c2db4069d0c7182a0831c606760c71819f831c61b0a0c718669831c61a4e0c71857d831c61a5e0c718721831c61ac60c718696831c607160c71822d831c6027e0c718627831c618e20cc381a78330e1c4a0cc384428330e035e0cc3860f835ca18e30c6b0638c2bd418e30d6f0638c39cc18e30f0b0638c05341ef50541828a81506066e054186eb8150606de054181b881506096e0541872881506170e0540857dc145415f70eaf057dc348c15f70bb3057dc2ef415f7033f057dc33dc15f7033b057dc2e1c15f70c4f057dc0dbc15f7054101b84286602da0a1981c58286608b60a1982458286606720a19819e82866173e0a19809f8286616f20a19830e82866069e0a1985648286615f60a1986388286606760a19819f828661a4e0a198697828661a5a0a1986b1828661b0a0a1986d1828661cfe0a1987128286619a60a1981a682866162e0a19850d828661ed60a19850c8330e088e0cc380a98330e08960cc385a58330e0ec20cc385c08330e088a0cc380a68330e19860cc580558331601820cc58068833160ea607668638c05b418e3038b0638c116c18e3061d0638c2b2418e3034f0638c2de418e303390638c0cf418e30b9f0638c0cdc18e30b2f0638c12e418e305170638c2f9c18e30f650638c01fc18e30dd70638c0dbc18e303710638c36a418e30c290638c0d3418e302df0638c0bac18e305890638c2c4c18e300e50638c2c5c18e304cd0638c0cfc18e3036d0638c174418e30b4d0638c148c06e90b2f857f82cbe08620b2f85a982cbe1e260d72857fc2cdc1bc10afb81c582bee08b60afb830e82bee069e0afb85bc82bee02b20afb869182bee17660afb85de82bee1e720afb877b82bee1c4a0afb819f82bee1e8a0afb85c282bee02760afb819d82bee19a60afb81a682bee066e0afb847582bee09720afb803f82bee07b60afb806b818d211d70d230475c0cfc11d7033b0475c3abc11d70b870475c23ac15f70c4f057dc3d740861061d85b6818761726061d878181876199e061d876e818761aa2061d819f818760676061d830e82bee0a2e0afb81b782bee18860370830ec35440c3b033f030ec0cec0c3b0d9b030ec3a0c0861) (ReplayFast.packedGroup 3 0x4d985be813661a1e04d9817f83c820347014b00d1c2cd403470b3700d1c315c0347015500d1c370c03470e5100d1c38dc03470b9100d1c380c0347015300d1c0cf403470ce300d1c2cf403470e7700d1c357c0347059d00d1c0ce403470e3900d1c3a5c0347012f00d1c051c03470b4d00d1c0cd403470cd300d1c0e1c0347053100d1c10e40347051100d1c00640347004b02a94056600a6015980a28056608fa015985cf805660296015980ac8068e034604d980c6813660a2e04d9858480cd203470b3500d1c2de40347016d00d1c3f940347047d00d1c313c03470b3700d1c315c03470cbf00d1c338c03470f5d00d1c055403470dc300d1c380c0347015300d1c055c03470eb300d1c3a5c0347))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x339026cc0cf409b30341026cc346c09b30d1f026cc347409b30b0d026cc0d1409b30b7d026cc0df409b30153026cc0dac09b30467026cc012c09b30eeb026cc1f3c09b3019f026cc2d3406e9027b823e809ee0222027b85bc809ee027e027b80d1809ee046a027b821f809ee04f604d9819c81366067a04d986e181366161a04d9828e813660e26) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3470088c0d0c0223033f0088c2e7c0223011100acc056404f7027b026cc063409b30517026cc06a409b30197026cc06ac09b30be7026cc0cd409b305b9026cc2cd409b3) (ReplayFast.packedGroup 0 0x88c2de4022300530088c11f40223))))))
def a2 : List (Nat × Nat) := [(72,0x15501e00e104f01c405e02c0100074030010), (136,0xaa80f0070028013c099038818005e02c014808003a010), (170,0x7f82b4132091), (188,0x17e81c209e04c80b003c010), (209,0xd60554070035015a0a004f026412206e01780a404001d), (493,0x3b51ac0bf255407f03f01f008003c81c407c030017808003e01d), (672,0x2fd038414009801600a0030010), (782,0x3fc1c20a004c80b0050010), (812,0x35819741c209e04c81c405e02c014807402000e), (826,0xff07c83841a80b005702b4152084), (1090,0x2fd03901c20d404c00b0030010), (1141,0x1c20d504c8244058028), (1292,0x3e41c209e04c80b0050010), (1405,0x70835414009801600a0030010), (1407,0x7082b4132091), (1431,0x2fd03841a80a004c8244058028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18d85bc806361ae2018d86bb806361602034c808fc0e2c023f045b008fc0d44023f02d9008fc2d94023f0b79008fc2dbc023f0d47008fc35dc023f034d008fc17ec1601011180598044606720111819e804461a82011187308044616ca011185b180446134a01118765804460762011182e5804461cca011180a9804460136011187c58044617a60dc2804dc0e2c0137009b0088c0d4408b500b385e483e320137038b004dc116c0137034f004dc014c01370b9f004dc024c013702d9004dc2c0c01370afd004dc0dd401370bf30330402461656009180a580246027e009180488026e08fa009b81a38026e0686009b819f8026e0676009b80888026e0166009b828a8026e03be009b80dd8026e0302009b80e78026e066a009b86eb8026e166a009b85a88026e05f6009b87008026e0672009b819e8026e1a2e009b868c8026e0136011f810d8047e19ea011f86878047e0e26011f82e28047e0b16011f82428047e023e018d832480f1201370515004dc0cd401370339004dc0cf401370341004dc0d140137037d004dc0dac0137045b004dc2d4401370b35004dc38040137047d004dc345c01370e03004dc346c013702fb004dc0d1c01370343004dc0cfc0137013f004dc05b40137009b00c6c2b24031b021d00c6c01fc031b04d900c6c09ec031b071300c6c0dd4031b064b07a04026e0a2a009b819a8026e0672009b819e8026e0682009b81a28026e06fa009b81b58026e08fa009b868e8026e1a36009b868b8026e16a2009b85f38026e0432009b82dc8026e0bbe009b81a38026e0686009b819f8026e0676009b819b8026e0a1a009b81b48026e173e009b80b98026e0136018d862a806361ab6018d873d8063602a6018d81ba8063606da018d816b806360f9e018d816d806360596018d800d806360096018d8034806361c66018d828d80636008a018d8020806360c1e0e2a804dc145401370335004dc0ce40137033d004dc0d0401370345004dc0df40137036b004dc116c0137047d004dc348401370b51004dc2e7c0137013f004dc05d401370bef004dc388401370713004dc0bac01370d0f004dc084c0137094d004dc325c0137009b00c6c0344031b016301ea402ce08fa00b381a3802ce068600b3819f802ce067600b385cf802ce027e00b385bc802ce04d200b380c6802ce0a2e00b380cb802ce032200b385f3802ce066a00b386eb802ce166a00b3817d802ce1c0200b3819c802ce067a00b381a0802ce1a2e00b3868c802ce1a3600b3868f802ce1a3a00b38777802ce068a00b381be802ce06d600b3822d802ce016605bb80d5816ee08de05bb8313816ee1a1e05bb81a6816ee0e2605bb80a9816ee0b1605bb80d6816ee01ce05bb87b7816ee0b1205bb806b816ee033e05bb83e7816ee169a037482c5c36740b170b3502c5c312c0b170c470507402ce0b1600b3828b802ce066a00b3819c802ce067a00b381a0802ce068a00b381be802ce06d600b3822d802ce08fa00b3868d802ce1a3200b3859a802ce1c0200b3817d802ce068e00b381a1802ce067e00b385cf802ce027e00b380b6802ce016605bb8564816ee035a05bb803f816ee09b205bb813d816ee0e2605bb8677816ee06ea05bb8687816ee13c605bb81df816ee1aba05bb8090816ea016705170059c0cd4016703390059c0cf4016703410059c0d140167037d0059c0dac0167047d0059c347401670d1b0059c345c01670b350059c3804016701a90059c16e401670be70059c0d1c016703430059c0cfc0167013f0059c180401670cef0059c356c01670e7b0059c054c016703750059c0db4016705ab0059c0b5c016707cf0059c0b6c0167001b0059c012c0167005d0059c01a401670e330059c146c01670da10059c011401670df50059c02cc09ed0601859a818061c02060186238180608fa0601868b8180618960601868c818061b3a0601817d8180617de060185ba818060e26060186878180613c6060186f5818061a16060181cd81806063a0bc682c5c145c0b17033502c5c0ce40b17033d02c5c0d040b17034502c5c0df40b17036b02c5c116c0b170eef02c5c11f40b170d1d02c5c347c0b170d1b02c5c2cd40b170e0102c5c2f9c0b17034702c5c0d0c0b17033f02c5c2e7c0b170c4302c5c2cc40b17017502c5c054c0b170b6b02c5c06b40b1704d902c5c318c0b170f6f02c5c16240b1700d702c5c067c0b1707cf02c5c2d3406e904d980a981366067204d9819e81366068204d981a28136608fa04d9868e813661a3e04d9868d8136617ce04d981a381366068604d9819f8136604f604d981ba81366169a04d981b6813661e9e04d9806b8384a04f70eef013dc1f3c04f700d706d6409a608fa026985bd809a604ce02698134809ee04ba027b85a9809ee1e260d728134c2dec04d30b790134c2cd404d30b370134c370c04d30e030134c0cf404d30e010134c0ce40879026785bd8099e1766026785de8099e1e2a02678133809a6177602688088c2cac022300910088c11f4022303470088c0d0c0223033f0088c2e7c022300530088c044404f70515013dc077c04f70219013dc06ec04f70181013dc0cd404f70b35013dc16e404f70be7013dc0ce404f70b09013dc0cf404f7021b013dc0d0404f70d1b013dc347c04f70d1d013dc2c3404f70bcb013dc0d1404f70c55013dc0df404f70153013dc0dac04f70467013dc012c04f70eeb013dc1f3c04f70205013dc2d3406e901118029804461656011180488044608fa011181a38044606860111819f8044606760111819b80446173e01118088809ee16f6027b872d809ee0a2e027b80d4809ee032e027b85f3809ee066a027b82dc809ee166a027b819c809ee1612027b819e809ee0356027b81a0809ee1afa027b868b809ee1a36027b868f809ee1a3a027b8586809ee068a027b81be809ee06d6027b80ac809ee035a027b803f809ee08ce027b86fc809ee0096027b8775809ee0f9e027b80cf809ee1d9a037480acc0ce402b30be700acc2c3c02b30e7b00acc006c06d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb65008fc2e1c023f0b63008fc2694023f0ecb008fc0ec4023f0aff008fc2cbc023f0e6b008fc3b6c023f0255008fc097c023f033b008fc095c023f02d7008fc26e4067d011180598044606720111819e804461a82011185b280446173e01118029804460222011f808f806361f16018d868c806361a36018d80ba80636170a018d86bb806361cd2018d8669806361dca018d80a9806360726018d805481232023f0053008fc02cc023f0d41008fc2e7c023f038b008fc116c023f0351008fc047c031b034f00c6c2b24031b018d0109c054c04270b610109c0e4c0427002d0109c1984042700b10109c2fcc0427056f01f1406360166018d81c58063608b6018d81a88063605b2018d86a08063616ca) (ReplayFast.packedGroup 2 0x6360166018d81c58063608b6018d81a8806360672018d819e806361a82018d85b28063616f2018d80a5806361ae2018d86bb80636069a018d8096806361a5e018d86038063616ae018d872a8063605be018d819f806361b72018d858d806360726018d803d82c62023f00b3008fc0e2c023f045b008fc0d44023f0d41008fc3984023f))))
def a3 : List (Nat × Nat) := [(72,0xaa80f004f01c40c002f0160074030010), (77,0xd625f907f03f01f00d405b028013e07101f00bc05201d), (89,0x7c838413e099), (136,0x17e4aa80f0070827c13207101780a403a010), (143,0xd620e104f826412207f03880bc058028), (172,0x32f17e42000ff07c83901a807101780a403e01d), (198,0x1ac4bf255407082f813e09904802000fe0710178074030010), (307,0x1c00d504c82440c0028), (308,0x1c00990488180058028), (317,0x65d2aa03800fe07903880f806e02f010007c03a004), (709,0xff07c83901a80cd05802b4152084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19986358066607160199822d806660762019981a68066605be019980c980666199a019981a7806661592019981a88066617c2019980498066605b2019981758066604be0199819f806660676019980cc80b8e02f202e381ba80b8e00fa0a5c812fc0e2c04bf045b012fc31ac04bf03b1012fc0d3404bf0351012fc0bac04bf0be1012fc2e1c04bf0b8d012fc368c04bf08dd012fc053404bf095f012fc17bc04bf00d1012fc02bc0ecd019981c58066608b601998635806660762019981a6806660326019986668066606a20199817580666069e019985f080666159201998245806660672019985bc806660676019981b98066615c6019980bc8066617320199846e806661702019985a58066606da0199803b80666188201998062806660af60199807280666015a051880c9c2e1c03270b6d00c9c3d8403270d4b00c9c333c0327037300c9c3544067d009185bc80246060a00918757802461a46009185d980246180a009185de802461f460091877b80246067e009187678024607fa009181b98024615c60e3e800ac0244002b0493000ac00540327051500c9c085c0327033500c9c047c0327033900c9c345c06790015804880056002a0193813c8064e034e0193859b8064e1d0a019385bd8064e1ca2060a800ac124c002b0347000ac0d0c002b033f000ac0cec002b0af9000ac2e34002b0339000ac0cf4002b0341000ac3c44002b0d17000ac35f4002b0d19000ac3754002b0e5f000ac0d14002b0e7f000ac0d2c002b0bc9000ac2db4002b059f000ac0d34002b055d000ac12ec002b001500c9c05e403270e6900c9c392c0327037500c9c363406d90015819c80056067a001581a080056068a001582908005609260015868f800561baa001581a5800561cbe001585b68005609760015864c800561792001582ae800560b3e0015868c800561a2e001585c6800561afa0015873f80056069a001581758005605be0015822e800560c56001580ba800561a3600158669800561e22001581a38005606860015819f800560676001581a48005600fe001587738005601ae0015806d8005601c60015807280056022200158597800560a2e001580c9800560332001586eb8005605f60015861480056002a025f81ba8097e1642025f82c88097e004603de800ac124c002b0d1b000ac3464002b0521000ac104c002b0b4d000ac0cbc002b01a1000ac006c002b03f3000ac0f7c002b001506f64044605d6011187888044605b201118298804460ede011186fe8044605c60111817380fba012300910088c044404bf0515012fc0cd404bf0339012fc0cf404bf0e59012fc014c04bf047d012fc077c04bf0181012fc35f404bf0b37012fc2d741c05005385ad8014e15ee0053808f8014e07160053822d8014e06a2005380d48014e1cd2005387258014e00a6025f82a08097e0676025f82258097e067e025f816b8097e1a4e025f810d8097e1c86025f81a78097e16de025f86238372203530c9100d4c324c035309a5067b4047e0a2a011f819a8047e0672011f819e8047e068e011f86be8047e0686011f84428047e067e033a8029c014c023f0b5b008fc2bdc023f0515008fc0cd4023f0339008fc0cf4023f038b008fc116c023f0351008fc024c023f0af5008fc0d3c023f0ac9008fc2c0c023f033b008fc0dd4023f0885008fc00b4023f00b1008fc14ac0d390111804880446173e011185bc8044616ca011180888047e08fa011f81a38047e0686011f819f8047e0676011f808f806a604d201a9828b806a60352025f80cb8097e0322025f819a8097e1bae025f82dc8097e166a025f86218097e0672025f85988097e1dc2025f80ba8097e067a025f80a98097e16b2025f85b78097e0726025f81a08097e1a36025f868f8097e1a3a025f80cf8097e0b56025f80d68097e068a025f86698097e193a025f81be8097e06d6025f822d8097e0cf6025f806d8097e01ba025f806f8097e0a36025f812b8097e0356025f86318097e1526025f82a68097e1a1e025f80a38153a04af02db012bc194404af0f69012bc01141c65011f823e8047e068e011f81a18047e16ca011f85bc8047e173e011f80a28047e00a6011f808f8095e0a2e025787d18095e066a0257819c8095e067a025781a08095e1afa0257868c8095e1a360257868f8095e068a025786bb8095e1cd2025787258095e164a025786698095e02a6025781c98095e033e025782d58095e035a025782468095e05aa025780168095e00d6025782cc8095e07ea0257805b8117a023f047d008fc2d94023f014b008fc047c04af018d012bc0ce404af033d012bc346404af0dc3012bc35dc04af0b37028e4063616ca018d821f80636165a018d859a8063618ae018d87018063616b2018d859e81672023f0b65008fc2d8c023f0e8f008fc11f4023f0b79008fc341c023f0bb7008fc2ed4023f0bb3008fc2ef4023f0e59008fc3bdc023f04b1008fc0df4023f055b008fc0e8c023f0ebd008fc38e4023f033d008fc04ec023f036b008fc16e4023f0131008fc334c023f0339008fc1a0c023f043f008fc054c18ad011185b28044602960111857c804461a820111819c80446067a01118059804460222011f85938047e0c3a011f81c58047e0916011f822d8047e06a2011f81a78047e1592011f808f806360a2e018d80c68095e02a6025785ac8095e16c2025781c98095e04aa025780968095e1a5e025786488095e19260257872a8095e067e025781b68095e1daa025787b68095e16360257806d83dc204ab00b3012ac0e2c04ab045b012ac0d4404ab02d7012ac16fc04ab0d41012ac2d9404ab014b012ac086c04ab033b012ac084c06e1021b81c58086e08b6021b819f8086e088e021b86938086e1372021b873f80d3204270b350109c31b4042700b30109c350404270e610109c2d9404270b790109c375c0427036f0109c36a4042702fb0109c3804042709a90109c0fdc04270e4f0109c142404270d430109c153c042700ed0109c03e40427053d0109c0be41d15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d500cdc053403370e3f00cdc11240337018b00cdc066c07df0e6f01f7c054c07df0b1707b640f56071603d5822d80f5606a203d5817580f561b4603d585f080f5612be03d582f780f5601a203d5805781d9a0337038b00cdc116c03370d2f00cdc2e3403370d2700cdc39fc0337034d00cdc0b7c03370e4300cdc361403370be100cdc145c03370c6b00cdc2de40337013f00cdc05e40337037100cdc39bc03370b3500cdc362403370b1700cdc2e04033708f700cdc05340337019b01eac257c07ab076101eac365408890349819d80d2606e6034981b880d2617320d888171c2e3405c70b6d0171c2dc405c70ccf0171c3ef405c70b8f0171c354405c7033f057140666171a019980a2806660122) (ReplayFast.packedGroup 2 0xcdc06640337051700cdc2e340337014500cdc024403370c6b00cdc0e2c0337045b00cdc2de4033702e300cdc33340337034f00cdc2b240337035100cdc2f840337009300cdc0b640337034900cdc0cfc03370d2700cdc34bc03370d2d00cdc358c03370d8500cdc390c03370e7f00cdc0d340337))))
def a4 : List (Nat × Nat) := [(10,0x2aa03c00c002f0160074030010), (41,0xaa80e106a027c13007101780b0030010), (72,0x5f906a82a014009e04c80b8058010), (136,0x19742f817809703c010007f03e81e40e003e01e00bc05200e), (143,0x1ac01c20d404c00b0030010), (198,0x2fc035015c09f04c8244058010), (201,0x17e41fe0e106a026412202e), (204,0x35897e41c209e04c82440e202e01600a403a010), (205,0x6b12fc95501c20b704f02640e202e01600a403a010), (212,0x1c209f04c0214030010), (265,0x5fa2e883c01c20b605902b815a09f04c8210058028), (269,0x35898dc1c20d405d028010807f03880e006e02f), (298,0x1ac4ba20f007082e816c09f04c82100fe07101b80bc058028), (299,0x32e955027413607f02d80fe07901f00ec06e03201880bc03a004), (303,0x6b132f83e01c20d404c824410007f03881a007001d), (420,0x31b17e4ba20b805b828005c02c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19180f38064603b2019180d8806460bf6019186a5806461c7e019187b2806461cde019181a78064603b60191858b8163a0313038b00c4c116c03130b8300c4c2bdc0313035100c4c2b9c03130e9100c4c14540313033500c4c0ce40313033d00c4c0cec0313037300c4c0cdc03130b2900c4c0dc403130d4b00c4c12d403130cbf00c4c338c0313034f00c4c3d9403130f4500c4c3b540313009100c4c0dd4031308a500c4c01f4031300d706d640246066a009185cb80d22011f00150047c177c011f00910047c11f4011f03470047c0d0c011f033f0047c0cec011f03370047c0624011f03390047c0dcc011f0ae30047c0cf4011f03410047c35f4011f0d190047c346c011f03450047c38fc011f0c390047c30dc011f037d0047c0dd4011f0f5b0047c0dac011f036d0047c0654011f047f0047c065c011f03330047c3cac011f050b0047c39bc011f05210047c006c011f0eef0047c11f4011f01950047c3464011f0d7d0047c3904011f01ad0047c32f4011f01530047c2cd4011f02cb0047c0b6c011f03410047c0d14011f037d0047c0dac011f045b0047c156c011f05b90047c30dc011f0c390047c3d6c011f0e3f0047c3474011f0d1f0047c2de4011f0c610047c0664011f0cfb0047c384c011f0f630047c01a4011f00d70047c0d34011f03f50047c3684011f0c8d0047c19ec011f0f930047c117c011f0df50047c034c011f01910047c023c0337003100cdc307408390199800d806660596019981be8066606d60199822d8066602ea019986e6806660cf6019986318066601ba0199806f806660caa019981fa8117a032b0b7b06e14062608fa0189819a80626087e01898596806260a2e0189862b806261b36018985bd8062604d2018980aa8062602ea018986e1806261d220189865f80626028a0189819e8062619c60189876880626086e0189876b806261d7a0189871c806261d660189873e80626169e018982888062608760189800d83bd201230af90048c2e34012303390048c0cf4012303410048c0d140123037d0048c11ac0123009100c4c14840313049300c4c11740313034700c4c345c03130d7d00c4c346403130d1d00c4c397c031305b900c4c0d0c03130e7f00c4c2f2403130b6d00c4c0cfc031304b300c4c1574031304bb00c4c0dcc03130ae300c4c35a403130c3700c4c38fc03130c3900c4c370c0313039300c4c3d6c03130d8d00d040246171a009185bc802460122018986a080626031e018980c48065603320195828b8065603160195819f806561a5e019587ef806561cd201958725806560892019580ca8066e0b7e021280c7c0ce4031f033d00c7c0d1c031f0d1900c7c0d0c031f0fdf00c7c0cfc06e5018980a280626012201898059806261a82018985c68062616f2018981c58062608b6018981a88062601260189816c806260312018f828b8063e0316018f819f8063e1a4e018f86978063e109e018f873f8063e1fbe018f86bb8063e1cd2018f87258063e16da018f81a68063e08aa018f80ce8063e02a6018f84df8111a0317033b00c5c0dcc0317037100c5c2d7c1b11018981c58062608b601898059806261a8201898730806260762018980c980626134a018982fd80626069e0189873e8062604be0189819f80dca012303390048c0cf4012303410048c0d140123037d0048c11ac012305b10048c2e340123009100c4c0d1c03130d1700c4c35f403130d1900c4c347c03130d1d00c4c397c03130d2100c4c0d0c03130e7f00c4c05d403130bc900c4c2db40313033f00c4c332c0313033b00c4c0dcc03130ae300c4c066c0313017900c4c30e403130c3700c4c38fc03130dc300c4c3d9403130f5b00c4c0e4c031305ab00c4c145c0313047f00c4c0db4031302e300c4c0ccc0313001b00c4c06240317035500c5c373406a5018982c98062608b6018980378062605b6018985b6806261996018980ba8062606fa0189823580626018e018986a9806260d3e018982c38062601be0189800b8062607ea05128063c024c018f05930063c0df4018f02eb0063c1ca4018f038d0063c11b4018f00c702544024606720091819e80246171a009181c58024608b600918048806260c3a0189850c80626069e018985648062606a2018985f0806260312018b86358062e0332018b828b8062e0336018b819f8062e1a4e018b86978062e1ac6018b86c28062e0e7e018b873f8062e1c4a018b81a68062e07aa018b80c58063e1872018f861b8063e1c7e018f87ad8063e0726018f82238063e00e2018f81958063e1c46018f806e83da20317038b00c5c116c0317034d00c5c358c03170e2500c5c361403170d2d00c5c34bc03170be100c5c062c031f018f01f7c065407df0e6f01f7c30a407df0b1701f7c054c0d9503d586eb80f5617a603d5822480f5619aa03d5865e810ca0337018900cdc06640337051700cdc2e3403370b7900cdc0cec0337037300cdc2b8c0337034900cdc0dc40337036f00cdc186403370b3500cdc3804156d019985c680666165e0199819d8066608920199819f80666173608dc80c4c2e3403130b7900c4c0c1403130d2300c4c2edc03130bb500c4c23ac03130ef700c4c0cfc031303a300c4c145c031302f100c4c0d2407f9009181c58024608b60091824580246171a009185bc802460bbe0091823880246028a009180488062618d6018980cc806260a2e018980cd806260c32018981c98062605aa0189817180626067e01898693806261a5a018986b180626160a0189839f806261cfe018986308062606a2018982fd8062616da018981a68062601260189817580626069e01898311806260162018987128062601c6018982ca806260b1e018980a980626031203d5865e8062a05c702d50171c0ce405c7033d0171c2e3405c70b790171c0cec05c703730171c2b8c05c701790171c0dc405c70da90171c2cd405c70d890171c369405c701530171c2dcc05c701750171c2f2405c7034f0171c3d9405c703510171c2f8405c700b10171c024c0b29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x187819b8061e06760187819f8061e1a4e018786978061e1a5a018786b18061e1b0a018786918061e197a018786f38061e1c7e018787208061e18c2018786788061e1cde018780a98061e02fe018782258061e069e0187816d8061e05960187800d8061e032e018780a08061e1ec6018782568061e069a018780348061e01ae018781fa8061e191a018782508061e08b2018780b78061e1cf2018680cbc2bdc032f0e7f00cbc2b241c45019181c58064608b601918245806460a2a0191819a8064606720191819e8064615ce019182ef8064608e2019185c18064615ee019187488064606a2019180c480646067e01918693806461a5a019186b1806461b0a01918691806461b7e01918630806461cfe) (ReplayFast.packedGroup 2 0x2f70c6d00bdc350402f70b5b00bdc2e1c02f70e6b00bdc0ea402f70f2300bdc39f402f705cf00bdc076402f70b3504ee405de07160177822d805de09160177828a805de066a0177819c805de067a01778573805de0322017780bb805ee02fa017b825b805ee02f6))))
def a5 : List (Nat × Nat) := [(71,0x2aa03c01320600160074030010), (72,0xc6c5d105b828005c02c), (99,0x1da8d5e0b604001f40f207103701900a003e01e00ec06e029), (187,0x1ac4aa80e104f02600e202e0160074030010), (189,0x1c20b004f827013009104200b8058018), (196,0x35898d8aa80e104f026012207101700b0030010), (197,0x31b17e4ba20b8050027c05c02c), (199,0xd605f9070827c13202e), (202,0x6b032e82c0132091), (203,0x3b583f81c80e106a028013008403881b80760370160068030010), (204,0x35784041c00ba05b01fc0dc06403001780a803e01d80dc03e01d), (369,0x76b31b17e4ba20e104f02640e203701700b0052010), (490,0x2e884041c80b104200b8058028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19b822d8066e1b52019b81a68066e00aa019b85cf8066e1742019b85d18066e066a019b821f8066e0a22019b859a8066e1702019b85998066e02a6019b85b58066e02ea019b85e48066e069e019b81a88066e17c6019b82558066e0d9a019b82438066e01c20cb280bfc0e2c02ff045b00bfc2e3402ff0b7900bfc36a402ff034d00bfc2e8c02ff048b00bfc2e7c02ff005500bfc023c02ff0ba100bfc030c02ff033900bfc0cf402ff017f00cdc333403370ac900cdc0d440337019b00d0c1a7409b9019b81c58066e08b6019b81a88066e05d6019b85648066e069e019b819e8066e00aa019b85cf8066e1742019b85d18066e0142019b80548066e0156019b80608066e01a2019b827a8066e030e019b84a68066e0a22019b80be8066e1ac6019b83b38066e19ce019b871281d4a02fb0beb00bec2e7c02fb014b00bec0cfc02fb033b00bec0dc402fb0b3500bec2e0402fb015300bec2d3402fb0fa700bec0db402fb02c107b94030e1b5200c381a68030e173e00c380a58030e066a00c3821f8030e0a2200c3859a8030e170200c385998030e02ee00c380a98030e169a00c380ba8030e179200c381a78030e1cae00c381a88030e17c600c386548030e0d9a00c3821d8030e01aa01868057c2e8c015f038b0057c122c015f04930057c2e7c015f00550057c023c015f0ba10057c116c015f05050057c2e34015f0b790057c05f4015f0c910057c324c015f0c010057c1864015f0c5d0057c3214015f0e470057c056c015f01170057c04ec015f03510057c0644015f03390057c0cf4015f017f0057c3954015f0ed50057c0d3c015f0ac90057c3894015f04350057c3cbc015f0d130057c25b4015f00af0061c107c018700e10061c0304018701530061c306c018703f10061c136c01870ea90061c030c049d019185d080646171a0191819a80646087e019186f7806460a220191859a806460056019180bb806461f0e01918050805ea02fb0ba300bec0e2c02fb048b00bec124c02fb0b9f00bec015402fb008f00bec2e8402fb045b00bec141402fb017d00c8c066c0323019d00c8c0d3c03230ccd00c8c064403430ac900d0c0cec0343044b00d0c0cfc0343007b00d0c349c03430d2d00d0c358c03430e250689406760672019d819e8067618d6019d824980676173e019d81c58067608b6019d85c68067616da019d8667806761f7a019d839f806761aa2019d87a2806761c7a019d873a80676067e019d81a88067606ea019d80ce806861d5201a18612806860bf601a181b6806861c2201a18054819c2033b0b9f00cec122c033b038b00cec054c033b0b6900cec146c033b036d00cec02a4033b006b00cec0b6c033b02cb00cec1814033b067900cec181c091d019b81c58066e0916019b80be8066e0672019b85d18066e173e019b802a8066e011e019b85d08066e08b6019b85c68066e02fe019b81a78066e199a019b81a88066e1592019b80c88066e0676019b819f8066e1a4e019b86968066e1ac6019b84a28066e1c86019b873f8066e06ce019b87128066e01c2019b80558066e0182019b80688066e069a019b850d8066e0ece019b81758066e088e019b83a981d420323038b00c8c116c03230ccd00c8c2b240323035100c8c0d3c0323048b00c8c05f40323033900c8c0cf403230ba300c8c2e7c0323005500c8c023c03230b8d00c8c06440337015f00cdc30ec03370c3f00cdc381c0337069d00cdc3894033700e100cdc0284033700d100cdc179c0337067f00cdc054c0337051100cdc3aa403370dd700cdc0d340337076300cdc0bac0337094d01244064607160191822d80646069e0191802a80646173e019185d08064609160191873f80646069a0191816f8064605d60191826e806460142019180608064601a201918266806460ba2019180c3806460a22019186eb8064605b2019183b78064609f20cda80c3c2e8c030f005500c3c2e84030f04f500c3c2e7c030f002b00c3c2bc4030f0f6500c3c01fc1d45017f862f805fe067a017f85cf805fe08b6017f85c6805fe16da017f80bb805fe1f72017f8699805fe16e2017f8667805fe1f7a017f862d805fe166a017f85a5805fe06a2017f82fd805fe069a017f86a8805fe1e3e017f81b6805fe05d6017f8054805fe01a2017f84a6805fe1382023280bec2e8c02fb0b9f00bec015402fb008f00bec31ac02fb0ba100bec116c02fb0b8d00bec2de402fb033500bec10fc02fb0def00bec144402fb0b3500bec00ac02fb0f8700bec011c02fb00a100bec33cc02fb017b00bec2db402fb017700bec333c02fb0fbd00bec2df402fb073f00bec10e402fb015300bec057c02fb033d00bec3d140aa9017b8666805ee06a2017b8564813fa02ef0b6d06984023e1742008f822d8023e171a008f85bc8023e176e008f85da8023e180a008f869f8023e0746008f85c28023e1792008f80988023e069a008f81a88023e09ea008f805081372002b00150047c023c02ef051500bbc2b9c02ef033500bbc0ce402ef033d00bbc0d0402ef034500bbc0df402ef017700bdc11f402f701ef00bdc077c02f7021900bdc060402f7036b00bdc0d1c02f70d1700bdc35f402f70d1900bdc346c02f70d1f00bdc347402f70ba700bdc3bf402f70f9500bdc16e402f7045b00bdc0d0c02f7036300bdc0d9c02f70de700bdc38fc02f70c3900bdc390402f70ea100bdc054c02f70b5f00bdc07ec02f7021d00bdc0b6c02f702cb00bdc06ec02f70e6f00bdc384c02f7001b00bdc3d8c02f7006900bdc0d3402f703f500bdc368402f70c8d00bdc38cc02f7042d00bdc0d7c02f7016f00bdc051c02f7012100bdc3064076d0177828a805de066a0177819c805de067a017780bb805ee1a2e011e80bbc2b9c02ef013f00bbc0e2c02ef049300bbc116c02ef017700bdc2d6c02f70d4100bdc06a402f70e6900bdc392c02f70af700bdc05ec02fb017d00bfc0e4c02ff017f00c3c3f84030f0b5f00c3c1acc030f016700c3c2ddc030f0b8f00c3c04f4030f0ac900c3c2e141c45) (ReplayFast.packedGroup 3 0xeab00f3c04c403cf047b00f3c19b403cf013300f3c317403cf0c8700f3c03d40a7901a185b68068616de0c2680cdc39a402ff0b570273402be174600af81c5802be091600af8249802be173e00af802a802be011e00af85d0802be08b600af85c6802be16f200af8057805fe1b52017f81a6805fe02fe019b830c8066e033601a1819c80686033a01a1819e80686199a01a185648068606a201a180d08079e0d3a04dc80d0c0e2c0343045b00d0c0d44034302eb00d0c2b240343034f00d0c0ce40343033d00d0c0b7c034300e100d0c0284034300c100d0c03440343018700d0c1334034305d100d0c188c0343023100d0c0dd403430b3500d0c0cfc03430b8100d0c34b403430d6300d0c054c1ed9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21380f38084e087a021386f78084e1c02021384d48084e18520213817d8084e1b52021386ba8084e1772021380a98084e08ee021381a68084e028e0213826e8084e01520e0a80f3c02cc03cf038b00f3c116c03cf0ac900f3c0d3c03cf035100f3c2e8403cf0b8d00f3c2de403cf009300f3c0b6403cf04ff00f3c028403cf00c100f3c13d403cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21385d18084e0716021382458084e173e0213802a8084e011e021380cd8084e08b6021380598084e06a2021385d08084e0296021385bc8084e087e0213859a8084e0342) (ReplayFast.packedGroup 0 0x84e171a))))))
def a6 : List (Nat × Nat) := [(10,0x15501e00600160074030010), (71,0x1d58e060e106a82640e206e018007402200e), (87,0xd62554078038413c09901780b003a011), (97,0xed65f82aa03841700b7058028013c07101780b003a011), (187,0xff07082f016e0a0), (189,0x1dac2e00fe07082781320710370140060029), (190,0x32f18d4ba255409703841700b705802780e203001780b001c009), (191,0xb7050027c132085), (195,0xcba55408803f80fe071017807c03a011), (200,0xed65f82aa038416e0b104f02640e206e01800b003a011), (205,0xd405b828013e099), (206,0x1ac4bf255407f83c01c20d405b026410805001800bc03a00e), (208,0xff07082f017009f), (243,0x6b12aa03f81c209f04c81c40dc030014807402200e), (265,0x1ac4bf0554070827c13207101780b003a011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b00cec2de4033b013900cec0a7c033b0da900cec2e04033b0b3300cec054c033b0b4d00cec0434033b017500cec395c033b017d00cec0ad4033b00d500cec011c033b019d015fc0aec057f043b015fc17941ef902b5828880ad6005602b585d180ad6027202b5809f80ad609ea02b583d180ad61fb202b5874d80ad6087602b5815f80ad607da02b58025816b2053f0b8d014fc10fc053f0b35014fc05dc053f002b014fc0cd4053f00af014fc2e8c053f0b79014fc04e4053f013f014fc37bc053f0b3b014fc3e8c053f017d014fc28c4053f0027014fc0ad4053f02c3014fc05d4053d02c385bc80b0e192202c3864980b0e190a02c3870f80b0e027602c385f180b0e00fe0ca2815ac2e34056b0177015ac3cf4056b0ba3015ac333c056b0fbd015ac30f4056b0e1f015ac38e4056b0153015ac2f8c1489029f805d80a7e0072029f806a80a7e1b06029f85c680a7e02ee029f879e80a7e18be029f85d180a7e16f2029f85c280a7e17a6029f815d80a7e0b3e029f82d080a7e1a06029f862c80a7e148a029f803f80a7e00e6029f815a80a7e056e029f814f80b0e05d602c3817e80b0e0ec202c383b280a920577034f015dc0d440577034d015dc2f8c0577007f0366406760142019d806a806761e7a019d86be806761dce019d87d88067600fe034e80bec31ac02fb0f3d00bec2e8c02fb0b8d00bec2ffc02fb0d0900bec3eb402fb0ba500bec2d0c02fb037d00bec167c02fb0d6100bec11ac02fb034f00bec0d4402fb073f00bec39fc02fb007f00bec05d402fb04b300bec1b3402fb00d700bec035402fb00db00bec38b41f7500c380578030e068e00c381a18030e067e00c3819d8030e174600c385c68030e16f200c385d08030e173e00c3802a8030e0186017d830c805f602fa019d819c8067606ea019d819e806761a2e019d86be806761cbe019d873f8067602ea019d85e48067616da019d8772806760142019d8054806760156019d827a806761faa019d80ce80aee026202bb80a380aee0a2202bb81b880aee166a02bb815d80b0e1bae02c3867080b0e06de02c385c080b0e02ca02c386bc80b0e02a602c380a1837c205770055015dc3f5405770ba3015dc2e84057704f5015dc05d405770b9f015dc28c405770763015dc32840577047b015dc004405770cab015dc30b4057702c7015dc02340b09017d85bc805f6171a017d830c805f600aa017d85cf805f61742017d85d1805f6066a017d821f805f60a22017d859a805f60056017d80be80aee1b5202bb85c080aee166602bb80a980aee02ea02bb85e480aee049202bb81e980aee1dca02bb80b180aee067a02bb812780aee087202bb802380aee193e02bb87d380aee087a02bb80a1831fa02fb002b00bec10fc02fb005500bec2e8402fb0ba300bec2e3402fb0b7900bec04e402fb0def00bec2cec02fb0a3100bec3e8c02fb004700bec33cc02fb043900bec0cf402fb0d7d00bec397c02fb0e7f00bec2f2402fb0b0705854030e00aa00c385cf8030e174200c380578030e068e00c381a18030e067e00c3819d8030e174600c385c68030e16f200c38061805f60672017d819e805f61a2e017d86be805f61a32017d868d805f61cbe017d873f805f602ea017d85e4805f616da017d8772805f60142017d8054805f60156017d827a805f6033a017d8288805f604be017d86eb805f204bf04f5012fc2e3404bf077f012fc000404bf00f701974067600aa019d85cf806761742019d8015806761eca06ba8061c015401870b9f0061c2e84018700af0061c0d1c018703430061c0cfc01870ba30061c052c01870b8d0061c2de4018703350061c10fc018705110061c2cd40187002b0061c05dc01870ccd0061c030c033b019d012fc36a404bf0b81012fc2ccc04bf0153012fc2d3404bf0175012fc092404bf0fb1012fc0f4c04bf043b012fc058c04bf02db012fc006c04bf04a5012fc093c04bf0027012fc011c04bf05ad012fc3e9c04bf02c307b94093e09ea024f87c38093e0262024f8279810f2049300550124c2e8404930ba30124c0284049300a90124c3a6c1f4d0213859a8084e09fe021381e88084e087a021380b28084e05f6021381cc8084e13c602138209814fa021b0b350086c2de4021b0bb50086c2ec4021b0ef70086c3e8c021b010d0275406760576019d85c680676087e019d859a8067602ee019d80158067600aa019d85d080676015e019d85d18067616f2019d809c806761bde019d859d806761462019d87d180676004e019d806a80676008e019d8050806760426019d872f80676199e019d87de80676187a019d80ce809261c72024987688092602a6024985a6809261a56024982f8809261af6043a8109c00ac042700550109c2e7c04270ba10109c05d404270b850109c13fc04270fb10109c133c042703d10109c026404270be30109c01fc04270d8f0109c3134042703e10109c10ec0427013d0109c05bc1c91009982af8026605720099804c837ca033b0c6b00cec2e34033b017700cec0154033b0ba300cec333c033b0fbd00cec1cfc033b0c3d00cec38e4033b0ed100cec3ac4033b015300cec389c15ad00c3802a8030e173e00c385c68030e16f200c380c88030a015f0ba30057c2e34015f038b0057c122c015f04930057c116c015f0ba10057c2e7c015f00550057c023c015f00af00cec02cc033b035100cec066c033b021300cec0ce4033b033d00cec06740493034f0124c2b2404930b030124c0dd4049302d70124c02c40493007b0124c141c049302310124c2e140493034d0124c0b7c049302eb0124c2c64049305ef0124c2f0c04930beb0124c1744049303e50124c03340999023185cf808c6199e023187de808c61e8a02318708808c60152051a80cec0ce4033b033d00cec2e34033b019b00cec0e2c033b045b00cec02cc033b035100cec124c033b0b9f00cec2de4033b0b6d00cec351c033b019d0118c30ac046305fb0118c34bc04630e550118c3cbc0463033f0118c0db4046300a90118c19c406e9) (ReplayFast.packedGroup 3 0xc590040c11440103049f0040c00a4010300d70040c02b40103064d0040c0204065d00ad8159802b6056e00ad8756802b607c600ad80568125a0103002b0040c127c010300cf0040c0214010300690040c00a40103001b0040c0b6c01030b350040c1344010308670040c351401030cb70040c1104010300810163c153c058f05a50163c2ebc058f01470163c0d6c058f02e5019340b0e069e02c381a680b0e17c60588815fc1484057f0f65015fc3f6c1dcd029f879e80a7e0056029f85d180a7e17fe029f868480a7e1a52029f82cf80a7e0876029f81a780a7e0b12034c80cec2e34033b043f00cec2cd4033b017700cec3334033b0f3d00cec0cd4033b051100cec00ac033b00af00cec2e8c033b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14b0040c2e3401030b790040c04e4010301770040c3cf401030ccd0040c06740103014d0040c014401030da90040c2e0401030b330040c10f4010301530040c2d340103010d0040c05d401030e010040c0bec01030e570040c360c010304130040c14f40103029f0040c0afc0103043b0040c0b0c010305e50040c167c010305a10040c320c0103) (ReplayFast.packedGroup 0 0x40c0cd4010305110040c00ac0103043f0040c2cd4010300af0040c2e8c0103))))
def a7 : List (Nat × Nat) := [(64,0x2fc15501e00e105b827813207001780b003a011), (76,0x7f03f01f007e03c01c40da066), (87,0x6b12aa03c01c209901780b003a011), (97,0x15501e00e104f02640e206001780b003a011), (134,0x35417e0b70568280132090), (190,0x1ac0aa80fe07c03c01c20d404c81c00a2030017808003e011), (265,0x17e02e00b705802b4138099048021010007903881b80a0030), (280,0x7563819974aa8100070835013208003c81c40c803e01b80c005e00e), (292,0x2aa05c40e203e017808003a011), (295,0x5f82aa04401d00b805802b40a0030010007402200e), (303,0x1a20cba554088038416e099042014006002900e804401c004), (346,0x6b02e815502200ba04f01b80a003e01800bc03a011), (349,0xed617e07f03f01f008404001b805e01f), (351,0xcba55407f03f01e00e404001c00dc05001f008003e00e), (353,0x1dac1fc0fc04001b807602f010007c03a00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf5842d803d61c4600f58335803d6027a00f5809d83be2015b00b30056c3504015b00af0056c0d1c015b03430056c2e8c015b0b8d0056c2e84015b0b9f0056c0154015b00ad007ac0ce401eb033d007ac35f401eb0d19007ac346c01eb0e5f007ac39fc01eb0e4b007ac35dc01eb0175007ac3b9401eb036d007ac054c01eb00a1007ac02a401eb04f5007ac3e9c01eb0e0b007ac0b0401eb004101c3402b6171a00ad86a0802b6033600ad8059802b61cc200ad8057802b6029600ad85bc802b6087e00ad859a802b6015a00f586d4803d6170200f580a9803d616b200f582df803d61cae00f58636803d601ea022b819e808ae0876022b821c808ae033a022b821e808ae1c02022b84d4808ae05f6022b81fb808ae0a12022b85dc808ae0606022b8076808ae01f2022b82a7808ae0a7a022b817c83a2a033b02cb00cec0b6c033b005500cec2e7c033b0ba100cec2e8c033b048d00cec00b4033b004700cec13d4033b047b00cec007c09f900f5821f803d6166a00f580a5803d6015a00f585bc803d6170200f585ac803d61cae00f585c6803d6166600f580ba803d602a600f586d4803d600aa00f585cf803d6174200f58059803d6068e00f585d1803d61a3600f58772803d6014200f58054803d609ea00f587d3803d6026200f580a1803d6058200f58714803d6065e00f5807a81dfa015b0b790056c10fc015b0b350056c0684015b0b9f0056c2e84015b0b8d0056c3504015b019b0056c02cc015b014b0056c37bc015b0b3b0056c02b4033b0c8b00cec3464033b0c5d00cec3214033b0e4700cec0df4033b033d00cec056c033b013b00cec16d4033b046b00cec16c4033b00c300cec054c033b050100cec3aa4033b0b7d00cec0d54033b033100cec05d4033b02eb02be4030e067a00c3821c8030e05aa00c380a58030e09be00c3864f8030e00be00c3802c8030e0bea00c380a78030e059600c385ac8030e0a6a0efa8056c0154015b0b9f0056c2e84015b0b8d0056c3504015b019b0056c2e8c015b014b0056c392c015b0d770056c054c015b0bd30056c397c015b033d0056c10ec015b04390056c137c015b02db0056c0b2c015b0c9f0056c011c015b04f50056c11ec015b001f027e40206015e008185c68020616f200818061802060a4200818040802b6067200ad819e802b6068200ad8788802b61bb600ad868b802b61afa00ad868c802b61a3e00ad86ea802b61cbe00ad81a2802b61cfe00ad81a5802b602ea00ad85e4802b616da00ad82cf802b6097600ad82ae802b6096600ad864c802b605d600ad805680676046e019d80ce808ae0486022b803d808ae1b76022b8291808ae01b6022b8071808ae02c6022b864f808ae097a022b81158091e1842024781268091e01e204f280cec1484033b008100cec0ce4033b033d00cec3c44033b0ddb00cec02bc033b0d1900cec345c033b0b8d00cec35f4033b0e7f00cec397c033b017500cec2f24033b0b6d00cec0d04033b034500cec167c033b0dd500cec0d2c033b04bb00cec347c033b0c9900cec02b4033b023700cec2cd4033b055d00cec12cc033b02eb00cec0b7c033b0d1b00cec0d1c033b034300cec2e8c033b014b00cec2de4033b019d0123c2e04048f01530123c2d34048f0ee70123c0db4048f00db0123c037c048f00e30123c0394048f00c50123c131c048f05730123c0444048f09bd0123c0594048f02510123c08ac048f03590123c16941b61019d862f806760a42019d8040806760672019d819e806761e22019d86ed80676015e019d868c806761a2e019d85c6806761afa019d873f806761cbe019d80ba806761792019d85b6806760682019d81a2806760b3e019d86ea806760696019d825d806761a3e019d864c80676015a019d811b80676166a019d82ae806760966019d8175806761a36019d81a3806761746019d85bc80676027e019d80a6806761842019d85e98067604be019d806a806760072019d805d8067608d2019d81238067605fa019d83b0806760eca024c8056c2e8c015b002b0056c0aec015b007f07ed40206015e008180a580206171a008185bc80206027e0081819a80206087e0081828880206166a0081801580206010200ad830c802b6015a019d866680676033a0299814c80ade1b5202b785c080ade166602b780a980ade078a02b780ba80ade056e0305802880c16087a0305870080c1605f60305816380c1605e20305807680c161c520305828480c1605e6054a8178c0bec05e30b790178c2cd405e30e010178c14f405e306650178c158c177102e5801580b96069e02e5815d80b9601ae0fd68163c2de4058f03050163c2edc058f0bb50163c3bdc058f03a30163c0bc407f902b7819a80ade0a2202b7814c80ade1e7a02b7801580ade0a4202b785d180ade16f202b7814f80ade067a02b7821c80ade056602b7806a80ade008e02b7815d80ade093a02b781f680ade0b3e02b780a180ade1a0602b782bf838a20567043f0159c2e8c0567014b0159c13d405670f870159c3f640567024f0159c04c40567012f0159c38a40567031b020240a7e0a22029f801580a7e0272029f809f80a7e0f46029f87b2828f205330f3d014cc00ac053305df014cc0cd40533050f014cc0ccc05330521014cc2e8c0533014d014cc37bc05330a31014cc011c0533049d014cc10e405330299014fc0cf4053f0be3014fc01fc0df9019d8288806760a42019d85d1806760272019d85ff806761a12019d85d2806761686019d86fd806760b3e019d86b0806761f56019d803c80676069e019d81a8806761cfe019d80588067605ae019d842d80676191e019d806b8067601c6019d831b80676192a07ac8056c10fc015b0b350056c02bc015b0ba30056c052c015b0b8d0056c2de4015b0b6d0056c2e4c015b0e5f0056c3ef4015b0d3f0056c2ccc015b0b7d0056c310c015b073f0056c0cf4015b0ccf0056c0534015b0def0056c054c015b015f0056c3404015b04df0056c3d0c015b0a310056c0df4015b062b0056c011c14a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15783b18055e016202a28072c350401cb0b8d0072c35dc01cb01530072c066c01cb0e4b0072c16fc01cb0c6d0072c2de401cb0b350072c068401cb0f3d0072c02cc01cb0e610072c052c01cb0d7d0072c375401cb0e5f0072c39fc01cb03f70072c0d2c01cb01750072c2f4c01cb0ee70072c12ec01cb055d0072c12cc01cb00db0072c038c01cb00e500abc0b7c02af011100abc10f402af09a900abc0bec02af0d4300abc343c02af050900abc153c02af00ed00abc03e402af053d00abc0be41d1500f58636803d6171a00f586a0803d61c9600f580cd803d6016600f585bc803d6027200f580ab803d617fe00f58684803d61a5200f586fd803d61eae00f582cf803d6087600f581a7803d606a2) (ReplayFast.packedGroup 2 0x45702cb0115c0b6c04570ba30115c014404570c9f0115c00b4045700470115c13d40457047b0115c007c09f9015780a98055e1e7a015785d18055e029a015786f78055e17a60157864f8055e005a0157816a8055e1f7a015786678055e008e015782cc8055e1c3e))))
def a8 : List (Nat × Nat) := [(64,0xaa80f0070827813206001780b003a011), (86,0xaa80f0070827c13207101780b003a011), (97,0x19701f00db05e02e016c0a804f82140dc03e01780a402c011), (114,0x6b032e97e01e00e1056827c13208403800bc03a00e), (122,0x1ac01fc0f0070827c13208403801b80a2011), (171,0x5f807f03e01e00e106a02fc16c0b104c81c006e03201780b003a011), (206,0xaa80ba03880f807603701780a403a011), (277,0x155017406e02800f807603701780a403a011), (335,0xe046b032e9740aa80fe04f01b80a003e018007402200e), (345,0x5f82aa04401700b6058014006002f016008003a011), (355,0xd505b028013c099), (370,0x1dacaa80fe07e03e010808003700f806e02f00f8074022004), (376,0x1a80bb05b02c015c0ad054826410c084)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11786678045e1e8a011780af8045e1a4e0117873a8045e19360117819f8045e06a2011782fd8045e06760117870a8045e06e60117811b8045e1c22011782888045e16aa011780508045e005601178518810c2015f014d0057c0e2c015f045b0057c2e84015f0b8d0057c2de4015f03350057c10fc015f0def0057c1444015f0b350057c2f94015f002b0057c3e1c015f00270057c0284015f017b0057c2db4015f0fbd0057c2df4015f0ccf0057c3b54015f0f450057c054c015f0cf102564023e171a008f85bc8023e18be008f81268023e019e008f819e8023e011e00af8096802be1a5e00af8648802be192600af8757802be17b600af85ab802be1a3200af862e802be1caa00af819f802be1daa00af81c5802be091600af808b802be067600af8048802be08b600af8630802be0a2200af80578091e0056024786788091e06e6024781198091e1732024786c48091e1d820247874e8091e069a024782fd8091e095a0247827d8091e014a0f788067c0ce4019f04370067c33e4019f0d89021f4023e0682008f81a28023e011e00cf85f08033e17ee00cf85fd8033e019e0247868e8091e1cbe024785b68332a019f038b0067c123c019f045b0067c057c019f0c770067c2efc019f034f0067c3f14019f0b6d072e4023e171a008f85bc8023e019e008f80478091e068e0247868b8091e1afa0247872f8091e0686024781198091e02ea024785e48091e067e024781b98091e06920247871f8091e029a00e48047c033c011f0b8d0047c0934011f0b790047c0e2c011f045b0047c023c048f0da90123c0d34048f00f50123c0d3c048f0ccd0123c2b24048f03510123c097c048f0b810123c2cd4048f0b4b0123c091c04b30057012cc08bc04b30e3f012cc3e9404b30f17012cc332404b30259012dc2eec04b5022f8117809b61952026c8123c097c048f02df0123c2e84048f02430123c091c050f0e3f0143c3e94050f0f170143c3324050f02590143c2eec04b5025f80a98097e1732025f80c88097e067e03728128c348c04a30c050128c0cfc04a30e3f01b940936026e024d85f2809361936024d8746809361b0a024d819f8024201eb0b6d007ac2dc4171d008f85c68023e011e00f580ab803d601ea024d8666809361cea0982807ac0e2c01eb045b007ac033c01eb008f007ac08cc01eb034d007ac053401eb0351007ac03d4049b05fb0126c089c069d023385ea808ca044f014d0113c2e84044f02df0113c08dc044f02430113c091c044f0b550113c10c4044f02270126c10cc049b033b0126c00ac049b033f0126c358c049b0d850126c27d41289024782248091e06e6024781178091e06e20247819f8091e0056024786b18091e1b0a024784fa82512048702eb0121c122c0487038b0121c1384048702d90121c024c048700c10121c03440487076f0121c13e4048704cd066d408de05d6023780a6808de17420237809c808de027e0237859d808de167202378224808de06e60237819f808de128a02378050808de01a2023784b5808de09ea023784a6808de06de023780028339a04670b8d0119c2de404670b850119c362c04670e810119c369404670d510119c0cfc06e501918696806461ac60191858b83daa02af013700abc2f9402af0c9b00abc3a3402af0d8500abc0cfc1c29008f80a68023e0916008f81c58023e171a008f85bc8023e0272008f86918023e1766008f85de8023e1f46008f80478055e067e015787a28055e16aa0ebe807ac0d4401eb0b8d007ac2db401eb0177007ac34cc01eb0fbd007ac34fc01eb0ccf007ac2cd401eb05fb007ac0d3401eb0e3b007ac3d1401eb02eb007ac028401eb00d1007ac326c01eb094d007ac3f2c01eb002b01194033e068200cf81a28033e18be00cf85c68033e16f200cf809c8033e066a00cf821f8033e0a2200cf859a8033e17ca00cf80158033e02ee00cf86668033e1eca00cf80568033e18d600cf80578033e1e1e00cf81a38033e1afa00cf868f8033e1a3a00cf86ea8033e02ea00cf85c28033e068600cf80728033e029a00cf802b8033e170200cf871f8033e087a00cf80a98033e1ada00cf817d8033e093e00cf82098033e005200cf8067803d601ae00f5829e803d601ea015787e88055e0d960350807ac2cd401eb034f007ac0a4401eb0293007ac164c01eb0867007ac270c01eb0287007ac169406b900e5828880396005600e5809c80396027e00e583d18039601420ee48057c0cd4015f05110057c2e34015f043f0057c2cd4015f01770057c3d94015f0ccd0057c2f94015f0c5f0057c2de4015f038b0057c116c015f034f0057c2b24015f03510057c02bc01cb0da90072c2e0401cb034d0072c32a401cb0d6d0072c054c01cb0b170589402be029a01908056c2e34015b0b790056c3e8c015b010d061440206171a0081805780206068e008181a180206067e00818040802b61a8200ad8059802b6033600ad80568039601ca00f5819c803d606ea00f5819e803d6068200f58788803d61afa00f5868c803d61baa00f5872f803d6068a00f5873f803d61c9600f581a5803d616da00f582cf803d6069a00f581b6803d6097600f586c68157201cb00ad0072c2e3401cb0d410072c066c01cb00b30072c02bc01cb014b0072c2de401cb043f0072c2cd401cb01a10072c3cf401cb00e5007ac324401eb0c93007ac346401eb0c85007ac391c01eb0e1f007ac0cf401eb013b007ac16d401eb0501007ac030c01eb0b81007ac2d641cad00c3821f8030e166a00c386f78030e167600c28072c2de401cb043f0072c2cd401cb01a10072c3cf401cb00ad0072c2e3401cb0d410072c066c01cb00b30072c398401cb00af0072c2e8c01cb014b0072c392c01cb0d770072c31b401cb05bf0072c054c01cb00f50072c039402af033d00abc10ec02af043900abc0b2c02af0157011bc36a4046f022b011bc10f4046f0e01011bc26a4046f02fb011bc0fdc046f0509011bc2ee4046f0303011bc03b4046f00f9011bc153c046f053d011bc0be41d15) (ReplayFast.packedGroup 3 0xab68113c31ac044f0b8d0113c2db4044f0b8f0113c1cfc044f0b730113c349c044f033f01b94045e07160117822d8045e1b52011781a68045e066a0117821f8045e0a220117859a8045e17ca011780158045e1702011785998045e02a6011785b58045e02ea011785e48045e069e011787b28045e06a2011786548045e0322011783a58045e067e0117821c8045e08a6011785a780db2015f038b0057c116c015f00af008bc08cc022f034d008bc045c044f01750113c2f24044f0b6d0113c0d44044f034f0113c089c046f0be5011bc326c046f0511011bc3614046f033f070a4045e07160117822d8045e015e011781198045e069a011780a68045e18d6011785d08045e171a011787de8045e0e7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x23785d0808de17e6023785f2808de193602378288808de1b0a02378606808de181e0237819f808de0676023781b9808de06e2023786c4808de166a0237879a808de1c02) (ReplayFast.packedGroup 0 0x23781c5808de08b602378113808de069e023785c6808de16f2023786d4808de069a))))
def a9 : List (Nat × Nat) := [(64,0x554078038413206001780b003a011), (71,0x15501c20b704f02640e202e0160074030011), (86,0x1c20d505b82b4132090), (87,0x1ac4cba554070835016209e04c82100e206e01700b003a011), (97,0x1970bf00f806d82e016c0b104f82140dc03e01780b002c011), (103,0xc680b805000d805c02c), (114,0x6b032e9740aa80fc07c027810007103700c003a011), (122,0xff07082dc1600a0), (139,0x1ac4cba5f807082e016c0b005002780e206e01700b003a011), (171,0x2aa02dc16202e016006002200f), (200,0x1ac4cbe08003f81f40f207103700f803a00e), (275,0x2fc83fc1c20d4058026410802e), (279,0x2e815c0ac04f01fc0fa07101700b003a011), (281,0xbf20fd070835013202e), (283,0x1ac4bf2554070835016009e04c82100e206e01700b002200f), (289,0x1ac410007f03e81e40e206e02800f0060029), (294,0x2aa02dc14002e016006002200f), (296,0xbf20d505b82c010802e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf80f3837ba011f0b8d0047c3504011f019b0047c02cc011f0b790047c2db4011f0b6f0047c351c011f01a10047c397c011f0fbd0047c333c011f0d770047c2cd4011f038b0047c122c011f0ed50047c3544011f0e3d0047c3004011f0c5d0047c391c011f043f0047c116c011f0c610047c0cfc011f09610047c056c011f04350047c0dd4011f034d0047c0d44011f05fb0047c03040989003985c6800e616f2003982ef800e6011e0039801c802be0c3200af8163802be1b0600af8057802ee067a00bb819c802ee195a00bb821b802ee087200bb819a802ee087e00bb86d4802ee1b1200bb8287802ee0a2200bb859a802ee045a00bb80a9802ee16e600bb85a7802ee066600bb85f2802ee005600bb8599802ee087a00bb8666802ee087600bb80ba802ee0176011781a68045e06a2011781a78045e01620c68805dc0b2c0177002b005dc2f940177059f005dc168401770d03005dc342401770c59005dc18e401770027005dc017401770f87005dc293401770007024d402be171a00af8163802be16f200af830c802be092600af81a3802be068600af819f802be0a4200af81a0802be1bb600af86be802be1a3600af868f802be1a3a00af86ea802be1cbe00af81a2802be1cfe00af864d802be069600af80ba802be179200af85b6802be0c5600af822e802be096600af825d802be0aba00af82dc802be1ad200af8057802ee01760117819c8045e06ea011781b98045e1b1a0117861b8045e1872011787ad80db201770341005dc0d1401770c99005dc0cd40177043f005dc144401770b35005dc00ac017707a1005dc054c170100af8290802be068200af81a2802be08ba00af82dc802be092600af868e802be1baa00af81a5802be097600af86b4802be1a3600af864d802be1bb600af81a3802be068600af819f802be029a00af870a802be053e00af8288802be00fa00af813f802be16720272801cc023c00730493001cc0d1c00730343001cc0cfc00730521001cc2e3400730b79001cc04e40073013f001cc317c0073024d001cc0244007300cf001cc14440073033d001cc00ac00730341001cc376c00730d17001cc35f400730d1f001cc347400730dd5001cc397c00730d19001cc0d1400730c6b001cc39fc00730e43001cc0d2c00730175001cc2f2400730b6d001cc18ac0073045d001cc34d4007304b3001cc12ec0073055d001cc16e400730d69001cc1e84007302eb001cc1e7c00730153001cc0db400730b4b001cc0bf400730761001cc2e0400730d0f001cc0d5c0073014d001cc1e5c007307a3001cc0dcc007300390057c02ec015f076506f74023e171a008f85bc8023e1742008f8047802be0c3200af8163802be1b0600af80578045e067a0117819c8045e195a0117821b8045e08720117819a8045e087e011786d48045e0a220117859a8045e1b12011785f28045e0056011785998045e02a6011785b58045e169e011780ba8045e17920117821d8045e0036011781168045e087a0117802b8045e1462011780138045e0aa6011785fe8045e0876011785f28045e0056011785d08045e00ae011785188045e004e011786c78045e01420117805e8045e022e0237827f80ae2045b0b350116c2de4045b0e01055b4045e08760117800d8045e05b6011780158045e17ca011785d08045e00ae011785188045e004e011780338045e0142011782a98045e0a3e011786d08045e09960117862c8045e0b6e052c805ec0d34017b0ca901a7402be171a00af8163802be18d600af85bc802be0c3200af81a0802be068a00af8057802f6068e00bd86be802f61a3600bd868f802f61a3a00bd872f802f6068600bd873f802f61c8600bd80ba802f6179200bd85b6802f6067e00bd8665802f6067600bd808b802f6046e00bd819c802f606ea00bd81b9802f6186e00bd861c802f61eb600bd81b6802f6047600bd812c802f602a600bd805e808b61fa2022d806b808b601c2022d86c7808b61f62022d8288808b600ae022d81b8808b6156a036e805ec2de4017b0b8d005ec1864017b02c7005ec31ac017b0e43005ec0964017b0153005ec116c017b02db005ec0d04017b0345005ec2db4017b0ccb005ec2f24017b0175005ec0df4017b046b005ec2e84017b0d53005ec157c017b00c7005ec02f4045b02390116c2ad4045900bd8175802f6059600bd8015802f61eca00bd8343802f600ba00bd805e8096e0992025b833b837b204b30c39012cc335404b30e53012cc36dc04b305d5063c408ee069a023b81a8808ee1b1a034e811bc3474046f0341011bc0d14046f0e5f011bc2db4046f0ccb011bc2f24046f0175011bc2de4046f0b8d011bc1864046f02c7011bc35f4046f0e7f011bc0cd4046f043f011bc0394046f0b35011bc015c046f0b81011bc10f4046f0ab7011bc0bec046f03c5011bc0bc4046f00ed011bc38a4046f0509011bc0bcc0a95011781a38045e06860117819f8045e029a0117870a80392015f0b8d0057c0b1c015f0c6b0057c2de4015f06190057c0e2c015f048b0057c116c015f00af008bc2f84022f0c61008bc0d3c022f015f008bc2db40e7d00af81c5802be08b600af85c6802be058e00af8635802be16f200af830c802be015e011786d48045e069a0117808b808de044e02378666808de1592023781a7808de06a20237811b808ee04760259861b8096604b2025b86938096e0322025b87218096e1872025b80a98096e19b2025b86db8096e1ca6025b82ea831e204b3038b012cc116c04b30351012cc0d3c04b30ac9012cc0ce404b30da9012cc0d3404b3033f012cc0dd404b302d7012cc02c404b30247012cc054c04b30b4f012cc0db404b302cb012cc388c04b304a3012cc3c0404b30021012cc03741c690247819f8091e0676024785c08091e1b12024785a58091e06e2024781b68091e19520510811dc177c04770471011dc0dcc04770455011dc0cfc04770d2d011dc358c04770b17011dc064404770e25011dc0cb40477058f011dc054c0477023b0123c2d2c1701) (ReplayFast.packedGroup 3 0xbf3008bc326c022f0b13008bc3614022f0c0b008bc2fa4022f033f008bc16a4022f0377008bc0b5c08a500bb85b6802ee16de0b8e8057c0d04015f03450057c2e84015f0b8d0057c3504015f019b0057c02cc015f0b790057c0534015f008f0057c02bc0177012d005dc34bc01770d19005dc317401770c85005dc395401770c9b005dc0cfc0177038b005dc056c0177013b005dc332c017701e7005dc116c01770def005dc0d440177034f005dc2b2401770375005dc0dcc01770f2f005dc02c401770ec1026a402be174200af80a6802be011e00af86a0802be171a00af87ef802be1aee00af85e9802be1cbe00af87de802be199e00af86de802be1aa200af87a2802be067e00af864d802be06e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2fb008bc3c64022f0509008bc343c022f0477008bc03b4022f00f9008bc14f4022f02f9074540086086e002181c58008608b6002181a880086069e002181a68008605be0021808b8008603220021819f800860b52002181b68008608a600218780800861c46002180628008605ae002185e080086004201e7865a8079e01ba0e34808bc0bac022f) (ReplayFast.packedGroup 1 0x8bc02cc022f0d41008bc2e34022f0b79008bc36a4022f0d7d008bc0fdc022f0b35008bc066c022f0e4b008bc16fc022f0c6d008bc3f7c022f0e61008bc26a4022f))))
def a10 : List (Nat × Nat) := [(16,0x3589974aa80fe07e03e01740b605702000e206e01f00b803a011), (28,0xaa80f0070827813202e0160074030011), (71,0x65d07f838413e099038814006002c), (87,0x1974aa80e1058827c13207101700b003a011), (93,0xff07082c014009f), (94,0x3b583f81f807101d807c03a011), (139,0xd6065d07803841600ad054827c132084), (278,0x7083501600af05682a4132084), (285,0x76b35819741fc0fc07c01b8076037), (291,0x1978c6a0e105f02e01600af05002780fe07d03880b003a011), (300,0x7203781a00be05b02c015e084)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf809c802be027e00af8055802be1bae00af8288802be0f4600af8013802be008e0ad68055c2e8c015704670055c011c1461001f81a08007e068a001f81be8007e06d6001f822d8007e072e001f82ad8007e0b72001f823e8007e0c06001f856483442002300a10008c02ac0d750005823e800161afa0005868b8001618a6000587d0802ba000303410000c0d140003037d0000c0dac000305210000c0154000303970000c156c0003047d0000c347400030d1f0000c35f400030f3b0000c3d4400030b790000c08e4000305dd0000c3274000300010002c0014002301530008c37e400230d130008c2f5400230175059940016171e000585988001602ea0005859a8001612da02348000c0d04000303450000c11f400030d1f0000c0df40003036b0000c0e5c00030f510000c3cec000305210000c08e4000305dd0000c3274000300550000c346c00030b790000c0004000b015b0002c2f54000b0bdf0002c0c8c000b0b7d0002c054c000b051d0002c2cec000b00050008c0044003f03c9000fc3a9c003f0119000fc150c003f0c75068740046068e001181a1800460496001181b680ce2000b03410002c0d14000b047d0002c347c000b0c9d0002c0154000b055b0002c16e4000b037d0002c0dac000b0d1d0002c346c000b0ba30002c1564000b004b0002c011c000b00870002c363c000b04f50002c1aec000b02290002c11ec000b00050008c0044003f0041000fc007c04b70cab012dc30440841024b85d18092e066a024b86f78092e0a22024b815a8092e00560a4480adc0d0402b7034500adc0df402b7036b00adc0e5c02b705dd00adc148402b7005500adc116c02b70f3b00adc2e8c02b7047d00adc0d1c02b7034300adc0cfc02b7033b00adc3d4402b70df900adc0d3402b7007f00adc039c02b7051100adc375c02b70f4900adc028402b704f500adc1d8c02b70a3100adc11ec02b70cab00adc004402b70c1100adc02340b09000181a080006068a0001823e800061a3e000181be8000606d6000181cb800060472000182ee80006193a0001802a8000608b6000182ad800060b720001868c800061a3a0001868d800061afa000185d180006068e000181a180006067e0001819d8000616f200018301800061592000184b6800061a2600018688800060a22000180a98000600f60001803a80006014200018060800061bae0001812080006048a0001827a800060126000183b1800060002015b817e8056e0496015b81978056e0986015b807b8056e02b6025b80878096e02d603ae811cc015404730341011cc0d140473037d011cc0dac0473045b011cc156c047305b9011cc11f404730d1b011cc35f404730d17011cc2e8c04730b79011cc02040473024d011cc0d3404730239012dc2d9c04b70c53012dc2ccc04b70153012dc0bfc04b70301012dc2cd404b70d37012dc08d404b70277012dc00ac04b70eef012dc2b5404b70bed012dc09240995024d85ea8093616ea0b32811cc01540473045b011cc0d1c04730343011cc0cfc0473033b011cc17ec047300e5011cc0cd404730371011cc2c8c04730b35011cc054c16610081802a802060682008181a2802060ab6008182dc8020606fa008181b58020608fa0081868e802061a36008186be802061a2e008185d180206027e00818040808e6049a02398057808e616ea02398764808e61b0e023980a9808e60472025b819a8096e1bde025b815a8096e008e04668126c0154049b0ba30126c2d9c049b0c530126c39ec049b01530126c08e4049b03350126c37bc049b02b50126c011c08cd0239802a808e61746023981a3808e606860239819f808e606760239819c808e606ea023981b6808e60a36023980ce808e6008e023986eb80ad2015f03410057c0d14015f037d0057c0dac015f045b0057c0d34015f03970057c11f4015f03470057c0d0c015f033f0057c0cec015f06030057c17ec015f0ee50057c0bac015f00e50057c0284015f00d10057c375c015f07630057c253419550081823e802061afa00818623802061a2e008186258020602e6008181a080206068a008181be8020606d60081822d80206072e008181a38020606860081819f802060676008187e0802061a66008186c08020602ea00818710802061dc6008183018020601ca0081817580206014200818068802061bae008183b180206129a0caa801cc2de400730015001cc2e3400730081001cc00e4015f0d410057c02cc015f019b0057c079c015f033d0057c0d04015f00af011cc0d1404730521011cc124c0473037d011cc167c0473045d011cc3e2c04730d1d011cc34640473046b011cc0d44047305b9011cc2e1404730b6d011cc3f7c04730e4b011cc12ec047304b3011cc0a0c0473027f011cc35a41b1901e7819c8079e086e01e7821f8079e16be0d888057c2e84015f00b30057c2e34015f0b790057c02bc03cf0da900f3c02ec03cf023700f3c079c04730d2f011cc324404730c93011cc2f6c04730b57011cc300404730d19011cc31740473033f011cc14240473038b011cc056c0473033b011cc116c04730351011cc2b240473034d011cc0bac0473057d011cc31cc04730431011cc2d7c1b1101e785c68079e015e01e7805d8079e046e01e785bc8079e1b5201e786a08079e033601e780598079e1fbe01e787258079e1aee01e780a98079e004201e780c78079e03ce043e8010c08dc0043038b0010c0084047305fb022d408de0682023781a2808de17c202378665808de069e0237868e808de08b6038a80f3c2de403cf0b8d00f3c2cd403cf0b3300f3c05d403cf0d4100f3c35dc03cf015300f3c3f7c03cf043700f3c392c03cf00bb00f3c36a403cf034100f3c0d1403cf037d00f3c11ac03cf05b100f3c2e8403cf019b00f3c02cc03cf002100f3c0d1c03cf0d1f00f3c347403cf034300f3c0cfc03cf036d00f3c114c03cf02db00f3c08ec03cf045b00f3c164c03cf011700f3c10f403cf005700f3c3b9403cf00e100f3c3f3c03cf035500f3c031c0661) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x119823e804661afa01198623804661a2e01198625804660682011981a28046606fa011981b58046608b6011981cb804660ab6011982dc8046618a60119875a804660c060119826e8046605d6011980758046601420119806880466129a01198657832aa000b00010002c0504000b03410002c0d14000b037d0002c0dac000b05210002c0154000b03970002c156c000b05b90002c11f4000b0d1f0002c3cec000b0ba30002c3d44000b0bcf0002c2f5c000b0bd10002c0014023305dd008cc056c02330c9d008cc00440233001f008cc02bc0233007f008cc01ec02330075008cc08d402330241008cc3b34048900af802a802be1a3a00af868d802be174600af81a3802be068600af819f802be0676) (ReplayFast.packedGroup 2 0x92e08fa024b85d18092e00aa024b811c8092e008e024b81a08092e068a024b82ad8092e0b72024b81be8092e06d6024b868e8092e1a36024b80a58092e068e024b81a18092e0232024b80a98092e16e2024b85b48092e1ee2024b81b68185a04730d3d011cc32bc1955))))
def a11 : List (Nat × Nat) := [(0,0x32e95501e00e0050027813206001780b003a011), (2,0x32e95501e00e0058827813206001780b003a011), (8,0x3581974aa817103701780a0030017808003a011), (15,0x19742e00fe07c03800e206e030014006002f), (16,0xd6265d2aa03f81f80f805d02d815c07101f00b803a011), (28,0x2aa03c01c209903000b003a018), (64,0x1974aa80ff07002c414009e03881b80c005001780b003a011), (85,0xeac7032aa01b80c805001f00c005e0290100074022004), (87,0x7563819ac0cba55405882780e206e02f014007c02f016008003a011), (140,0x65d2aa03fc1c00be03881b80c0050018008003a011), (173,0x65d2aa03f81f80f007002c413c06001780b003a011), (243,0xc680b8050027c05c02c), (283,0x32e83f80e206f), (284,0x6b032e9550220030010007402200e), (293,0x32e95501fe0e003881b80c0050017808003a011), (294,0xff07e82e01600a0)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd864580336166a00cd85bc803360e2600cd85bf803361c3a00cd84f18033608de00cd807880336077e00cd820a817220113007f0044c00ac01130ba30044c0a0c011300270044c313401130ca30044c00641579000d82908003606d6000d81be800361a0e000d8682800361a06000d868080036067a000d819c80036066a000d8288800361f66000d8015800360bbe000d8287800360666000d821f800361746000d80a5800360272000d809f80036188e000d862580036001a008980a6802260aa2008980128022602a6008985b88022616d6008985b480226052e0089814d8022609ca0089816d8022605960089800d8022600d2008980328022600c200898022802260082008980b780226106e008980b580eca004b05210012c0dac004b037d0012c322c004b0d9d0012c0bec004b0d070012c312c004b0d010012c311c004b0b350012c1c4c004b0b7f0012c3874004b09e30012c2dd4004b0deb0012c342c004b039b0012c0c74178d000d82908003606d6000d81be800361a0e000d8625800361a02000d8623800360d1a000d82f2800361916000d819e800360672000d819a800360a22000d801580036087e000d859a800361e76000d823e80036068e000d81a180036067e000d819d800361ea2000d809c80036027e000d80418003604d6000d85748003605f6000d813f800360e26000d85bf800361d6a000d81538003613c6000d80ba80036001a0025874c8009602ca0025801280226019a05788041c14840107036b0041c0df401070d070041c312c01070d010041c311c0107068d0041c179401070d030041c322c010703390041c0cd4010705110041c3ecc0107002b0041c3cec01070ba30041c052c01070f510041c04fc01070a310041c2914010700250041c054c010707bf0041c01cc010707130041c3ad4010702970041c0a6c010702a70041c023401070f8f0041c003409dd0005819e8001606720005819a800160a220005801580016087e0005859a800161746000585bc8001602720005809f8001600aa000580028020e0106008986f780226087a00898143802260bba008981cb8022606d6008987d98022606fa00898681802260112029180a980a4615aa0291809880a461d460291871480a460796029180a180a46008e0fa68044c1444011307130044c0224052302ab0148c02841d310287802a80a1e00560287819e80a1e1746028785f180a1e00fe0287814180a1e004e0287802380a1e189a0287813980a1e15ae0287800e80a1e08720287831b83f4a0507007f0141c2f8c0507002b0141c2e8c050704f50141c3a8c19490089817d80226166a008983898022616fe008980ba8022607a6008981e88022602c6008980b2802261e3609e28041c01540107002b0041c2cd40107033d0041c0ce4010703350041c2e8c0107013f0041c28c4010700250041c009c010700470041c020c01130cf30044c10e4011302730044c1774011303970044c0dac01130fb30044c0df401130c8b0044c340c01130a450044c054c011300730044c1c4c0113029d0044c0aac01130f8f0044c0034011303dd0044c13bc011300890141c2fc405070d450141c0b84175d02738015809ce17460273803f809ce1b1e02738626809ce1b660273821d809ce027a027380a3809ce169a0273817e8044a000b00550002c0cf4000b03390002c0cd4000b05110002c00ac000b043f0002c2cd4000b047d0002c0d1c000b03430002c0cfc000b0b790002c04e4000b013f0002c001404e7027f0139c382404e707130139c2dfc04e702730141c05d405070b750141c0dac0507037d0141c178405070c830141c110405070e990141c11e4050700a10141c0d34050702b10141c18bc050703810141c16dc08ad027f819e809fe0672027f819a809fe0a22027f8015809fe0296027f80a9809fe16e2027f85b4809fe0872027f8159809fe0876027f8012809fe004e027f8023809fe0036027f8326809fe072a0f728139c116c04e703970139c05cc04e700550139c00ac04e70b350139c2e8c04e7013f0139c382404e707130139c2dfc04e706030139c05d404e70e210139c11e404e702a90139c16e404e70273013fc028404ff0605013fc18bc090d0273859a809ce08fa02738399809ce1fb2027387c3809ce195e02738127809ce057a0273821e809ce1f8e02738150809ce1f86027387c2809ce1692027385a3809ce06b20273817d809ce1b3a02738623809ce1896027382d382f1a000b0b790002c0cf4000b03390002c0cd4000b05110002c001404e700550139c00ac04e70ba30139c2f3c04e70bd10139c37bc04e70a310139c009404e700270139c011c04e700a10139c33cc04e704390139c3e7c04e70273013fc09dc04ff036b013fc0df404ff0d01013fc341c1cb9027781cb809de08b602778301809de0bf604fe8139c0cf404e703390139c0cd404e705110139c04fc04e70de50139c3b2404e7043b0139c35ac1dd50005802a8001600560005819c80016087e0005859a8001617460005809f8001604da000586f780016146200058002809ce008e02738050809ce072e02738679809ce06d60273821c809ce06fa02738699809ce16e202738698809ce0e26027380ba809ce16ce02738220809ce09fe027387ba80ac204db0b310136c2dac16650005802a800160056000585d18001614620005802380016014200058679800160872000586988001602ea000585b38001609fe06028000c00e400030f3b0000c005400030ba30000c3d440003047d0000c2de4000303410000c35f400030d1b0000c347c00030d1d0000c0d140003037d0000c156c0003036b0000c16e4000303970000c116c000305210000c0154000300010002c0504000b00050136c08e404db00270136c011c04db024b0136c028404db05dd0136c007c04db0c9d0136c097c04db034d0136c096c04db01530136c02ac04db0ad70136c32c404db0627011a4097e1a3a025f80738097e08e6025f87ba832aa04b70bd5012dc2f7c16fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1981578006600fe0019804480066029a001982a88006605f60019806680066010a0019814b80066078a001982728006605e20019801480066025e00198076800660d5e001981c380066082a0019800c802360b86008d82d78023609de008d815380236011a02ac8042c0bec010b0f510042c3cec010b05210042c3ecc010b036b0042c0df4010b0d030042c0224010b014d0042c3404010b0c830042c10bc010b0c8b0042c1584010b0b350042c2e8c010b04130042c2d34010b053d0042c0cbc010b029b0042c363c010b001b0042c00a4010b00690042c021404ff0657013fc3c3404ff035d013fc304c04ff05a5013fc2ebc04ff02a7013fc2fc40ca500cd817d803360a4200cd81b58033606fa) (ReplayFast.packedGroup 2 0x600720001879d80006002a000185d1800060296000187a88000616f20001809c80006027e0001800080016067a0005819c80016066a0005821f800160a220005801580016000a000d82908003606d6000d87d98003606fa000d8645800361a02000d8681800361a0a000d868380036001a))))
def a12 : List (Nat × Nat) := [(0,0x554078027813206001780b003a018), (18,0x1fe0f007002f81700b005682a4138090038018005e01f), (65,0x18d0aa80ff07803801700ad04f01c00c003001780a403a011), (68,0x15500fe06e02f014006002f00f8074022004), (301,0xfd07c82f81700b0), (303,0x1d58e066b032e85c00fe07d03881b80a0030), (310,0xff05e02e01600a0), (313,0x197025c11e05e02dc0fe030017807c03a011), (315,0x1c0c2e00fc07c03800e206e0300140060029), (321,0xaa811003f81b80a0030017807c03a011), (323,0x65c2aa038017807f03881b80c0050017807c03a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3181a0800c6068a0031823e800c61a3e003181be800c606d6003181cb800c6010a003182ee800c6193a0031868e800c60ab6003182dc800c618c20031822d800c61a360031864d800c61a32003186be800c6068e003181a1800c61ea20031812e800c6047a00318288800c604520031871f800c6186e003186f3800c6197a00318120800c61d42003180a9800c605aa00318165800c61bf2003180b8800c604d600318631800c61666003180a0800c604720031806a800c600b600318033800c607ea0031822f800c6016e0031865c800c609ee00318064800c600620df48135c177c04d704710135c024c06f5025d81a080976068a025d81be8097606d6025d81cb809760bba025d823e809761a3a025d82ad809760b72025d86308097608b6025d868d809761936025d868c809761a3e025d86be80976068e025d81a180976027e025d8015809760472025d8013809760142025d86c78097604be025d81a68097604ba026b80a9809ae0e1a026b87eb809ae02ea026b8074809ae1592026b867c809ae1ada026b875b809ae06da026b874f809f204bb0b35012ec0d1404bb047d012ec32f404bb0715012ec2dfc04bb025b012ec098404bb0361012ec05d41c1d016381a08058e068a0163823e8058e1a3e016381be8058e06d6016381cb8058e0bba0163864e8058e1a3a016382ad8058e0b72016386308058e08b60163868c8058e1afa016381a38058e06860163819f8058e02720163809f8058e029a016386568058e1c2a016382888058e0056016383d18058e004e016380508058e1b1e0163812f8058e06da016381a68058e0236016380b18097604de025d81388097616aa025d87df8097604ba026b856483d2202c70b4b00b1c053402c7034100b1c0d1402c7037d00b1c0dac02c7045b00b1c2ce402c70b3b00b1c09f402c7026100b1c3b3402c70ac907a44046e00fa07468042c0d04010b03450042c0df4010b036b0042c11f4010b0d1d0042c156c010b05b90042c3184010b0d190042c35f4010b03470042c0d0c010b033f0042c0cec010b0f510042c311c010b0085008dc046c02c7026f00b1c08d402c70c3700b1c2dcc02c705bd00b1c00ac02c704fb008c4046e08fa011b86be8046e1a3a011b81a08046e068a011b81be8046e06d6011b81b38046e0ab6011b82dc8046e1a32011b868d8046e068e011b81a18046e067e011b87a88046e0272011b809f8046e0bbe011b859a8046e1c82011b81368046e047a011b81b98046e0282011b87778046e066a011b82878046e0666011b80668046e00ae011b81308046e0202011b80a98046e16e2011b85b48046e04fa011b81408046e0b52011b816d8046e0036011b83218046e0052011b80348046e1c66011b86d08046e028e011b81af8046e0a9e011b86728046e06c2011b80908046e10ce028c8080c11f402030d190080c3674020302fb0080c35f402030e410080c2cd402030c470080c345c02030c4b0080c1c5402030b7f0080c343c020309e30080c2dd402030deb0080c342c0203039b0080c0c74178d00cd823e80336068e00cd81a180336067e00cd81b980336066a00cd811e80336068200cd81a28033606fa00cd81b5803361a3a00cd82ad803360b7200cd8630803361a3600cd864d803361a3e00cd809c80336027e00cd83d180336023200cd80138033602a600cd85b4803361c2602808042c0d04010b03450042c0df4010b036b0042c11f4010b0d1d0042c156c010b05b90042c3184010b0d1b0042c326c010b0d1f0042c0d1c010b03430042c0cfc010b01390042c04fc010b014d0042c3854010b05110042c00ac010b07a30042c0464010b00270042c054c010b0b9d0042c2da4010b0e1301404000600720001823e80006068e000181a180006067e0001819d80006002a000187a88000616f20001809c80006027e000180a5800061e76000180008021616ca00858042803360a4200cd813c8033606d600cd859a80336001a00cd81be80336055e00cd81a280336191600cd8680803361a0e00cd81a0803361cd200cd87258033618da00cd861780336067a00cd814b803360a0200cd814d80336045600cd81358033615d200cd817d80336188600cd80668040618660101823b80406198e0101867e8040619ba0101850780406178e010181bc80406073a0cde8066c0bec019b05210066c0dac019b037d0066c322c019b0b350066c2de4019b0e1d0066c278c019b046f0066c3574019b06650066c0efc019b010102e44021616ca0085879d802161746008580a5802161ea2008585bc8021600aa0085800280216067a0085819c80216087e0085859a80216010a00cd859880336166600cd87708033602a600cd85ac8033602ea00cd821c803360b7e00cd872b80336087600cd80ce80336087a00cd87008033605f600cd804680336026200cd80788033609ea00cd86e980336008e00cd823b80336028e0e0a8046c10f4011b043f0046c38a4011b0d550046c050c011b01630046c3e9c011b00a901e94021602720085819e8021606720085821f80216001a0085859a8021616ca008585bc802161bde0085859d802161f46008580cd8021608720085800c8021602a6008585ac802160456043a800cc2d940033019b000cc052c0033047d000cc2de400330b7d000cc35dc00330175000cc322c00330c91000cc324c00330c01000cc34ac0033037d000cc156c00330eb3000cc3b5c0033036b000cc327400330501068940036166a000d85b28003616f2000d85b78003604da000d85be800361676000d85b3800361f46000d87f2835da000b00550002c2d94000b0f510002c11f4000b0b790002c0d04000b0d170002c35f4000b0d1f0002c3474000b0d190002c0d14000b0d770002c0df4000b055b0002c054c000b0b6f0002c0dac000b0df90002c0e5c000b045b0002c2f54000b05dd0002c3274000b0d130002c05d4000b0ac90002c2ccc000b03230002c3704000b051d0002c343c000b0c430002c0f1c000b04750002c046c0b81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5b81be8016e06d6005b868e8016e0ab6005b82dc8016e18c2005b868c8016e1afa005b81a38016e0686005b819f8016e0676005b81308016e087a005b81b78016e1c7e005b861b8016e1872005b86f38016e197a005b819c8016e06ea005b87d78016e02a6005b808d8016e05b6005b81658016e0036005b80348016e01ae005b80328016e191a005b86d08016e07ea005b833d8016e028e005b80698016e1bea005b822f8016e013e005b81d58016e183a005b80a18107200630f510018c2de4006300850018c058c006303410018c0d140063047d0018c347c0063037d0018c0dac006303970018c177400630c9d0018c346400630d7d0018c0d1c006303430018c0cfc0063033b0018c04e40063013f0018c00c400b7026f002dc08d400b70371002dc38fc00b7002b002dc1e8c00b70271002dc009c0235003187a8800c616f200318042800c602c60031823e800c61a32003186be800c60062005b802d80326047a00c987c980326197a00c980a9837e200b7047d002dc346400b70d9d002dc0d0400b70345002dc347c00b7037d002dc0dac00b70397002dc177400b70c9d002dc347400b7055b002dc16e400b70c61002dc116c00b70d1b002dc326c00b70d7d002dc0d1c00b70343002dc0cfc00b70139002dc04fc00b7002b002dc08e400b70027002dc028400b70d8f002dc097c00b70ea1002dc0d3400b7011b002dc3e4c00b70627002dc0dcc00b7027d002dc0a2c00b70ac90109400c6166a) (ReplayFast.packedGroup 0 0x16e0056005b802b8016e0682005b81a28016e08fa005b868f8016e193a))))
def a13 : List (Nat × Nat) := [(0,0x2aa03c013206001780b003a018), (2,0xcba0f0070027c13207103000bc058011), (6,0x1fe0e0056827c132090), (12,0x63407f03801a80be05e027c132071030014005e011), (24,0x65d2aa03c01c009e04c81c40c003001700b003a011), (45,0x65d07002c015a0a803f81c40c0031017007c03a011), (66,0x65d2aa03fc1e00e005c02780e206001700b003a011), (70,0x2fc0220100071037014007c03001780b005000e), (102,0xcba55407f838015c09e03881800a0030017008003a011), (128,0x65d07f83c01c00be05c02c015a0a904e02400c001f), (141,0x1ac0cba5d008f01fc0bc037010007c03a011), (177,0xcba55407f038016209e04c81c40c005001700b003a011), (309,0xaa807f03c81c80e206e03201780a805001f00ec060029)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3782e481632002700010009c00e40027047d0009c0d1c002703430009c0cfc002700150009c3d4400270b790009c004c006f0b65001bc079c006f033d001bc0d04006f0d17001bc347c006f0d1d001bc3464006f0345001bc30bc006f019b001bc392c006f0d77001bc0df4006f055b001bc3d2c006f027d001bc0a04006f05a9001bc054c006f0b6f001bc0dac006f05b9001bc09bc006f0373001bc0a3c006f0f81001bc0b6c006f0dab001bc2cd4006f0017001bc2ccc006f0175001bc19ec006f00dd001bc037c006f00e1001bc038c006f03f5001bc117c006f00b7001bc00dc019300570064c10f4019300c90069c05c401a70c230069c194401a705870069c187c01a701430069c04ec01a70f7f014240326068200c981a28032608fa00c9868f803261a2e00c985b2803261a3200c986bb8032616de00c98617803261e9600c987c0803261a3a00c981be8032606d600c980cd8032604fa00c9872580326050200c981478032602a600c985bc80326166a00c985998032602ea00c9833d8032601be00c9822d80326068e00c981a1803260b5200c9814680326047600c982a680326152600c980a3803260a9e0d0e801bc05d4006f0d7d001bc0f44006f0fb7001bc097c006f0607001bc0dfc18450017823e8005e16f2001785b28005e03ce0017819e8005e1a320017868b8005e185e001787a58005e04de0017859a8005e1aee001785b78005e1b56001781a08005e068a0017868f8005e1f02001781478005e068e001781a18005e067e001781b98005e02a6001787258005e0502001782ad8005e1a3a001786be8005e029a001785e98005e1676001786f78005e1bf2001781358005e0516001781918005e1b820017866b8005e08ea0017863a8005e078e0017818881702002700010009c00e400270b790009c0054002701390009c04fc002700170009c0cf4002703390009c32b4002704370009c0cd40027043f0009c144400270b350009c00ac002700850009c0324002700570009c10f400270fb50009c3e4400270ddd0009c191c002704390009c17cc0027043b0009c0b2c002702db0009c006c0027009f0009c02f4002700290009c01a40027045b0009c19340027051f0009c3684002705d70009c0dac002705b70009c051c0027037d0009c31140027054f0009c320c0027032f0009c1104002704570009c004c006f00370069c109c01a702d3071540326027e00c9800a80326027200c985bc80326000200c9819e80326195a00c9821b80326067200c9821f80326010a00c9819a803260a2200c980158032617ca00c9859a80326007200c987a880326019200d386488034e17b600d3859f8034e180200d386228034e1d8200d386fb8034e1d2600d380848034e087600d381cd8034e013e00d387da8034e004e0a308064c0cf4019303390064c10fc01930b350064c32b4019301390064c04fc019300c90069c30fc01a70b3d0069c2f7413c500c9819e80326067200c9819a803260a2200c980158032617ca00c9821f80326166a00c9821b80326195a00c9809f80326197a00c986f38032602a600c9867c80326087600c981658032605b600c9804f80326004e00c980348032609ea00c987c380326194a00c98127803260bae00c9809880326087a00c9871480326026a00c9808180326028e0382804fc006c013f002b004fc2f94013f0d8f004fc0f64013f05dd004fc0e5c1f650085859a8021616e6008585bf8021616ea00858018802161922008585ed80216167e0085860080216188a008586fb802160212039a8018c2cd400630e410018c30fc00630b3d0018c2f7413c50017823e8005e068e001781a18005e067e0017819d8005e1ea2001785bc8005e0682001786be8005e1a3e0017868e8005e1a32001781a28005e06fa001782ad8005e06d6001782dc8005e072e001786308005e010a001782ee8005e193a001780b18005e00620017804f8005e04de0017811a8005e087e001781b88005e09f60017871f8005e186e0017861c8005e1eb60017866a8005e0056001781ba8005e04ea001780a98005e02360017816d8005e05960017800d8005e00d20017806b8005e00ca001780308005e1d2a0017833d8005e028e001780698005e08be001781d58005e002e00c980a18353a013f0031004fc015c013f0f51004fc2de4013f0085004fc058c013f0341004fc0d14013f037d004fc0dac013f047d004fc3474013f055b004fc16e4013f0c61004fc116c013f0d19004fc35f4013f0347004fc0d0c013f033f004fc2cd4013f009f0064c08f4019305110064c08a401930c370064c30e401930f930064c191c0193053b0064c3a84019302fb0064c08ec0193053d0064c11bc019301070064c153c1a1d009f81a08027e068a009f823e8027e1a3e009f81be8027e06d6009f81cb8027e0bba009f864e8027e1a3a009f82ad8027e0b72009f86308027e08b6009f868c8027e1afa009f81a38027e0686009f82ef8027e08e2009f80158027e00b6009f86ce8027e013e00c9871f803261bce00c987c980326017a00c981a6803261d4200c9814a8032601ce00c9808d8032601ae058e804fc0bec013f002b004fc0d04013f0345004fc11f4013f0d1f004fc0df4013f036b004fc0e5c013f05dd004fc3274013f0d19004fc35f4013f0d17004fc0d1c013f0343004fc0cfc013f0b79004fc04e4013f013f004fc10dc013f0373004fc0cd4013f009f0064c054c019300c90076c0db401db0b4d0076c09f401db02f10076c046c01db00ed0078c035c01e304150078c36b401e305c30078c0a2c01e3046f068740326005600c981a080326068a00c9823e803261a3e00c981be8032606d600c981cb803260bba00c9864e8032608b600c9868d80326193600c986be803260aea00c9870980326017a00c9806b803260c4e00c981458032615920f4c804fc0bec013f0b35004fc11f4013f0d19004fc2de4013f0715004fc33bc013f0d0f004fc278c013f046f004fc03c4013f03bf004fc10540b91) (ReplayFast.packedGroup 3 0x3787ec800de008e0e0a8009c00ac002702db0009c2e8c0027001b0009c129400270abd0009c0e1c002705ad0009c166c002702c10009c012c1f4d0001800a8000602720001809f8000616f20001801c80006000200138009800de0a4200378577800de0ac20037813c800de0512003781b5800de010a003781be800de055e003781a2800de190600378645800de1a0200378683800de068200378217800de197a00378346800de1bce0037861c800de1b060037819e800de02a6003785af800de19f2003782f2800de053600378129800de05960037816d800de00360037804f800de00d2003786d0800de1d2a00378030800de1e1a003781ae800de06ca00378062800de02c20037860c800de069a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39869180cfa006f0c51001bc004c006f04b5001bc06bc006f0337001bc0674006f033b001bc06d4006f033f001bc348c1cb9001380158004e00260037815e800de0082) (ReplayFast.packedGroup 0 0x37801b800e600e600398036800e6096a003980da800e6066e0039872e800e60676))))
def a14 : List (Nat × Nat) := [(0,0x15501e009903000b003a018), (9,0x15500e206e02800f8076030017807c03a011), (11,0x15501e00e0058827c132071030014005c02c), (24,0x3fc1600af0568270120084), (27,0x2aa04001fe0e4054027813007103701400760300178074030011), (66,0x7f83c01700b005782b4138090), (79,0x11e07f03800c003e01d807c03a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf18725803c6191200f18648803c6192600f18633803c61c7600f180748084201d7014d0075c2e8c01d705150075c0cd401d703390075c0cf401d700eb0078c03c4020701450081c2cec02070dd70081c307c020701e30081c07a40207033b0081c00ac02070f650081c061c020705b90081c0cfc02070a3d0081c212c015d00f1805b803c6020600f18693803c6067e00f180788041a020700eb0081c31ac020700b70081c0534020701030084c041c021303430084c34bc02130d2d0084c358c02130d850084c0d1c02130e430084c0e2c021305050084c116c0213034f0084c3894021300890084c344c021301b70084c06d402130ac90084c039c0213065d01a64041e01d6010780a68041e17460107828a8041e066a0107819c8041e027e0107819f8041e06da0107819d8041e06ea0107858a8041e1bae010785a68041e1f0e0107802383b7a020700eb0081c31ac0207014d0081c03c40207033f0081c0d0c02070d2f0081c34b402070d630081c3614020703470081c390c0207038b0081c38340207045b0081c036c020700470081c02a40207034f0081c3f34020707690081c367c020700e90081c05040c3500f180a6803c6174600f180a5803c60a2a00f1809f803c6067600f18241803c6162a00f186eb803c61f4e00f1802383e1a01d7014d0075c145401d703350075c0ce401d7033d0075c04fc01d70d230075c2ecc01d70bbd0075c345c01d7033f0075c3d1401d70e3d0075c0e2c01d7048b0075c0cec01d70b150075c02ac1bad00b780a6802de174600b78628802de016e00eb8076803ae166a00eb859d803ae01d600f1805f803c6033a00f180718103a01db0d410076c2d6c01db05150076c07a401db03710076c0cec01db033f0076c0d0c01db0b050076c0d1c01db0b0300f2403ae1a8200eb85ad803ae18a200eb80a6803ae174600eb828a803ae066a00eb859a803ae167600eb805f803ae033a00eb8071803ae06ea00eb819f803ae068600eb8697803ae160a00eb81a3803ae1cfe009a8071c350401c70b5b0071c145401c703350071c0ce401c7033d0071c2e5c01c70b610071c39a401c70c890071c309c01c7012d0071c324401c70c930071c346401c70e550071c05d401c70c670071c0e2c01c7048b0071c3cbc01c700a90233402fe1a8200bf85ad802fe029a00bf828a802fe03ae00bf86eb802fe067600bf819f802fe068600bf8582802fe068e00bf85818074a016f014d005bc004c016f01c5005bc12d4016f0c1f005bc06fc016f0337005bc16e4016f033b005bc0cfc016f0343005bc349c016f0d2f005bc34b4016f0d63005bc3614016f0d23005bc0d1c016f0e43005bc31ac016f038b005bc3894016f045b005bc02ac016f0d13005bc09ac016f0141005bc039c0c35008180a68020600020081828a80206066a0081819c80206067a0081878880206002a008185d1802061bb600818040802de089e00b780f0802de03be00b780f1802de06e200b785b6802de0b7200b7819d802de067e00b781a1802de1a4e00b78696802de1b0a00b78691802de068e00b7873d802de1cba00b781c5802de088e00b780ed802de00da00b782ac802de002600b78054802de096a00b785b782582010300010040c1454010303350040c0ce40103033d0040c3c44010300150040c376c01030b3b0040c02dc0103047d0040c085c0103024b0040c073c010303470040c345c01030d190040c0504010303430040c0204017f033f005fc39a4017f0e4b005fc0dd4017f0205005fc01b4033900b7859d802de0a2a00b7819a802de067200b7819e802de1e2200b786ed802de16da00b7805b802fe092600bf80e8802fe1a2e00bf86be802fe1cba00bf873d802fe03fa00bf8103802fe00da022a805bc2cec016f0b35005bc1454016f0335005bc0ce4016f00b7005fc2d6c017f0d41005fc2dbc017f01a1005fc05dc017f0c89005fc0544017f00bf0071c037401c7006d0071c037c01c70d270071c300401c70e4b01b64037e16de00df86a08037e16b600df85b68037e188e00df873d8037e06da00df86978037e1c860dc8806ec2dbc01bb0d41006ec2d6c01bb0515006ec0cd401bb040f006ec0dd401bb0c47006ec0cfc01bb0d2f006ec390c1b9100bf805b802fe16de00bf86a0802fe16b600bf80a6802fe174600bf828a802fe066a00bf819c802fe01ba00bf805f8037e1a4e00df86008037e1c96036c805fc2e4c017f0b6d005fc311c017f0e7b005fc3c24017f00c9005fc0e7c017f01cd005fc0824017f020b005fc1234017f002d005fc05ac017f0093005fc03ac017f004d005fc02fc09ad00dd805b8037616de00dd86a080376029a00dd828a8037618a200dd806e8037e1a4e00df82078037e067e00df80ce8037e06760dd6806ec2e4c01bb0b6d006ec0e2401bb0c47006ec3c2401bb039f006ec05ac01bb00dd006fc12bc01bf01ff006fc080401bf0093006fc0bac01bf00eb02f74037618a200dd85d180376029600dd828a80376059600dd80ce803760b3200dd80e98037603aa00dd8241803760f1a033e805bc0534016f0515005bc0cd4016f0339005bc0cf4016f013f005bc00dc016f015f005bc349c016f0c3b005bc30fc016f0c05005bc300c016f0bdd005bc35f4016f033f005bc3d14016f038b005bc122c016f033b005bc0cdc016f0b15005bc375c016f04b5005bc02ac016f0073005bc01e4016f036d005bc103c016f0c01005bc0fe41869003785b6800de006e00b78064802de01a600b7803c802da01a704b50069c06dc01a703370069c39ec01a7033b0069c348c067d00c985b6803260a2a00c9819a80326067200c980648034e06da00d380fc8034e1a460e5c8064c311c01930b930064c2db401930f070064c10441cf500b78015802de174600b7828a802de066a00b7819c802de067a00b7801c802de1cf600b781b6802de039a00b786c2802de0e2200b780238127200730ba3001cc2ecc00730bbd001cc345c00730f45001cc38f400730fcb001cc011c1c19) (ReplayFast.packedGroup 3 0xe380138038e069e00e381ba8038e08b600e385cb8038e05fa00e381c58038e1e3a00e3868d8038e1a3200e387c78038e07ba00e3809d8038e1d7200e382d18038e081200e382d98038e05de00e380858038e1f3a00e3824c80ffa017f0075005fc01cc038900b780a6802de174600b7828a802de066a00b7805b802fe01d600bf85ad802fe1a8200bf8076802fe166a00bf859d802fe017e00e380718040e01e2010381ba8040e03f20103819f8040e1a5e0e4a8078c2d6c01e30ba30078c145401e303350078c0ce401e3048d0078c011c01e300a90078c1d8c01e300f10081c08340207036d0081c198402070b050104403c61a8200f185ad803c60a2a00f1819a803c6067200f1819e803c616b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3430075c0d1c01d70c3d0075c35c401d70b050075c05d401d701c30075c070401d702df01214038e167600e3859a8038e017e00e380a98038e029a00e385d18038e029600e3828a8038e066a00e3819c8038e067a00e3809f8038e067e00e381b68038e067600e3819b8038e162a00e386eb8038e096a00e387c38038e1eca00e3803f8038e00f2) (ReplayFast.packedGroup 0 0x75c2e5c01d7))))
def a15 : List (Nat × Nat) := [(27,0x15501fe0e407082a013c09803881b80a00300178074030011), (28,0x1974aa80d503700f806e030017808003a011), (64,0x55407f83c016206001780b003a018), (91,0xaa80fe07082c4130071037014007c02f0160074030011), (95,0x3f813c09801f80ec05e018), (100,0x3fc1c80e104c00e806c018), (105,0x8003fc1c809e04c00e803c018), (110,0x3fc1c20b604f826006c018), (111,0xc6a0ff072038413e03a), (113,0xcbc55407f02c415a09e04c014007e02f0160074030011), (117,0x65f07082f81780b7050027813007f03881b80a0030014807803a018), (118,0x1fc0e1056027c13007101800bc058018), (120,0x7f038417809f04c01c40dc03e01d00dc06002f0148074030011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4180208026e0c1e0e2a801cc020400730001001cc145400730335001cc0ce40073033d001cc3c4400730341001cc0d140073037d001cc005400730ddb001cc015400730039004dc3964013700bb004dc026c01c7047d0071c077c01c702190071c0dac01c7021d0071c37e401c700e30078c35f401e30d1f0078c347401e3045b0078c327401e301cf0078c344c01e3062705644026e00aa009b80a58026e0a2a009b819a8026e0272009b809f8026e16b6009b80768026e166a009b80858026e1dc2009b80918026e01e2009b80e58026e06ea009b819f8026e0686009b86978026e160a009b81a38026e1cfe009a8078c145401e3010f0078c03c402d7033f00b5c0cec06dd012385ad8048e166a012387708048e16a2012386148048e1aea012386218048e1b52012385ac8048e07f2012385e48048e07ee012382df8350a01e300550078c03c402470c5100ce402ee00aa00bb828a802ee066a00bb819c802ee067a00bb805b802ee03be00bb8125802ee01c600bb859a802ee028200bb80e7802ee16a2026c805bc2d6c01750039800a800e600aa00398040800e600020039828a800e6066a0039819c800e6067a00398788800e60682003981a2800e61bb60039805b800e600720123823e8048e043a012380dd8048e1a360123868f8048e193a0088801cc015400730163001cc00e402450163828a8058e066a0163819c8058e067a016380f48058e06e2016380d88058e0676016387b28058e067e016386c280222024700550091c04e40247013f0091c2cd40247010b0091c048c02c7034300b1c34bc02c70d2d00b1c358c02c70d8500b1c348c02c7034700b1c390c02c70c6b00b1c0e2c02c7048b00b1c141402c7045b00b1c0d3c02c70e2500b1c344c02c7008900b1c05d402c70ac900b1c039c02c701b500b1c2c1402c7034d00b1c050402c708c500b1c02ac02c70d9d00d74048e00aa0123828a8048e066a0123819c8048e067e0123819d8048e06ea0123819b8048e172e0123825a8048e1702012380098048e169a036c801cc015400730ba3001cc145400730335001cc0ce40073033d001cc04fc007300390091c043c0247033f0091c0cec024703370091c2c54024704b50091c3d940247012300b1c346c02c7023900b1c009c02c70047056b4048e07160123822d8048e069e012383a48048e004e01868087c0154021f03430087c34b4021f0d630087c3614021f03470087c3834021f00db0087c011c021f01090087c1da4021f014105824042607160109822d80426069e01098564804261eda0350801cc145400730335001cc0ce40073033d001cc04fc00730d23001cc00e40213033f0084c0cec162900b78040802de000200b7828a802de066a00b7819c802de067a00b78788802de002a00b786ed802de016e0109812580426005601ba805bc0154016f0515005bc04e4016f013f005bc2db4016f00b70084c113c021303710084c06c4021305250084c0cec02130af30084c0cfc0213034701a1402de16da00b7802a802de0a2a00b7819a802de067200b7819e802de1e2200b780a5802de1bb600b7809c802de027e00b7859a802de1ab600b7805b804260212010f80a08043e0216010f801b8043e01a6010f86ba8043e0192010f85b68043e067a010f807f8043e1cf6010f81b68043e0686010f86b18043e1b0a010f83b48043e068e010f80138365a02170b350085c30fc02170c010085c2cf402170bdd04f14042616da0109802a804260a2a0109819a804260672010985c7804261886010985b480426006e0109869380db201ff0039007fc05041a7d00b7802a802de0a2a00b7819a802de067200b7819e802de1e2200b785d1802de1bb600b78628802de002600b7825a802de036a00b7819b802de033a00b7819d802de089a00b7819f802de188600b781a1802de1a5a00b780a0802de068e00b783b4802de008e06708040c0004010305150040c0cd4010303390040c0cf401030f110040c0d04010303450040c005401030ddb0040c053401030081005bc02dc01ff0521007fc124c01ff01e1007fc085c01ff0225007fc345c01ff0d1b007fc347c01ff0d19007fc2cec01ff0c99007fc074401ff0089007fc06f401ff0b5b007fc39a401ff0e4b007fc07f401ff0207007fc01ec045500b780a6802de0a2a00b7819a802de067200b7819e802de068200b781a2802de016e00ff823e803fe03be00ff810e803fe1a2e00ff868d803fe1a3e00ff868c803fe167600ff864e803fe039e00ff8044803fe037600ff8617803fe01c600ff80a9803fe00f600ff803a803fe03f600ff8102803fe172e00ff8734803fe05fa00ff87a3803fe028200ff807f8042601fa0109800880426021e010982da804260246001e8071c086401c705b90071c145401c703350071c0ce401c7033d0071c11f401c70d190071c347401c70d1b0071c345c01c703410071c0d1401c7037d0071c0dac01c700ab0071c050401c70e690071c392c01c701fb0071c0674040900b780a6802de0a2a00b7819a802de016e00e380a98038e01c6010985ad804261a820109807680426166a010980758042602060109803d80426020e01098697804261cd201098725807e2020f0c890083c3504020f0b5b0083c0ce4020f033f0083c0db4020f03750083c392c020f0b970083c0bf4020f0ddf077d4040e0a2a0103819a8040e06720103819e8040e069e010381068040e08b6010387258040e07160d188075c145401d703350075c0ce401d7033d0075c01d401d7006d0075c0d3c01d702030075c116c01d70e690075c0e2c1a3100e3805b8038e01c600eb80f4803ae00fe01b08071c02dc01c700bf0071c054c01c7014d0071c2cd401c700e30075c0d0c01d70d270075c34bc01d70d2d0075c348c01d703470075c390c01d70c6b0075c0e2c01d7048b0075c116c01d7034f0075c01fc01d7007b0075c06dc01d70c1f0075c06d401d700eb0081c050402070f870081c028402070d9f0081c27bc0207034d0081c19741591) (ReplayFast.packedGroup 4 0x3b0225000ec124c003b0ba3000ec1454003b0335000ec0ce4003b033d000ec1484003b01bd000ec376c003b0f11000ec0d04003b0345000ec347c003b0d35000ec28f4003b0239000ec0144003b01d1000ec3f6c003b0d1b000ec35f4003b062b000ec087c003b014b000ec317c003b0591000ec0f14003b009b000ec189c003b0223000ec3b9c003b00cb000ec32e4003b0325000ec37b4003b00b5000ec00740117008b005dc106c01770c1706fe4026e0a2a009b819a8026e0672009b819e8026e0682009b81a28026e0c56009b85d18026e0926009b868f8026e0a42009b869a8026e1a36009b810f8026e0b22009b80258026e044a009b86ed8026e1e22009b851e8026e0472009b80288026e03a2009b817d8026e16a2009b87ed8026e1baa009b868e8026e1afa009b868b8026e0712009b83168026e0bca009b81108026e0d3e009b80588026e10b6009b81928026e0b5e009b818c8026e082a009b81ae8026e0262009b81738026e07ce009b86e38026e006606ae8022c2d44008b04930022c35f4008b0da90022c310c008b017507734010618520041828a80106066a0041819c80106067a004181a080106068a00418249801061a3e00418290801061a6a0041868c801061a360041868b801060c560041810f8010602960041833a8010616e2004185b4801060442004180fe80106040e0041816b801060b220041816d8010605960041800d8010600d20041803280106008a))
def a16 : List (Nat × Nat) := [(14,0x2aa03f81e00bf05802b413c09803800f806e02f0100074030011), (28,0x55407801c40c003e01780b003a018), (32,0x57e07f83c01c20b005682a413007001f00c405e02000f807403000e), (34,0x32e85f81fc0f007082c015a0a905001c00dc03e), (64,0x2aa03c016206001780b003a018), (91,0x7f838416009f), (117,0xfe06a028013e09801f80ec05e018), (127,0x32e95502000e106a81b807c03701800bc03a011), (129,0x7f035014009f04c01f8074018), (131,0x32f17e41c20be05e027c074036), (132,0x6b10bf03f81f00d403881900a803e), (133,0xe505802b4138090), (135,0x32f95501fc0e106a01c40dc03e01b80bc03a011), (145,0x1c80e106a02c015c0ad054827c138098), (177,0x55407f02b013c098037014006002f0160074030011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6782238019e08b6006781658019e0146006780a08019e0ed20067806a8019e00ce00a5847680296021200a581fa80296069a00a586b28029608b200a5865c8029602de0e788051c12d4014703370051c0cec0147033f0051c0d0c014703470051c0e2c0147045b0051c34bc01470e7f0051c2c14014701c30051c17ec0147019100e04026e027e009b809c8026e0216009b859a8026e066a009b803f8026e0102009b819f8026e0686009b803a80d1a010303730040c0dd401030b970040c2e641701007f819a801fe0672007f819e801fe1eca007f8015801fe17ca007f803f802061a360081811c80206004e0081851e802061fae008181a78116a00ff002b003fc2f9400ff0b35003fc0cd400ff0339003fc0cf400ff038b003fc01d400ff045b003fc0cfc00ff034f003fc0cec00ff0373003fc1d2400ff0c39003fc3ebc00ff0029003fc009c00ff064d003fc3f8c00ff0fd9003fc329400ff0a31003fc0af400ff0135003fc0dbc00ff041901ac401b60072006d828a801b6066a006d819c801b6067a006d809f801b61d5e006d8691801b61766006d85de801b61a2e006d8128801b6067e006d87a2801b60716006d8208801b60676006d864d801b608b6006d819b801b6162a006d81a7801b6096a006d83a4801b6004e0fca801cc14540073014d001cc3854007300390036c0cfc00db0b390036c0d0c00db0d230036c06c400db007501a3401460a2a005185c98014600a2006d8036801fe03b2007f81b8801fe16e6007f819d801fe067e007f8693801fe1a5e007f8691801fe1db2007f87218096200db0b6d0036c145400db03350036c04e400db013f0036c2cd400db010b0036c356c00db00790036c01b400ff01eb003fc0dd400ff0e41003fc34bc067d006d809f801b60272006d828a801b6066a006d803d801b60916006d81c5801b60056006d85b6801b6166a006d86ad801b60216006d802a801b61cf6006d82df801b60672006d819e801b61bb6006d8036801fe00ae007f803f80206067e00818223802061a5e00818696802061ac6008186c28020607f2008180188020606ce008186cb80206039200818034802060cea0081878c802061b42008181fb802060116035e803fc0cd400ff033b003fc0dcc00ff036f003fc2d440109007b819c801ee067a007b81a3801ee1a32007b81a1801ee0062007b819f80dca00f301b3003cc12d400f30e41003cc0cdc00f30d2f003cc0cfc0675006d8245801b60716006d85b6801b61cf6006d819c801b617ca006d8015801b600ea006d819f801b606da006d81b9801b600da007985b98258200eb002b003ac358c00eb0cf10425401b60146006d8052801b61ad60de2802ac3abc00ab0d23002ac00c400ab033f01b9401461726005185b68014602e60051828a80146029a0051870a80146067e005181a1801461a4e00518696801461a46005181a380146188e0051873d801461cba005181c5801460916005182238014608b60051816d801460072005185ce801461672005187ac8014616aa0051865d801461d6a005182cb801460bf6005180e38014614a2005183948076a00730515001cc38540073033f001cc0d0c00730347001cc348c00730d63001cc05340073013f001cc1124007301b3001cc2c5400730cf1042540076002a001d8000800760a2a001d819a800760672001d819e800761bb6001d81c4800760c5a001d8788800760102001d800e800e602a60039801c801460926005180f080146042e005186be80146166a005185c080146172e005180fe8014600f60051803c8014600da0051825d8014601be01bc801cc2e8c00730515001cc0cd400730339001cc0cf400730341001cc0d140073037d001cc0154007300390028c11f400a302190028c0dac00a30d170028c16e400a3045b0028c014400eb0073003ac050400eb024b003ac08e400eb021d003ac028400eb007b003ac01d400ff001f003fc097c00ff01fb003fc081400ff0a4701a6401ce0a2a0073819a801ce06720073819e801ce08fa0073868c801ce1a2e00738734801ce1c96007380fd801ce00da02048028c11f400a303470028c0d0c00a3033f0028c0cec00a305150028c0cd400a303390028c0cf400a3013f0028c06ec00a30b150028c01fc00a3024b010e400e600aa003980a9800e60a2a0039819a800e606720039819e800e600720051872c80146016e005185ad8014601da005180758014602060051859a8014600f6005187708014603f200518083801461a5e0e4a801cc015400730153001cc00e400a301630028c2cd400a30b810028c2e5c00a300410028c06d400a3007f01014010600f60041803c8071200730055001cc054c00730515001cc0cd400730339001cc0cf400730b6d001cc2e3c00730141001cc00e4008303710020c06c4008300790020c01cc00830af30020c35f401910039802a800e602720039809f800e6021600398614800da003b0081000ec0004003b0515000ec0cd4003b0339000ec0cf4003b0f11000ec052c003b0015000ec376c003b013f000ec00e4003b0493000ec0784003b0217000ec345c003b0d7d000ec3464003b001d0020c2d6c008301230020c39a400830e4b0020c0744008301fd0020c08ac040d001d82ef800760926001d81a3800760686001d819f800760676001d819b800760a1a001d81b48007603c2001d859a800760a2a001d819a800760672001d819e800761a32001d86ea800761a3e001d81a080076068a001d8315800760a42001d8788800761746001d86ed800760272001d809f80076037a001d858a800761a6a001d851e800761fb6001d811c8007600a2001d80e8800761852001d817d800760082001d811280076008a001d85c580076003a009b80fe8026e169a009b81038026e05b6009b86c78026e0036009b80148026e00d2009b832b8026e06ba009b80458026e0446009b80628026e10ce009b81938026e042a009b80a3811da011702fb0045c2cd4011701210045c30c4011709e30045c2d0409e1) (ReplayFast.packedGroup 3 0x9b819a8026e0672009b819f8026e0676009b81b98026e0102009b81b78026e1872009b87d78026e16a2009b817d8026e1bba009b816d8026e0596009b800d8026e093e009b80348026e00ca009b80a38026e188a009b81c18026e0a9e009b87218026e0bee009b85dc8026e1bd60c788036c0cd400db0eaf0036c348c00db0bb50036c2ec400db02510036c0cfc00db033b0036c0dcc00db036f0036c379c00db05bf078c4019e027e0067809c8019e0072006780858019e0a2a006780368019e0136006780d98019e096a006780e28019e066e0067819d8019e067e006781a18019e1a5e006786968019e1ac6006786c28019e068e0067871f8019e1bce0067864d8019e0716006787128019e0896))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf650052c026c014b03430052c34bc014b0d2d0052c358c014b0d850052c0d1c014b0e430052c0e2c014b04ad0052c116c014b00d70052c0d3c014b01090052c23b4014b0bcb0052c2f24014b034d0052c0c8c014b09750052c2ee4014b05330052c1244014b0a4b0052c0724014b0b47063c4026e027e009b80858026e00da009b86358026e166a) (ReplayFast.packedGroup 1 0x14b05150052c04fc014b01390052c042c014b006d0052c31ac014b0b350052c0cd4014b03390052c0cf4014b0be50052c00ac014b))))
def a17 : List (Nat × Nat) := [(14,0x15501e006001780b003a018), (28,0xaa80b104f026007c02e0160074030011), (32,0x3f813c09801f80dc05e018), (40,0xaa80ff078038413c09803881b807c02e0160074030011), (42,0x2fc83fc1aa0b0056827012002e), (51,0x2aa03f81c20ad04f02600e206e02800f806002e0160074030011), (54,0x17441c80d505802b405c028), (57,0x70028013e09803000fc05e018), (58,0x6b132f95501a803e018007c03a011), (60,0x7f839015a09e04c00b803c018), (61,0x35817e41fe0b0056827012002e), (63,0x1744aa80fe072035015a06e02800f806e030017007c03a011), (64,0x18d8bf20e105e02c006c02e), (69,0x10007e83ac1600ad0548270120084), (77,0xcbc5d107082c015a09002f00f805c028010007c03a00e), (81,0x1c80e106a028013c09803f81c40dc03e00f007403000e), (82,0x15501fc0e105802b413007103700f805c02800f8074030011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd17000ac38f4002b00a9000ac3ea40925000785c68001e1e06000785b68001e1726000786238001e1f820007876181cfa0003013f0000c0054000301390000c0004000f05150003c0cd4000f03390003c0cf4000f001d0003c001c004301530010c0084005300550014c00a400af0e59002bc2d6c00af00b7002bc015c00b701d9002dc07a400b70ec1002dc3f7400b70cd1002dc077400b7007100ed4015e02a6005785ad8015e171e005785e48015e170a005780ba8015e016e0057828a8015e066a0057819c8015e067a005786ed8015e02720057859a8015e0216005786148015e1dc2005785c08015e0072005780a88015e03e2005780e48015e08aa005780f98015e03ee005780fa8015e046e0057802b8016e0126005b80588016e05d605ee802ac145400ab0335002ac0ce400ab033d002ac11f400ab01ef002ac3e5403bd002980a9800a60a2a002980148015603b2005581b8801561d820055819d80156067e00558693801561a460055871f8015618d60055872180962005301530014c1454005303350014c2cd40053010b0014c2e0400530b970014c00a400ab0039002ac06cc00ab0455002ac01f403ed003980a9800e61d820cbc8014c054c00530b350014c2e0400530b970014c042c005305150014c0cd400530b6d0014c01e4005300550014c3c1400530029001cc34bc00730db5001cc11540073006f00f6400a606720029819f800a606da0029803780202004300070010c054c0043001d0010c0054004300010010c1454004303350010c0ce40043033d0010c376c004301390010c04fc0043014d0010c38540043033f0010c0d0c00430d270010c34bc00430d2d0010c348c004303470010c0e2c0043048b0010c124c0043047d0010c116c00430c610010c390c00430c6b0010c00e4004300210014c113c005301d90014c06c4005305250014c30dc00530b550014c1da4005301c70014c0284005309610014c27bc0053034f0014c05d400530ac90014c039c0053007d0014c0d34005308c500ed400860a2a0021870a80086067e0021869180086007200218635800861a4e00218697800861c86002181a180086068e002181c5800861a5a002182458008618c20021822d80086029a002180a980086027e0021859c80086167600218224800860366002181b780086162a002183b4800860142002184b08008613de002181a7800861592002180738008600fa0021803b80086069a002180f5800860cba01ec8003c0074000f00010003c1454000f03350003c0ce4000f033d0003c0d04000f03450003c0054000f0ddb0003c0e24000f062d0003c04e4000f013f0003c177c000f00210003c1484000f04930003c0784000f02170003c07c4000f021f0003c1794000f03470003c345c000f0d7d0003c346c000f0d1f0003c3474000f0d190003c2ce4000f007b0003c30dc000f05b90003c0d3c000f03430003c30e4000f0c9b0003c3264000f0e3f0003c3a84000f0d690003c0cfc000f0fe10003c07f4000f02cb0003c0cec000f01bd0003c01fc000f03370003c2c54000f0d8f0003c28f4000f050d0003c026c000f005d0003c0da4000f00070014c126c14990021800e8008600020021828a80086066a0021819c80086067a002181a080086068a0021800a800861bb60021809c80086027e00218010800a608fa002980f7800a603be002981a3800a61a2e002986be800a61a3e0029868e800a61a3200298720800a6186e0029859c800a606860029861c800a61c8a0029871f800a61b560029810e800a61d4200298795800a603f60029864e800a60376002981d0800a600fe002980cc800a61886005a8010c0074004300150010c0004004305150010c0cd4004303390010c0cf400430ddb0010c00a400430e590010c2d6c00430e610010c00e4004300210030c076400c303710030c0cec00c3033f0030c349c00c30d2f0030c30e41c990021819a8008606720021819e80086016e0021811b8008616b60021809c80086027e0021859a800860216002187708008600a2002181a1800861a5e0021858280086068e00218725800861cfe002180108018616be0cbc8028c2cd400a300b70028c2d6c00a303350028c0ce400a3033d0028c0cfc00a303730028c062c00a300810028c2d7c00a306b30028c3c9400a30bcb0028c3e5400a30b8f0028c04f400a3036d0028c0e2c00a301750028c2e1400a30e23022d400e616b6003980a6800e61c2a0039819f800e6068600398693800e61a5e00398582800e6068e00398725800e61cfe003981c5800e6091600398223800e608b6003981a8800e60bf6003981a6800e613a600398060800e601a2094e8014c1454005303350014c0ce40053033d0014c04e40053013f0014c00e4005300290028c2fdc00a30bfb0028c08dc00a30d910028c0cfc00a3033b0028c0dcc00a303710028c00c400a3007b0028c3954091d0029801c800a60a2a0029819a800a606720029819e800a61bb60029809c800a6027e00298028800a600ce00298227800a603b2002980f4800a606e2002980d8800a60a4a002985f1800a60676002985f2800a6067e002981a1800a61a4e00298697800a61a5a002986b1800a61b0a00298691800a6068e0029861c800a61c7e0029861b800a61eb6002981c5800a6095a002980ed800a603ba0029822d800a60052006180348018601ae0061816d801861326006181658018600360061805e801860212006180ba8018600c200a585ea80296064600a5842a8029602de00a5863a8176a00cf00390033c145400cf01390033c04fc00cf0b350033c042c00cf00670052c015c014b006d0052c31ac014b00a5005ac06cc016b04b5005ac0714016b01af005ac30e4016b0337005ac30a4016b0ddd005ac0cec016b0b99005ac16fc016b0447005ac0cfc016b0343005ac34bc016b0d63005ac0d1c016b03f9005ac390c016b0c37005ac26c4016b0e25005ac350c016b01c3005ac05a4016b03f7005ac039c016b04e3005ac283c0371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1585bc80056029a001580a580056029200158757800561a46001585db80056176a001585d980056177a001585d880056058e001582a3800561a7e001581d18005601ee001580ba8005617b20015829e80056004200158014800560a2e001581de80056066a00158082800560672001586e980056186a001581b680056029e0015801d8005200530bb10014c2ef400530bb30014c2ed400530bb70014c2eac00530eaf0014c0c1c0053014d0014c2e1c00530b530014c313c005300f30014c2e2400530d4d0014c2e5400530dd30014c30d40053014f0014c1004005300150014c051c0771002185f38008619a6002186bf80086178a0f2c800ac2ef4002b0bb3000ac052c002b05e9000ac0f3c002b) (ReplayFast.packedGroup 2 0xaf0be7002bc0e2c00af0f37002bc116c00af00db015d40156067e005585f3801561e7a00558014801561f36005581e780156087a0055801d8015606720055876f80db200530f3d0014c036c005300a90014c0aec1f610015800380056199a0015879e80056171a))))
def a18 : List (Nat × Nat) := [(0,0xaa80f003000b003a018), (3,0x1fe0e40708278132010), (10,0xaa80f007203841aa0b104f027013203e01e00bc05a010), (16,0x55406a827805e00f), (20,0x197425e0fe07e03e01e008404000c005e01f), (28,0x7202bc15a03f), (40,0x1978ba20e407083501600ad04f81b805c02c), (42,0xcbc65d2aa03f81f80f8078035017c0a8042020007c03601800bc05a01f), (43,0x6b12aa03f81f80f804202000dc03e01780b405201f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8166801fe009a007f809a801fe1786007f8004801fe1a76007f81c3801fe0262007f801780fa200e30be70038c2d4c00e3033d0038c0ce400e3043d0038c0b2400e30c4f0038c31ac00e303b10038c2e1c00e3014b0038c0f0400e30f3d0038c2e3400e30b790038c053400e3013f0038c177c00e304710038c314400e30071003fc0f0c00ff03a5003fc309400ff03ad003fc0c4400ff0115003fc10ac00ff0b4d003fc0c3c00ff0ec7003fc137c00ff0bc7003fc127400ff02d5003fc0ca400ff004d003fc013c00ff0ef3003fc04bc00ff0567003fc33b400ff065b02ff401c6169600718628801c6189e007185a9801c6029a007180a5801c60292007180ba801c617a600718038801fe05fa007f83fb801fe178e007f8214801fe0bf20112803ec005400fb0d27003ec0cfc00fb033b003ec0cdc00fb0e75003ec057c00fb0b8d003ec053400fb014b003ec0b7400fb0149003ec015c00fb007d003fc145c00ff04b9003fc0cd400ff0339003fc0cf400ff036d003fc35f400ff09c1003fc006c00ff038b003fc124c00ff091f003fc01ac00ff045b003fc1a7400ff067d003fc34cc0bf5007d818b801f60292007d80a5801f600ae007d8203801f616da007d8602801f618d6007d873a801f61802007d861f801f61a02007d80af801f6062a007d85c6801f6029a007d809f801f6170e007d81d8801f616a6007d8627801f612a6007d8739801f6022a007d81d6801f60626007d8187801f60622007d803c801f6067a007d821d801f60672007d819a801f6087a007d8288801f60592007d85f3801f600f6007d8269801f602ce007d829c8359a00f70135003dc2f0c00f70009003dc0ee406b100798693801e6067e0079819d801e6187e0079861d801e602be007986be801e61e8a007981c5801e60926007987aa801e608b600798054801e60bf6069c802bc2db400af0b69061240056029a001580a58005605ba001580a480056027e00158003800561e7a0015866680056002a0057802b801e60a2e007981de801e6066a007980a2801e606720079819e801e600f2007b8096801ee1922007b8649801ee1a32007b872a801ee19a6007b876a801ee0716007b8245801ee0926007b8230801ee01b60108803cc0ce400f3033d003cc31ac00f30007003cc333400f30f3d003cc2e3400f3014d003cc39fc00f3073f003cc05d400f30bd3003cc01bc00f3033f003cc0cec00f30ae1003cc2f9c00f30029003cc3bfc00f303cf003cc3b7c00f3003b01b64015e027e0057816e8015e002a005786358015e000e005786668015e1e7a005785c68015e16f2005780a68015e0296005780a48015e0762005785a98015e07ee005786a68015e00ae00798096801e6191600798649801e6180e00798761801e6190a00798669801e6186a0079809d801e600d20079819e801e60a06007982f4801e609d20079821d801e6067200798025801e6009a00798027801e600d600798166801e6059e0079819a801e6087a0079832d801e60a22007981c2801e6003600798017801e6064e007981ef801e60aee00798211801e60c22007985f1801e6146e02a48034c34bc00d3033f0034c0cec00d30c930034c324400d3012d0034c346400d30e550034c3b5400d304930034c3d5400d300db00844015e16a60057809f8015e05ba0057800a8015e18d6005781d88015e170e005780038015e199a0057879e8015e171a005780a68015e0e7e005786278015e02ea005785e98015e00de0057803c8015e00d2005785f38015e00ae007b803d801f6087a007d819c801f6067a007d801483bfa00f70c5f003dc2f9c00f70f3d003dc052c00f702c9003dc127400f702d5003dc013400f7004f003dc017c00f70029003dc130400f7065b003dc39c40be9007980a6801e6000e0079879e801e6027e0079816e801e6002a00798635801e6171a0079839f801e602ea00798037801e6067e0079819d801e617a6007985ec801e6199a007981d8801e607ee007985a9801e6170e007980a5801e6029200798030801e600e200798288801e615c20079819a801e60672007981ba801e6067a00798241801e600ee007987cd801e601b600798054801e61dce007987cc83ec200ef02d5003bc2fcc00ef08190669401c600e20077821c801de00aa033c8038c2f9c00e30f3d0038c00b400e303390038c0cf400e30029077f400b617ce002d8628800b6189e002d82ef800b6066a002d821e800b60a1e002d8016801c605920071824e801c605aa00718199801c6009a00718027801c600be00718260801c619da0071832d801c6026200718526801c606b2007181d3801c6029e0071817b801c605ea01128037c0d0c00df0d2d0037c361400df03470037c334c00df038b0037c122c00df04930037c118400df00a90450401a60a220069819a801a606720069819e801a602ea0069879e801a6029a0069819f801a606da0069819d801a615c200698033801a6092600698773801a61a360069806d83e5a00cf03410033c0d1400cf037d0033c11ac00cf01750033c2e1c00cf005d0033c016c00cf045b0033c3ec400cf038b0033c038400cf0d1f0033c34741fa10057879e8015e17ce0057802b8019e087a0067819c8019e067a006780148019e00aa006781e78019e1b0a0067801f8019e0bc60d90802bc2f9c00af0c4f002bc3cf400af014b002bc0b7400af0149002bc04fc00af02c9002bc015c00cf03470033c0d0c00cf00550033c140c00cf05e90033c13a400cf043b0033c013400cf004f0033c0b3400cf05710033c125400cf04bf0033c04d400cf03870033c34ec00cf002f0033c04c407d10061862f80186189e006186a68018618d6006181d880186170e006185c68018616f20061817e80186186a006183b0801860ff2006180308019e06420067829b8019e0b660067869d8019e01f205a28030c314400c30c7d0030c126400c3031f02014017606a2005d81a680176013a0a5a802dc05d400b70b87002dc157c00b70d53002dc027414b5) (ReplayFast.packedGroup 3 0x71802781222002b014d000ac005400e3015f0038c349c00e30c3b0038c30fc00e30c050038c39d400e3033f0038c0cec00e303370038c01f400e30f3d0038c01c400ff0517003fc12e400ff0335003fc2f9c00ff0339003fc0cf400ff0d7d003fc381c00ff0f45003fc0e2c00ff048b003fc124c00ff0461003fc036c02110071803e801c61e7a0071800a801c6180a00718635801c61cea00718600801c6187e0071861d801c61a4e0071818b801c6062a007180a6801c602960071816e801c602920071809f801c6170e007181d8801c616a600718627801c600f20071819e801c606720071819a801c6087a00718288801c60592007185f3801c600e2007f821d801fe0bd2007f8281801fe0ae2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x345003ec334c00fb037d003ec156c00fb0f27003ec0dac00fb05b9003ec02a400fb0d570290401c616f60071879d801c608fa007182ef801c61a0e007185da801c61766007185de801c6176200718133801c6058e00718010801c61a2e007182ad801c61c3a0071875e801c61c7200718164801c61a660071861a801c60d0200718632801c60876) (ReplayFast.packedGroup 0 0x3ec3cec00fb047d003ec0d0400fb0d1d003ec346c00fb))))
def a19 : List (Nat × Nat) := [(10,0x2aa03c01c20b104f026407c02f0168074030010), (22,0x17e0aa80d005f02f01760b6054028012208403700f806e03001780b403e01d), (43,0x7f8384176099), (45,0xe7e10107f03e01c20a004882380fc07101e00c005a029), (46,0x76b07e03e01a00a0048823810007101e00c005a029), (48,0x7f03d01c80e106a02f81780bb05b82b81580a804e0264122084), (51,0x65d08083f81f80f8078038414009104701c407c03c01d80c005a029), (52,0x32e83f81f00f006a02b015009e04280f806002f), (55,0xcbe554078039010006e01f00c005e02d), (56,0x55407f83c01c00d5052027813209103000f805e02d), (59,0x32e95501fc08003700f806e03001780a404c00f), (60,0x19741f80f807803941580a804f00f806002f), (61,0x55406502a813408e04200b403a00d), (62,0xcba554078038010006001f00c005e02d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1088011c0cf400470d410011c2d94004704710011c2dbc00470b6d0011c037c00470c470011c015c00470d770011c37a400470e5f0011c00ec004702cb0011c04b400470e550011c05bc004705050011c018c00470cd30011c01ac0aad001b85b28006e1a82001b80cd8006e1cc2001b85bc8006e170e001b85b18006e0762001b84d28006e1ebe001b876d8006e179a001b85e98006e0b7e001b87de8006e0e7e001b81e18006e074a001b86e88006e075a001b81898006e01f60ef8800ac0534002b0001000ac00540037047d000dc3cec0037001b0011c057c00470c3b0011c340400470c3f0011c35f400470e1d0011c0df40047055b0011c38e40047033d0011c0dac004705b90011c334c004703390011c1184004703350011c013c004705170011c2d4c0047043d0011c0b240047064f0011c196c00470fc30011c0e1c004700950011c000c0047002f03064006e08fa001b81a38006e0686001b819f8006e0676001b819b8006e16f2001b80a68006e0296001b80a48006e027e001b80388006e00360023828b8008e077a0023825c8008e034e002380d68008e066a0023819c8008e067a0023868b8008e1a320023803e8008e1bf2002380ba8008e01d2002385ea8008e0356002381918008e0bfa002385dc8008e0e26002383398008e18ea002381e28008e0252002382a183a9a00370f3b000dc05340037014b000dc0b7400370149000dc04fc00370b53000dc35340037007f000dc360c0037009b000dc0cf400370339000dc0cd40037043d000dc1444003702c9000dc2f9c00370f67000dc02840037004d000dc013c0037065b000dc008c00370613000dc13a40037043b000dc17a400370bc3000dc006c009302cd0024c0e1c009306090024c00bc00930e7101f44008e1e760023819c8008e087a0023819a8008e0a22002385f38008e0142002380278008e00920023809f8008e05ba002380a48008e1a9a0023803f8008e16f6002380528008e02da002380588008e004600b58681802d6178600b585f4802d619d200b581be802d6084a00b580b2802d606d600b580ae802d608b600b58290802d6013a0d148058c2d2c01630b790058c301c016306190058c317401630c350058c2d340163012505be40296067200a5821e8029617ce00a5805080296009e00a5802680296059200a585bd8029616f200a587f280296004600a5868180296181a00a5825f8029606fa00a5801f8029606d600a5829380296072e00a582b58180a004703390011c10f4004702c90011c2f9c004700a10011c013c0047065b0011c012c004705df0011c0cd40047050f0011c0ccc004703590011c029400470b4d0011c10e400470f830011c183c0047002301ef40296189e00a5870b80296169600a5819c8029616f600a585bc80296029600a5809f802960e2a00a585dc8029601de00a581d38029605ee00a5817a802961f3a00a58016810e201430f970050c0f3c01430d930050c340c01430c0d0050c00fc0a4d009b809f8026e05ba009b879d8026e0292009b86a68026e00fe009b85bd8026e08fa009b85bc8026e0682009b868e8026e1a36009b803e8026e1bf2009b81a28026e19a6009b80ba8026e17aa009b81be8026e1e4e009b862a8026e06d6009b80258026e009e009b822d8026e0a42009b80498026e1592009b81148026e0646009b804d8028604c600a185a68028604ca00a1801d80286154a00a1800d8028606c200a183c38028602de0c74804dc0d0401370345004dc11f401370d1b004dc347c01370d19004dc1f3c01370b11004dc008c1c5d007f85bd801fe08fa007f85bc801fe0296007f80a4801fe1d5e007f85db801fe176a007f85d9801fe177a007f85d8801fe04ce007f8163801fe0042007f868b801fe0902007f81d1801fe1c72007f8164801fe1f2e007f861a801fe0bd2007f8197801fe0262007f8026801fe059a007f801780fa200e3047d0038c0d1c00e303430038c0cfc00e3033b0038c0cdc00e30f3b0038c053400e3014b0038c0b7400e301490038c01c400ff0517003fc12e400ff0335003fc2f9c00ff0339003fc0cf400ff0d17003fc347400ff007d003fc3c9c00ff0175003fc01ac00ff0e5d003fc39ec00ff067d003fc006c033d007180a6801c602960071816e801c602920071809f801c616a6007186a6801c600e2007f8625801fe00fe009b85b38026e1b02009b873d8026e012e009b819e8026e09d2009b821d8026e1de2009b821c8026e00d6009b81658175a012f0f3b004bc11f4012f02dd004bc0d04012f0d1d004bc346c012f0345004bc334c012f037d004bc3c9c012f036b004bc013c012f006b004bc1484012f0093004bc0994012f0263004bc199c012f001b01144024e1a36009386698024e0592009383278024e0cb6009386558024e070e0093804a8024e0006009380178183200ff0149003fc353400ff0071003fc2dec00ff0f3b003fc2de400ff014b003fc0b7400ff013f003fc3f9400ff0e17003fc313c00ff007f0049c024c012f033d004bc10ec012f0339004bc0cd4012f043d004bc1444012f02c9004bc2f9c012f04d3004bc140c012f05e9004bc04d4012f0bc3004bc0024012f004d004bc0b34012f0d3b004bc0e1c012f0131004bc00bc07d1009385bd8024e16f2009387f28024e189e0093870b8024e1896009386238024e1e760093823e8024e06820093868e8024e1a360093803e8024e068a009386698024e02ea009381be8024e0ab6009387938024e06d6009382dc8024e0152009381cb8024e08b6009382908024e06ce009383018024e0bf6009386908024e012e009386e78024e1902009381b08024e06be009386e58024e0a92009380938024e178e009382da8024e061a03b2803fc313c00ff0149003fc353400ff0071003fc385c00ff0b7b003fc311c00ff0f3b003fc2de400ff014b003fc04fc00ff0b4b003fc2da400ff0e7b003fc05d400ff007d003fc0cf400ff0339003fc0cd400ff0511003fc1c5400ff07e9003fc00b40871) (ReplayFast.packedGroup 3 0xb790038c341c00e30bb70038c2ed400e30bb30038c2ef400e302670038c3bdc00e304b10038c0df400e3055b0038c0e8c00e30ebd0038c38e400e3013b0038c0dac00e305b90038c04c400e30cd303414008e16ca002380a68008e0166002386a08008e03360023800d8008e0a2e002381c98008e066a0023819c8008e067a002387888008e0046007180af801c618760071861f801c61802007186be801c61c0e007187a2801c611a200718249801c61c1a007185b7801c601b601088011c0cf400470f110011c3504004700b30011c0534004700230038c012400e308d10038c2f4c109d0049878880126025a004986488012619260049868c801261caa00498706801261daa004982498012601b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b803e8026e1a32009b868e8026e1a36009b81a28026e02ea009b86bb8026e1c96009b87328026e19a6009b81be8026e179a009b86fc8026e1e4e009b81b58026e009e009b80358026e08b6009b82908026e0126009b85648026e04c6009b81328026e1b82009b81918026e19ae009b801d8026e0596009b863a8026e02de00628038c11f400e3) (ReplayFast.packedGroup 1 0x26e029a009b85b28026e1e76009b85b18026e1d1e009b80388026e16a6009b823e8026e16f2009b816e8026e0682))))
def a20 : List (Nat × Nat) := [(10,0x15501e00b104f02640c003e0178074030010), (13,0x1c20b104f8270132091), (17,0x2aa03c01c20b104f827013203e01e00bc05a010), (36,0x1974aa80fe07c03c01a808501f00dc06002f), (56,0x2aa03801aa0b6050026412206e03000f806002f), (63,0x15501c00d5052027813809904881b80c003e01e00c005e02d), (73,0x3581974aa812c03881b807c03001780b405201d), (75,0xcba55407803801740b605402780c003e01800bc05a01d), (77,0xcba55407803901c00b104f826412206001f00bc05a01d), (80,0x155025c0e0037018007c03001780b405200e), (88,0x3e41760a40500278132085)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3806a80aea01b300db006cc02a401b30ee7006cc3ec401b303d1006cc027406990095817e8025618a2009585d1802561c16009581f680256028e009580a1802560932009586ec816d2005f0b8d0017c052c005f01490017c04e4005f03bd0017c2d44005f0ba30017c0534005f0bb70017c2ed4005f0bb30017c2ef4005f0bb10017c3504005f02c70017c34fc005f03a30017c3b4c005f00230017c2db4005f01310017c0414005f04f50017c3cf4005f0c350017c011c0a05001580a68005600020015800a800be0a2a002f819a800be0672002f819e800be1e22002f80178025608fa0095810b8025603020095868e802561a36009585a98025619a6009580e7802561e4e009580278024a005f00150017c1454005f03350017c0ce4005f033d0017c3c44005f014d0017c0004005f002f004ac060c012b0185004ac12dc012b05b9004ac0cdc012b033b004ac0cfc012b0343004ac349c012b0d2d004ac358c012b0d85004ac348c012b006f004ac0d1c012b0cd3004ac0e2c012b0461004ac012c012b004d004ac0504012b0d99004ac33c40959004d81a180136068e004d81c58013608b6004d8691801361a5e004d869380136160a004d873f817ea005f00150017c1454005f03350017c0ce4005f033d0017c0534005f00010017c04fc005f0b830017c2e1c005f0b530017c000c005f00090017c06a4005f0e590017c3984005f0b630017c3c8c005f0bb90017c33fc005f0d490017c16d4005f05450017c0bbc005f039106e24000e0a2a0003819a8000e06720003819e8000e1e22000380a48000e02be000386938000e18760003861f8000e1afa0003819f8000e1e8a000381c58000e0916000382498000e0676000386698000e0b9a000382948000e06de000380278000e0cb6000383278000e070e000381078000e005e0003804a8000e0006060c8004c1454001303350004c0ce40013033d0004c2e0c001300230004c2e1c0013013f0004c0024009b00c50026c013401b30c49006cc035c001d004d828a80136066a004d819c80136067a004d8788801360296004d80a480136026e004d8627801360182004d8697801361a32004d802680366009e00d9819f8036606da00d98249803660c4200d9855283f2201af0b83006bc2e1c01af0d6f006bc39cc01af0c47006bc31ac01af0f0b006bc171c01af0bad006bc0c24178d00c5828a80316066a00c5819c80316067a00c580118031618d600c5878880316029600c580a480316019600c580078031605da00c58096803161a5e00c5864880316192600c58034803161a3200c5872a80316081a00c582058031619a600c5819f803161daa00c582ec80316071600c58249803161d7200c580688031608b600c5806d80316069a00c581a78031601ce0fcc8007c1454001f03350007c0ce4001f033d0007c008c001f0e7f0007c003c018b0bc907434003e0a2a000f819a8003e0672000f819e8003e1e22000f816e8003e001e00c58068803161cce00c585f38031619a600c580de80316038a00c580e180316035e00c580e0803161a3600c580738090a001f05150007c0cd4001f03390007c0cf4001f0f110007c052c001f01490007c0134001f004f0007c0314001f03470007c0d0c001f033f0007c0cec001f06210007c0dbc001f0cab0007c024c001f000f006bc15a4044500d1828a80346066a00d1819c80346067a00d1877f803461f3601ca8065c2db41cf50009828a80026066a0009819c80026067a000985c180026004600098635800260292000986a680026170e0009878880026027e00098031800260136000980048032e025a00cb86978032e00d200cb868c8032e19a600cb819f8032e06da00cb82ec8032e071600cb82498032e018200cb819d8032e08b600cb80278032e0a5200cb824480d32001305150004c0cd4001303390004c0cf400130b830004c008c0013009b0004c04fc001301490004c3534001300630004c2e1c00130e7f0004c002401970bc90743400260a2a0009819a8002606720009819e800260296000980a480026001200cb86c28032e178600cb86068032e181e00cb868d8032e0cd200cb82498032e01b201088004c313c001305150004c0cd4001303390004c0cf400130f110004c052c001302dd0004c052400130cd30004c03040013004f0004c0314001303470004c0d0c0013036d0004c19a40013003b0004c04d4001300090065c1894019703a70065c0d6401970c330065c0bbc072100c580548031601b600c5828a80316066a00c5819c80316067a00c5878880316071600c582498031608b600c582fd803161f3200c5815d806ba018305150060c0cd4018303390060c0cf401830f9b0060c0f3c0183003b00e64026e16da0e5c8031c2e5c00c70b4b0031c2d3400c702fd0031c35c400c70b7d0031c2f2400c70e1b0031c0fdc00c703f9061a4008e1e22002385d98008e177a0023869f8008e00420023868b8008e1c7a002387a28008e02ea002385e48008e0716002382458008e0926002387d48008e01520460800ac0534002b0001000ac0b74002b013f000ac005400470b650011c008c00c7047d0031c3cec00c703470031c0d0c00c7009b0031c145c00c701a70031c0cd400c703390031c0cf400c70d170031c01f400c70d7d0031c346400c70d1d0031c346c00c7019b0031c05d400c700a50031c35dc00c70e4b0031c334c00c70df90031c06b400c70bcd0031c067c00c705ab0031c3c9c00c700e90031c00ec00c7004f0031c01ac00c701ab0031c2a9400c700630060c0c8c018301a50060c05bc18e9009b879d8026e08fa009b85b28026e029a009b85b18026e16a6009b87478026e00e2009b805d8026e016a009b86be8026a01770c2f005dc2d9401770b590490402d6067a00b5819c802d6087a00b5821c802d605aa00b580a5802d605ba00b580a4802d609d200b58778802d61ea600b58276802d6009a00b58004802d61ce204c08052c2d94014b0b790052c2c94014b0b6f0052c314c1fc9) (ReplayFast.packedGroup 3 0xe98037803a601b200e9819f803a61dfe00e981ba803a6066a00e98288803a6005600e9815f803a615e200e9834c803a601aa02ba8071c3c4401c7002f0071c2e8c01c7014d0071c026c01c70ccd0071c038c01d3012d0074c324401d30c930074c346401d30e550074c3b5401d3038b0074c122c01d304930074c042401d300db02304038e005e00e3804d8038e199a00e387888038e1bb600e386358038e171a00e380a58038e029200e3809c8038e077a00e385a88038e174600e380058038e029a00e3839f8038e1cfe00e380ba8038e17b200e385e98038e00de00e3806c8038e1c1600e3804a8038e007600e381b68038e067200e3819a8038e0a2200e380158038e057e00e385788038e0d32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb510074c2e8c01d30c5f0074c2d3401d302fd0074c025401d30ea90074c15b401d3004b0074c011c01d30e1b0074c14f401d30ca50074c0f3401d301330074c2ffc01d30e7106514038e005e00e386358038e171a00e385d18038e001600e380a68038e1bb600e387888038e01c600e98761803a60e7e00e9873f803a602ea00e985e4803a616da) (ReplayFast.packedGroup 0 0x74c2d2c01d3))))
def a21 : List (Nat × Nat) := [(1,0x15501e00e5054026007c03001780b403a018), (4,0xaa80f0072038415009e04c024407c03001780b403a018), (7,0x55407f03c01c80e105b02a014009e04c021007c03001780b403a018), (10,0x55407802c40c003e0178074030010), (17,0x1974aa80f0070835414009e01f00c005e02d), (23,0x15501e00e106a82c413203e01780b403a011), (38,0x65f0708280102071), (49,0xe407083501760b70520280138098), (74,0x97035017c0bc05d82e016e06e01f00c005e011), (77,0xff07203841a80b7), (82,0xff07203801a809f04c8180030010), (90,0x1970aa80ba05b02a00dc03e01800bc05a01d), (93,0xd405d827c13208e), (96,0x2aa04b81740a804c01b807c03001780b403000e), (98,0x55407803901c20d005d82d81500a004f026007c03001780b403a018), (101,0xff07203841a80bb), (104,0x2aa04b816c0a804c01b807c03001780b403000e), (107,0x3fc1c80e106a027012208e), (108,0x65d09783f81f80f8078039010006e02800f806002d), (113,0x65d2aa03c01c80e1058827813203e01780b403a011), (116,0x2aa03e01c20d405d82dc15209903700f806002f010007c02200c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d3002cc160c00b30047002cc013c00b3005f002cc01ac00b302cb002cc0b4400b30c0b002cc0ba400b304f5002cc17b400b308ef002cc181c00b30e71002cc129c00b100e7801d8039e180a00e7861f8039e187600e780af8039e1afa00e787038039e1e8a00e781c58039e091600e782498039e021200e7806d811820097003b0025c349c0097033f0025c0cec009703370025c30fc00970c3b0025c3b4c00970c050025c2e8c0097000b0025c04e40097013f0025c00bc009705150025c12d4009705250025c0cd400970af10025c1604009703390025c011c0097038f0025c0cf400970eff0025c0254081d002f801d800be171a002f873a800ba00770d01001dc0df40077015f001dc2e7c00770bf9001dc2fd40077062b01c6400be187e002f861d800be1da6002f8602800be02be002f85d1800be0016002f80a5800be0292002f809f800be005e003b819e800ee0672003b819a800ee0a22003b8015800ee15e2003b82f5800ee0cc6003b8023800ee012a003b8705800ee07da003b821c800ee007e003b8019800ee006a003b81c3800ee091e0e388017c30fc005f0c3b0017c3b4c005f0c050017c057c005f0ba30017c002c005f0d7d0017c381c005f0f450017c0e2c005f048b0017c124c005f045b0017c1184005f03510017c036c005f00470017c02a4005f0dcf0017c1814005f0e3b0017c0424005f0ca50017c110c005f0c6f0017c17ec005f002b0017c0d5c005f0d0d0017c34cc047d002780a58009e0002002780a48009e002a0027809c8009e077a002785a88009e1746002780058009e029a002780178009e0a2a0027819a8009e06720027819e8009e1bb6002787888009e004e003b85ad800ee1cb2003b8025800ee008e003b8027800ee00d6003b827a800ee17d6003b801d8039e1a3200e780768039e092600e780328039e01f200e782698039e154a00e781678039e1e6200e784778119200cb0b4b0032c2d641911003b8730800ee16b6003b828a800ee066a003b819c800ee067a003b8788800ee029a003b816e800ee1c86003b8636800ee1cd2003b8725800ee01f2003b801d8019609a6006581678019600ca00e784778039e027a00e781c38039e18f600e787458039e025e00e785e98039e07f600e7818580e9200970b5b0025c1454009703350025c0ce40097033d0025c3c4400970e0b0025c039c0097003b0025c35c400970b59007c4009e005e0027828a8009e066a0027819c8009e067a002787888009e0296002780a48009e0272002781de8009e16a2002785d18009e029a0027809f8009e004e004b804e8012e025a004b86978012e1a32004b872a8012e067e004b81c58012e0916004b819d8012e08c2004b819b8012e009600fb825a803ee0a4a0f888013c0534004f000b0013c00bc004f05150013c0cd4004f03390013c0cf4004f00e30013c3c44004f0ddb0013c052c004f01490013c04e4004f03bd0013c2d44004f0ba30013c0504004f0bcf0013c1604004f03cb0013c009c01f70047007dc3bfc01f700c9007dc028c01f70095007dc3b7c01f701fd007dc06d401f7033f007dc3d9401f70d85056b4028e0a2a00a3819a8028e067200a3819e8028e174600a381b68028e040e00a380db8028e1b0a00a387b282b5a013b000b004ec1454013b0335004ec0ce4013b033d004ec038c013b0f11004ec376c013b0ba3004ec39fc013b00e7004ec011c013b004f004ec3294013b002b004ec06f4013b01c3004ec028c013b009d007dc071401f705ed007dc2db401a500e7828a8039e066a00e7819c8039e067a00e787888039e174600e787058039e1dfe00e7801d8039e019200e7807c8039e012a00e781ba8039e03fa00e781008039e040600e7819f8039e01ce006e807cc145401f30335007cc0ce401f3033d007cc3c4401f3036d007cc081c01f3004d0037402561696009585a68025201c70f110071c376c01c70ba30071c2ecc01c70bbd0071c345c01c700230071c38f401c70f450071c0e2c01c7048b0071c050401c704610071c011c0795002f80a5800be0292002f809c800be077a002f85a8800be029a002f85c6800be005e00e38071803e601d200f98648803e6192600f9862e803e6190a00f98723803e6027600f98645803e606fa00f98077803e6173e00f985fc803e617ea00f98315803e61d76038c8077c02cc01df00ed0077c0cf401df03390077c0cd401df0b8d0077c066c01df04390077c324401df0c930077c3b4c01df0c8b0077c16d401df0c6b0077c2e8c01df000b0077c052c01df02dd0077c052401df00ef007cc03c401f300db007cc02a401f3004f007cc017c01f3006b007cc03e401f704e9007dc10ec01f703eb007dc0b2c01f70667007dc0b4401f705d3007dc00cc00b100f981be803e608d600f98059803e618d600f985ac803e6185600f9805d803e601fa00f98754803e602ea00f9808e803e6175200f981da803e6025600f982d9803e602c200f98079803e6097600f982ae803e61e7e0dba8079c159407a100f185d1803c61c1600f181f6803c6007a00f1801980e1201df00b30077c2dbc01df0b6d0077c015c01df052f0077c10ec01df016f02c1403b6192600ed8648803b6025a00ed85d1803b61bb600ed8788803b61a3200ed872a803b61daa00ed81c5803b6091600ed8249803b608b600ed8230803b606a200ed806d803b6015200ed826e803b6021200ed81a6803b6188e0dfe8074c234401d30bd304274038e005e00e386358038e171a00e380a58038e029200e3809c8038e077a00e380058038e029a00e3809f8038e01c600e9819e803a6067200e9819a803a60a2200e98015803a60bd600e9802b803a61e7a00e98666803a601d200ed8761803b6087200ed839f803b61cfe00ed80ba803b601aa00ed806d803b6008e00ed815d803b6194a00ed8684803b61742059e806ac2e8c01ab0e0b006ac0fb401ab003d006ac00fc01ab0033006ac00d401ab0387006ac340c01ab0c0d006ac329c01ab0463006ac03540575) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x55b0025c3af400970e390025c0cf40097036b0025c16e4009703390025c1184009703350025c011c009705110025c00ac1949002780a58009e0002002780a48009e002a0027809c8009e077a002785a88009e1746002780a68009e004e004b818a8012e02be004b861d8012e168a004b861f8012e180a004b86008012e17ba004b87698012e0076004b80258017e16b6005f86368017e1cd2005f87258017e00b2005f86be8017e1e8a005f81c58017e0916005f82308017e008e005f827a8017e0262005f81dd8017e080a005f81798017e1b4e005f85b78017e17a6005f86758039a00b30ba3002cc002c00b3014b002cc0b7400b30149002cc11c400b3033d002cc10ec00b30503002cc10e400b3) (ReplayFast.packedGroup 2 0x17e0682005f81a28017e06fa005f81b58017e08b6005f80ba8017e08fa005f868c8017e1696005f873d8017e1bf2005f85648017e0646005f82fe8017e1772005f863a8017e0252005f82a183a9a0097047d0025c2e8c0097000b0025c341c00970bb30025c2ef400970d170025c0df40097))))
def a22 : List (Nat × Nat) := [(19,0x554078038416206001f00bc03a018), (23,0x55407803941c20b804f026407c03001780b403a011), (29,0x7803940de02f), (37,0x554070035413c06e030014007c03001780b403a011), (44,0x65c2aa02e816c06e032014007c03001780b403a011), (47,0x65d07803901c00d405d82a4132081038818007c030), (50,0x7c838417609f), (74,0x25c0d405d82e016e06e01f00c005e011), (78,0x2aa03c01c80e105c028013c09804200f806002f0168074030011), (81,0x155025c11e07f03c017409e04c00f80740300178080030011), (106,0x2aa04b81fc0fc07c021010006e01f00dc06002f016808003e011), (113,0x32e95501e00e106a827807c03001780b402200c), (115,0x1974aa80fe07c03c01ca03e01800bc05a00e), (116,0x3901c20d4058827c132084), (118,0xcba55407c03c01c80e106a027c10a03e01800bc05a011), (119,0xaa80f007203841b20d606a027c13208503700f806002f016807402c011), (120,0xaa812e04281b807c03701800bc05a011), (121,0xd5e17007e02000e206e033014006002d), (124,0x55407803901c20ba050026007c03a01800bc05a018)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x339000ac14f4002b0335000ac145c002b0b87000ac3304002b0f15000ac105c002b0135000ac10f4002b0e19000ac15c40875000b80a58002e0002000b80a48002e029a000b800a8002e0272000b81de8002e004e000b823e8002e1ea2000b879d8002e0066000b801a8002e16ca000b80058011e02be004786028011e1802004786be8011e03360047872580162006b0001001ac0534006b0015001ac052c006b0149001ac04e4006b03bd001ac009c006b0033001ac3cec006b0f51001ac11f4006b0ba3001ac1454006b0217001ac0cd4006b0339001ac0cf4006b0735001ac345c006b0d19001ac3474006b0141001ac39a4006b0e4b001ac3c9c006b01fb001ac0814006b0047001ac013c006b006b001ac2a94006b02cb001ac13d4006b0cab001ac23bc08c9000b80a68002e0296000b80a48002e0272000b81de8002e0066000b879d8002e1ea2000b85a88002e1746000b8005800d608e2003585b2800d6006a004b819e8012e0672004b819a8012e007a004b80cd8012e0086004b802c8012e0876004b86048134a00870b650021c3d4400870b4b0021c2d6400870c2b0021c392c00870c910021c324c00870fe50021c387400870b67000c400fe1746003f80a5800fe0292003f8281800fe01e20e4a801ec2d94007b047d001ec2e8c007b0d07001ec2edc007b0bb5001ec2ecc007b0bbd001ec1854007b055b001ec0e8c007b0ebd001ec38e4007b04b1001ec04c4007b0e31001ec011c07c9003580a6800d60296003580a4800d60272003581de800d60066003585b2800d608fa003581a3800d61e76003587a8800d61746003581a0800d600fa0035868b800d61a320035868f800d61a3a003581a2800d602ea003580cd800d618da00358725800d61aee00358793800d606fa00358732800d6179a0035806d800d6008e00358054800d6010e003581b5800d61bf20035827a800d6072e0035822d800d60a42003582ee800d615920035864e800d6152600358191800d61772003581ab800d618ea00358232800d617da00358752800d602de0035801e800d607ae0035860a800d6058a003583c3800d6064a00358530800d608be0035805c80a520067047d0019c0d1c006703430019c0cfc0067033b0019c0cdc00670f3b0019c2d44006701390019c04fc0067002b0019c1cd4006705250019c35f401f5002b87a8800ae1e76002b8025800ae1746002b8005800ae0296002b816e800ae0292002b809f800ae067a002b819c800ae066a002b8288800ae005600338578800ce0cc6003382f5800ce008600338023800ce012a00338705800ce07da0033821c800ce007e00338019800d6006a00fd81c3803f61e1a00fd8681803f614c20ce8807dc3d4401f70f3b007dc012c01f7047d007dc2e8c01f7000b007dc1cd401f7007d007dc347401f7002b007dc3c9c01f70253007dc011c01f7004f007dc01ac01f704f5007dc017c01f70245007dc134c01f70aa5007dc0b3c01f70cab007dc23bc08c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2786668009e16f2002785c68009e1b52002785a58009e1702002785998009e169a002780ba8009e1d86002780378009e1c860027819f8009e1cda0027819d8009e07260027819b8009e0972002785f38009e00520efe800ac2de4002b0b8d000ac36a4002b0307000ac3abc002b0021000ac008c002b02c7000ac3bdc002b033d000ac03dc002b) (ReplayFast.packedGroup 0 0x1ac05d4006b00e1001ac19bc1d89002780038009e002a))))
def a23 : List (Nat × Nat) := [(5,0x2aa03c016206001f00bc03a018), (10,0xaa80fe07803841aa0b004f02640dc03e01800bc05a010), (19,0x1974aa80f007203841760b004f02640dc03e01800bc05a010), (21,0x65c2aa03c01c00b804f018007c03001780b403a011), (25,0x2aa03c01c00a904f018007c03001780b403a011), (26,0x35885fc2020f804801c40dc05001800bc05a00f), (30,0x2e803801aa0b804f82640dc06002800f806002f016804802200c), (31,0x65c2aa04b81a80a004f81b807c03701800bc05a011), (33,0x18d01e00e006a02ec17009f04c818005e011)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2035 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2035 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2035 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2035 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2035 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2035 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2035 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2035 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2035 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2035 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2035 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2035 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2035 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2035 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2035 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2035 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2035 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2035 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2035 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2035 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2035 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2035 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2035 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2035 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2035 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2035 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2035 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2035 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2035 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2035 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2035 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2035 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2035 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2035 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2035 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2035 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2035 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2035 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2035 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2035 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2035 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2035 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2035 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2035 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2035 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2035 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2035 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2035 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2035 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2035 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2035 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2035 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2035 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2035 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2035 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2035 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2035 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2035 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2035 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2035 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2035 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2035 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2035 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2035 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2035 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2035 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2035 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2035 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2035 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2035 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2035 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2035 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2035 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2035 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2035 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2035 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2035 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2035 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2035 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2035 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2035 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2035 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2035 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2035 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2035 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2035 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2035 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2035 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2035 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2035 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2035 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2035 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2035 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2035 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2035 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2035 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2035 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 13, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2035 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6221) : outRef i%2≠0 → outRef i/2<2035 ∧ newAt (outRef i/2)=i := by
  by_cases he0_49 : i<3136
  · by_cases he0_24 : i<1536
    · by_cases he0_12 : i<768
      · by_cases he0_6 : i<384
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := routePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
        · by_cases he6_9 : i<576
          · by_cases he6_7 : i<448
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
          · by_cases he9_10 : i<640
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
          · by_cases he12_13 : i<832
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases he13_14 : i<896
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
        · by_cases he18_21 : i<1344
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · by_cases he19_20 : i<1280
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_22 : i<1408
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
    · by_cases he24_36 : i<2304
      · by_cases he24_30 : i<1920
        · by_cases he24_27 : i<1728
          · by_cases he24_25 : i<1600
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
          · by_cases he27_28 : i<1792
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
        · by_cases he30_33 : i<2112
          · by_cases he30_31 : i<1984
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
      · by_cases he36_42 : i<2688
        · by_cases he36_39 : i<2496
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
          · by_cases he39_40 : i<2560
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
        · by_cases he42_45 : i<2880
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
          · by_cases he45_47 : i<3008
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
  · by_cases he49_73 : i<4672
    · by_cases he49_61 : i<3904
      · by_cases he49_55 : i<3520
        · by_cases he49_52 : i<3328
          · by_cases he49_50 : i<3200
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · by_cases he50_51 : i<3264
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
          · by_cases he52_53 : i<3392
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
        · by_cases he55_58 : i<3712
          · by_cases he55_56 : i<3584
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_59 : i<3776
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
      · by_cases he61_67 : i<4288
        · by_cases he61_64 : i<4096
          · by_cases he61_62 : i<3968
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
        · by_cases he67_70 : i<4480
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
          · by_cases he70_71 : i<4544
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
    · by_cases he73_85 : i<5440
      · by_cases he73_79 : i<5056
        · by_cases he73_76 : i<4864
          · by_cases he73_74 : i<4736
            · have h := routePg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
          · by_cases he76_77 : i<4928
            · have h := routePg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
        · by_cases he79_82 : i<5248
          · by_cases he79_80 : i<5120
            · have h := routePg79 ⟨i-5056,by omega⟩
              rw [show 5056+(i-5056)=i by omega] at h
              exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_83 : i<5312
            · have h := routePg82 ⟨i-5248,by omega⟩
              rw [show 5248+(i-5248)=i by omega] at h
              exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
      · by_cases he85_91 : i<5824
        · by_cases he85_88 : i<5632
          · by_cases he85_86 : i<5504
            · have h := routePg85 ⟨i-5440,by omega⟩
              rw [show 5440+(i-5440)=i by omega] at h
              exact h
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_89 : i<5696
            · have h := routePg88 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
        · by_cases he91_94 : i<6016
          · by_cases he91_92 : i<5888
            · have h := routePg91 ⟨i-5824,by omega⟩
              rw [show 5824+(i-5824)=i by omega] at h
              exact h
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6221 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6221 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6221 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6221 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6221 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6221 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6221 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6221 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6221 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6221 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6221 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6221 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6221 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6221 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6221 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6221 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6221 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6221 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6221 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6221 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6221 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6221 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6221 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6221 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6221 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<6221 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<6221 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<6221 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<6221 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<6221 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<6221 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 51, newAt (1984+i.val)<6221 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2035) : newAt i<6221 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
