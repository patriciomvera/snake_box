import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x7f486f41ce4d5e1cc507d390cf4b38b500938e8f3a808600f0e7839935443080c2ce8f0a0ce8a0a04e86356015c354015a3534c11230ca4c2228b682284a367f383927f342ff09dc27424a8272249c1fe08041fc0548721054071d7dfc394050413c09643060304210080c0b702d812e else 0x589503458fe096818cf635228f6881b9fad7e2ce563950e593954e5b508604e546d51c5478b9d2e2d4ea2e615675634a6629a0a6d52148dd23888e47e65f875055481536d47d536147f0c554315059f85058538b810603980be0248049ff77fa9fd42ec90412f111437f4c93a3a58933) else (if page < 3 then 0x5f75e7e79f577d76c5c0f6e5523e4905b0a45991696851a1f6835d1562417d7674d9e367b1ba46219b9f6211b176c857c7650d8eb639182760a98295d093414d1134a814a0367fc55ad56c165956c55b2596d22848a9236456d160813d523549152658b902940cd03540a103653e5032 else 0x3a70e603598d1d30bcb9f29c494023ac73f1b3c5780ec83180869f407d0df6f7805e0b7801e0a76d9dbc0005d4c7545f4b754dd037425ea97419c207b7dbe37b29be86f91be17b31be66e19b8d7a85b8a7a79ea068d1a2e68b5a3168cda3268b1a2f53154c37ac98967ab57e17a1d7de)) else (if page < 6 then (if page < 5 then 0x1f407cf1f387cd1f187c51f087c01ee47b41ecc7af1eb07a21e8479b1e087811df47711dc07611d7874f1d3874c1940648191c64218ac60418045f917a45e017605ce17245b816c05af5c116f45b296c65aa568a597164f590d63658a561757dd5b45685593560d55c54a94435098f6b else 0x2ab4aa62a84aa02a70a9b2a48a8a2a04a18283ca0e281ca0628109fb27e89f827dc9f027989d8267c99e266c99a2664998265c996263498c261c98525ec97625d497225c496a2598965254894f25389442178855215084c212c849210884120f483c20cc83020a481f1f5c7d61f507d3) else (if page < 7 then 0x3c34f0b3c10f033c04efb3be8ef73bc0eaa3aa4ea53820e0137ecdfa37c8df137b4dec3798ddd374cd933644d8e3634ccd3314cc432f4cbc31f4c7c31e4c6f31b8c60315cb3f2cdcb362cb8b2d2cacb232c88b1d2c70b0a2c1caff2bf0ac42b0cac12b00abf2af8abd2af0ab22ac4aae else (if page < 8 then 0x34500df34400de3438c633154c54034c6c103446bb03406b916f45ac16ac244055813e04e413004b412902d40ae099c0ce83a60db5a5166b5989661574d5ca57255c357095bd52c94a552914724ff53f54fc13ee3facfe13f68fd93f44fcf3f2cfca3efcfb13eb4fa83e90f1d3c50f0e else 0x243570e1b80bec6954d2e4a4128f416904f487970a7c1df4e7de5f47718dafb7bfda634e05dee6f61d3f76b9ae272b1af5787d7715dc175e6bc975c6bb975b5d7574355556935a3d68e5884d1b5844d1a583960c3320cc25890cc0584d60f24f5551553c63c555d20a44f86ce1b0c0e1)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x163c015313cc4c30fcc3e30f401316800250088018005c0161a80ffb3cc4e1929f0c5231455ed5350a2a21bd61f588160851e85aa597d68001354085a3168b5a35deb4809daa44d56f25b820da83660d8835a0d583520d3834a0d183420cd5b3c03c0d281ca7189a666995e07695da62 else 0x223160283793b0388178e28b08712fccd3619ac13500dca3c1b60bc340fc0fe2d7087c41403485cb10ae2dc56b839cd06841440d44549603398c00721ec0f603d10623200c3b0d2c8f422992921c04f3d1b6a0dc00180f803dc36b000c03a00e40d70b288f96270bf2761d7262f00592) else (if page < 12 then 0x7895e13786022e07257e576102e260518175fdd7ff5fa58a170c9c367615d86773de26649992b633413b2f695ac4540cd51a292100b020e539ad3683368e3733d0ffe48553ec3ffcc3a09f8d3504e8e690da0cef23f9ad940b806869850400d8cbad018181676903520d6c87d0d7cba4 else (if page < 13 then 0x295c27f09a4cf26f699214a34b103bac00403c4dce11ed293518035e0110beb2fb4be933c42d707002dc4a2d28c0d0c35a418d05c417432f0d60365066066106502ad1a042b65d55d427825dc4771de0362dde3d757de146cc978c5cf9809603d8d96191cd4604411560498d67739dd0 else 0x1b8ddfe19642be3f78fc4409026d387c33a1b58e2709e86e92204f3f6278d2c0730d243494680383c1c60370cdb21d40a9046d54039ecd40340091c1a14be44a14258775413f03617ef6345f36750580e61f01a467195600b857330d0467f0b5819c2e81c5d21e00fa291520e197867b))) else (if page < 16 then (if page < 15 then 0x52f552e2d7d00257e921154ccfc554f8b51770c1d272282d00d34b911b4c88722706e81b883444a39ae0074026f671c733772c1b177248a00cfd53454e95b85828f323868ffc50254d551ed47c3ccce1b5358ffd5028d8006d81b506bc26e232c28a34c4b6319c48fc226d53255788ec else 0x1771cb521b55b62d809571df07d277157662e08a085710b302134fdb18f90013c7c5bc00b402e22fc88954c166f4ffccd937f8cb9838c5916935a5a4521a50382cff13fb560039b4608527c780291ca2333948b700cd52d69181685768a1d218ccd734bc6575a6e0e67194ce633e0ba1) else (if page < 17 then 0x1ba888e1e2867221f99a51a188834194872664100023316fa68159dc66a1a4e66859fb57848c1665c21e22bd9943bc837c66b865b6318eab66981cb3580d5f19c06ec670c6d4076ce9728d49f652793ed1d955ab56f07871e3cc3528695eb2a896f576ad53d7049a4f58181b3575058d else (if page < 18 then 0x10ec6e638d478d03f4270226474126187c133b4c104150a030d89a0c67759f867e4f296438d7a3848e1072e999869a0b90078e0df33606583cac7005f4cf2a2f957eb0405a69088107b3844667104c4150f8ce392d6c3fb0fe8ba32d15991664866e09b088f2250089055c33c66746eb else 0x20ed2f648ad38e08b21e2d3666fecc156ef88b522748b322788b46708896203cfa02040bd8225cf7f40296e238cc34f29c8f2c2a38c0f7b85a0e29e0a9336607a31e7cd302518e3638c9673580478e6668c0e1d207432294783)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x83f20fc83f20fc83f20fc83f20fc22ba0fc83f20fc83f00c4201d8dd23460fc28f40d983f022a35020fc83f20fc359ca3483f20fc83f20fc292cb7b1b8e0fc28d5a762234a4c22148a928ea0fc83f06b6303c3e283f0a4a83f0f3c48c60fc83f20fc000095f2dd0b6d4dd19ab2dcd373 else 0x23760fc3b160fc22cd6db77560fc20ee0fc83f20fc83f089d83f088a41760fc2b14a3783f20fc83f20fc0f8e0fc1ba60fc83f20fc83f20fc83f20fc83f08a41b6a0fc83f20fc83f19bd83f20fc22120fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc) else (if page < 3 then 0x83f20fc2daa0fc83f20fc29360fc83f20fc83f20fc83f20fc83f087c83f20fc83f20fc83f20fc1cc60fc83f20fc21ea0fc01320fc83f20fc83f20fc227a0fc83f20fc83f20fc83f0d2983f00ba83f20fc3cee0fc23420fc83f20fc83f0bb583f057a83f20fc83f20fc83f20fc03760fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc69d20fc83f095183f0b3783f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f0b6b83f20fc83f20fc83f20fc83f20fc3ec20fc83f20fc22320fc83f20fc83f20fc83f20fc83f20fc22460fc83f0808)) else (if page < 6 then (if page < 5 then 0x83f08f283f20fc83f20fc83f20fc83f20fc83f20fc83f0a5221f60fc22060fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc2348e4a83f08ba83f20fc83f20fc83f20fc83f20fc28fe0fc83f20fc83f20fc83f20fc23260fc83f20fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc) else (if page < 7 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f08ad83f121f83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else (if page < 8 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc29960fc83f06cf21ee0fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f08b183f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc) else (if page < 12 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else (if page < 13 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc))) else (if page < 16 then (if page < 15 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc) else (if page < 17 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else (if page < 18 then 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc else 0x83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc83f20fc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4dc2333603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e017810388104063c4082031014f102080c405b0406202d014f102080c405f0406202f014c101880bc05b2f096cbc253bc05e02b007e202f013803f101780ac04f680ac04a00dc405a02b006eb01d80bc057d80bc05600bd603b01680afb01680ac017d80bc05a02bce037017809f7017809c00f9c06e029013ee029013801f701780a404f02061020808708104042019c204101080760808403a019c2041010807e0808403e0198202100f80763e119be02100f803e3a119e806c02a00db603b00d802fb00f806c0176c07601d00df601d00d802fb00f807403764032015004d900c805c013900b8054013b807c02e007ae03700c805f700c805c00fb807c032017878426780bc03e00f9e02f007801ef00f803c00f7807c01e00b9a02d00e80366807401a005d20490148026480a4032009920190048016900c802400b48064012007,0xb130afd0a990a6a0a3b0a0c09dd09af09810953092508f708c908b3089d086f0842081507e807bb078d07600732070506d806aa067d064f062205f505c60598056a053c050e04e004b2049c046e0458042c03fe03d103a303760349031b02ed02c1029402660239020c01f601c8019a016d0140011200e400b60088005a002d0000) else (0x1fc0e206f033f103781ac05ffc0e206f035db42d36d0a3f1036819405bc40da065026f103681ac05b690a5da421f69084f10348124053a40ca049014f10348194053a40ce049014f1034819c053c40d2067024d84283840ba059028e102f81640a3840be05d028ff030817c03f840be04f00fff030817c09f840be05700fff030817c0affc0c205f02de102e813403b840ba05500ee102e816c03b840ba05b026e102c8124033840b205500ce102c815c03351086d44213c40c2051024f1030814409bc40c2051027e1028813c09b840be051027e102e814409b4409a04b006eb0278134097c40d2051024d1c2133c092047003e5026812408b4109dd0426f41097d0425b41094d0423f4108ed0423340060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e00410407e03b01bcec2337607b01d806eec0f603b015dd80ec05601b,0xa750a470a1909eb09d509bf099109630935091f090908f308c508970869083b080d07df07c9079b076d073f071106e306b506870659062b05fd05cf05a105730545051704e904d304bd048f04610433040503d703a9037b034d031f030902db02ad02970281026b0255023f0229021301fd0199013500d100a3008d005e002f0000)) else (if page < 3 then (0x67832418e087e7067832418fae0cf064831f5419a0c5042ff82fc1760b7bf05d82dc13ff40be05e02ec1640aa04d7d82ec13603bfb05d82ac077ec0be05c02dc1640a604b7b82dc12e037f705b829c06fe20b10548247c41620ad048d882b4152091ed05882b4157760ad055822edc1520a7043f08284132091e10508274123c20a104f82476c17609f04ddd827c13608bdb05d82741377609d04d822f6414209904beb82dc13e097b704f825c10f9e09f048823f3415a091046d6827412208da104c8244113920990488226a4132091044e482441120858103881840830207f0308106040fe071020dfc2837f097dfc23bfc0ee06f02fff03d81dc0bffc0f6077037c081fc0ee05f8103f81ec0bf0207f03d81bfd81ac0b603bfe07b02d80eff81ec0d603bfe07702b80dff81dc0ce037b88507881b40d2051e206f0348147881bc0da051e206f03681a7f81bc09e02ffe06f03380bff81bc0d602fe206f02780bff81c40de02ffe071037813f881bc0ce02f,0xb970b680b390b0a0adb0aac0a7d0a2709f809c909730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad047e044f04390423040d03df03b103830354032502f602c8029a026c023e021001fa01cc019e01700142011400e600b8008a005c002e0000) else (0x5580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b120098083e41e20e18083f41f20e18083f41f20f1ff07d836c177fe0fb07582eff41f60db05dfe83ec1d60bbf907b835c16ff20f707382dffc1f20f705bfe83b419a0adfd076839415bfa0f10768397f41da0eb056fc83a41920a9f907883a4153f20f10748327e41d20e5054ff837c19e09fe106f836c19ffa0dd0668277f41ba0d5066fe83841ba09de106e835413bba0db0668277f41ba0db066f083741b609df906c8324133f20e106c8267e41c20d9064fc83641aa099f906c8354193f20d906b8327c41c20d1048f88344192091e10688324123e20d10668247c41a20cf048f0834419e091d10678324123a20cf0668247b81bc0d0067832811c04eee06f034019e0c6047013bac1b60cf065e7833419608beb0678334197ce0cf063821f9c1ae0cf063eb832418e087,0xa8b0a760a610a4c0a370a220a0d09f809e309ce09b909a4098f097a09650950092008f008c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c60170011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0xe005702600c002e00c6702b813004e01700633015c09802600b8031900ae04c012005c018fe05602600fc02c00c7e02b013007c0160063c015809803800b0031c00ac04c0180058018ae056026005c02c00c7f02a013007e0140063f015009803e00a0031e00a804c01c0050018ce054026009c02800c5702a013002e0140062b015009801600a0031f809803e008c031fc09e04c01f803c018fc04f02600f801e00c78027813007000f0062b813c09801700780315809e04c00b003c018fc04e02600f801c00c78027013007000e0062b813809801700700315809c04c00b0038018a804e026005001c00c7f03f00fc07c009ff03c00fc070009fe03c00f8070009fe03800f8060009fe03200f8048009fe02b80f802e009f002b80c002e009ff02b00fc02c009fe02a00f8028009d702a005c028009fe02780f801e009d7027805c01e009fe02700f801c009fe02600f8018009d60260058018009d40260050018009c04103fe07ffb03dfc81e7dc0efe2071ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eed816f640b3aa055d1028e5812f240935a02d,0xcec0ca30c5a0c110bc80b7f0b360aed0aa40a5b0a1209c90980093708ee08a50869082007d7078e074506fc06b3066a062105d8058f0553051704db049f0463042703eb03af0373033702fb02bf02830247020b01cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x38015809e03000b003d5c0ac04f00b805801efe05402780fc02800f7e02a013c07c014007bc015009e03800a003dc00a804f018005001eae054027805c02800f7e02780f802300f57027805c02300f7f03f013807e03e0073f813807e0398073f013807c0398073f81e009c03f01c0039f80f004e01f00e001cf004e01cc0e001cfe07002700fc06000e7e038013807c0300073801380730300073c01c009c0380180039f80ce04e01f009c01cfc06602700f804c00e7e032013807c0240073f815c09c03f00b8039f80ae04e01f005c01cae04e01cc05c01cf005702700e002e00e7002b813806001700733815c09c02700b8039980ae04e013005c01cc8057027009002e00e7f02b013807e0160073f015809c03e00b0039e00ac04e01c005801ce005602700c002c00e5702b013802e0160073f815009c03f00a0039f80a804e01f005001cf005402700e002800e7002a01380600140072b815009c01700a0039fc09c03f008c039f809c03e008c039f809e04e01f003c01cf004f02700e001e00e70027813806000f0072a013c09c0140078039fc0fc04c01f80f8018fe04c01f80e6018fc04c01f00e6018fe07802600fc07000c7e03c013007c0380063c01300730380063f81c009803f0180031f80e004c01f00c0018e004c01cc0c0018f007002600e006000c7e033813007c0270063c019c0980380138031f80cc04c01f0098018fc06402600f804800c7f02b813007e0170063f015c09803e00b80315c09803980b8031e00ae04c01c005c018,0x118a114110f810af1066101d0fd40f8b0f4f0f130eca0e8e0e520e090dc00d840d3b0cf20cb60c6d0c240bdb0b920b490b000ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6067d0641060505bc0573052a04e10498045c042003d7038e0352030902c00284023b01f201a90160011700ce008500490000)) else (if page < 7 then (0x7e03c015807c03800b3c015807303800b3f81c00ac03f0180059f80e005601f00c002ce005601cc0c002cfe06702b00fc04e0167e033815807c02700b3c019c0ac0380138059f80cc05601f009802cfe05702b00fc02e0167e02b815807c01700b38015c0ac03000b8059fc0fc05401f80f8028fc05401f00e6028fe07802a00fc0700147e03c015007c03800a3f81c00a803f0180051f80e005401f00c0028e005401cc0c0028f007002a00e00600147e033815007c02700a3f01980a803e0130051f80c805401f0090028fe05702a00fc02e0147e02b815007c01700a3c015c0a803800b8051c00ae054018005c028fe07e01f80f8023fe07801f80e0023fc07801f00e0023fe07001f80c0023fc07001f00c0023fe05701f805c023fc05701f005c023e0057018005c023fe05601f8058023fc05601f0058023fc05401f0050023ae05400b8050023fe07e02780fc07c00f7f02780fc07300f7e02780f807300f7f03c013c07e038007bf01e009e03e01c003de009e03981c003dfc0e004f01f80c001efc07002780f806000f7002780e606000f78038013c070030007bf019809e03e013003de00cc04f01c009801efc06402780f804800f78032013c070024007bf815c09e03f00b803df80ae04f01f005c01eae04f01cc05c01ef005702780e002e00f7002b813c060017007b3815c09e02700b803d980ae04f013005c01ec8057027809002e00f7f02b013c07e016007bf015809e03e00b003de00ac04f01c005801e,0x112f10e610aa106110180fdc0f930f4a0f010eb80e6f0e260ddd0d940d580d0f0cc60c7d0c340bf80baf0b660b1d0ad40a8b0a4209f909b00974093808fc08c008840848080c07d007940758071c06e00697065b061f05d6058d0551050804bf0483043a03f103a8035f031602cd0284024801ff01b6016d012400db009200490000) else (if page < 8 then (0xca02d012da025002e5014809690128016d0148096b011ce023940475402a005aa01d00af402a005aa01900ae402a005e806402bb009dc0275009f80340171c02e0079c01e007b803c00f3802400f7004801fc012007a802400ba009002cc0173002f40396ec2357ff03f00fc07c039ff03f01e007e03e01c3f81e007e03981c3f01e007c03981c3f81f80e003f01f00c1fc0e003f01cc0c1f80e003e01cc0c1fc0f007001f80e0060fc07803800f80700307803800e60700307f03f019c07e03e013bf81e00ce03f01c009df80f006701f00e004efe07e03300fc07c0267f03f019007e03e0123f019007c0398123f01e00c803e01c0091e00c803981c0091fc0fc05701f80f802efc05701f00e602efe07802b80fc0700177e03c015c07c03800bbf81c00ae03f018005df80e005701f00c002ee005701cc0c002ef007002b80e00600177e033815c07c02700bbf01980ae03e013005dc00cc057018009802efc06402b80f804801770032015c06002400bbf81f80ac03f01f0059f80ac03e01cc059fc0f005601f80e002c,0xc600c3f0c1f0bfe0bde0bbe0bab0b980b850b640b430b240b030ae40ac50ab30aa10a8f0a710a500a300a1109f109d209b40995097709650953093b092308e7089e0862082607dd07a10765071c06d30697064e060505bc0573052a04ee04a50469042003e4039b0352030902c00284023b01f201a90160011700ce008500490000) else (0x27407a01f00f007602a00d5d828813e09b04302123c05e01f008003e01a00b58010006102f01700a0020f206f835019e09f0494b80dc03e01800bc054026bf01fc0f407603881b80c203ebf02000fe07a03b017807d7004001c40d806802800c2e008003881b80d804f02680c30417604101dd102481140860427c83d41abf20f5072fe83e41ebda0e9072f903a81cc0e40516a831412bba0d906af903681ac0d40497203501980c50420113f417a0bbbd05d8276f41760adf905c82dfd01780b80590290129ea0a5a504afa82f6b414a085a905282175412a085d504e82567412a085d504c82566412a085c504a821654112085ea06502afb039f7039f5039ef034819f6819404bd40da065d2065012f50348197681a40cbcc047ac047ac0cf94047cc0cbac0cb740b601bea05902add02c8156a804f98156080f407704072037ea0159402b9404a005,0xa4e09f709ae0957090008b7086007fc07a5074e06ea06bb067f065d063b061905f705bb05990577053b04f204d004ae048c046a0421040c03f703e203c0039e037c035a0338031602f402d202b0028f027b026702530232021101f001cf01ae018d017901650151013d0129011500f400d300b2009e008a00690048003400210000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3901a80cc06402d01580a80220097203501980c8022009002800c004bb81c80d4066032008ad207203501980c80228781c80d4066032008a1a07203501980c80228481c80d4066032008b901680ac05401100480140060025440e405a02b01500255f011004801400600254404401200500180090f011004801400600243404401200500180090901100480140060025040e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a2e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060d60687067013ad415fc13801cb5057f04c00639f1c541cc066e58717073019b8b1bb41c8064d606870660132bf1554124012ed473f07903c00e4070eac74107801c2aa022810800a00268832e8320091da8e820f203976839f83c80e5d5c1e4072e202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315ffb483f81f807e03e554043021000c004b705702780bc04101b80c005e02000f803a5006502480e00520260047f83c81de0e4067828be41e40e106d0364125fa0f207083741ac0928003f41f40f906e02effc1e40df06a027c125fe0f206f835019e092,0xe120da30d340cea0ca00c560c0c0bc20b530b090abf0a750a2b09e109970940090e08dc08aa085e082c07fa07c8079607640732070006ce069c066a063805ec05ba057b0549051704e504c004aa0494047e04680443041e040603ee03d603be03a6038e0376035e0346032e031602d70298020e01b7016e012500dc009200490000) else (0x18007402080f807803801900c004801d00cf4037681a80cc064e046b1e2031408b2e03700f806e03001780a80535a0a2049024411a086b4c09c00e5a604c0063801bc0c005f027c13809a04c0258041c409b017c0ae04101346013005801c00dc04001f00c80525c03e01b80c005e02a007001eaa002800c0048e01840aa03b00f8076fc11e07f02ec13c07f03881b80c203e01d807c032016a003000e204101f00f0070020f006002000e206e036014008203e01e00e006155010a00a0035f823c0fe05d82dc10007f038813c076037010007e7813005e02480f8076037010007c03a019b802000fe071036013c09a0308f02780bc03e01d808003e01d00779039019e0c906382ec14409d0490244109c4019f101c00ae04001c40c0030017807ff81f20f607803a01c00d806002e01000789781fc0dc06c035812807602af007403001700ae05602a414c0a40185c010007103701a009a030a804c00e00600290130080032016002df810007f03d01c40ce03e01bf5638181a80cc0649601c40ca03c01800b40553805c022009004001e00a00300138811e02f010403e01a00cf202d015804401900a8048014006a081d00e406502d015809803c01c00c80580220100074034012008002800d7004001d40e206e03280c25c06e01f00c005e023fc07c03d81a80cc06402d008b8814105701ec06002f010007c01dc409b04780ae038013008003e01ae204d80fe067017807c0337e04001fc0e606e01f71026c07f03380f807002f00b4b00e206501d80bc05b1807c83d81d00b804c01e00ea038010006402dbb0d5f30058022009004001a00a0030013901a80cc02d012808802400a00372035019805202501100480140069702b80e206b01f00ec06002f007420090018008002400c0048c0420130038014008003a01900b004000c0048c0420130038014008003201600a004000c004ac01e00c005a02a010007403400596047015803c01800b405402000e80680191e04f01fc09e03e017808003e01ad006682a41440a0049024411c08ce0068030016009e04e024411c08c0107c83c41dc0ec06802c33c144092048823c1094006002000fe04101e00dc041e807c03c01d40e406402d01580a8012,0x195d18d31894187c185917f517ac1787176216e5169b162a15c61594154a14981434139d136b12c6123c11d8116710dd10c710560fcc0f680eeb0e940e170db30d740d1d0cae0c570be80af50a9e0a5409f20981091008b9086f080b07c10729071106a2063305c4055304fc046403cc035c02d1026001f00173012a00e1007d0000)) else (if page < 12 then (0x3fc1f40f6077037817dfa0fa07a03b01b80bc8003f41f40f407602f29405a027013009600a9401a00600290130023401600910470230111e20ee07603a01a00b09601b006002d0150033a01b00d00648310111d00d8068032418c088d805c026412c0940446c02e014009904b0223401600a00488238111a00b0050024411c08ce106f03701b00d00504001c20de06c03401410007883b01d00d00584001e20ee07403401610007c83d01d00d805c4001fe0f6077037817dbc0be050027c12c08ede05f028013e09a0477602f015a0aa052023230098012808003200f003f1010007f03d01b80bc0410106b106a81fc0c205fbf02000fe07a030815c07c037e060f2011c7013806102d80ec04001d00a5f810007f03b01840b603e01dc7007601f00e8064019d00e072e05701c40ce03e01b80c005e02ae2024c083800a804001a008203e01e00e006002901300938812e03881ac07c03001780a65807103580f00760300168093f816e08003f81ac08203e01d80dc06002fbf03f810007f03b01b80d603e01dda00f007003481980c8048a083f816e08003f81ac07c03b01b80c005fec07e03c01dc0de06a03201580453a09601e807c03c01d80c005a024005f1026c05902b810404d8009802080f8070030010007403200f003f40376850416e08003f819007c03b01b80c005e02aa083f81760b705702000fe06e01f00ec06e030017803a5804d01e00c005a02a01247813c07f02b80f806e02000f806b601700a004c8258129d00dda071037819005f55005e01f0078013c81c20df06a033c125fc0c004001fc0ec06e02f010407c03c01c00c30015c080037010407c03c01c00c005e02a0075000fe06102080f00700300178082aa04b815c06e03380f80760300178038009f20e8070833c1920c60447101678004101f00f007003001780a804c0200076002b810006e02080f807803801800bc04c00e8e02700b804101d808003e01d00ccb807c03701800bc0540290077102000f106802b015004101780b4052020,0x172e16e5169c1652160815be1575152c14e214991450140713be1375132c12e31299124f120511bb1171112810df1096103f0fdb0f9c0f380f130eaf0e4b0e010de90d780d550cbe0c5a0bf60b6c0afb0aa40a1909a9092b08e1085707b006fe06a7063605ed05a105620519048203eb037a02ed0297028101f7016000ef008b0000) else (if page < 13 then (0x4b009a03b01780b405201d9701b807c03001780980171c02e00f004001d00a002e5807103600ec05e02d0124001fa0f4076038417609dff06782f813e09a04b023afc07f03d01d80e205e01f5780fc05f02d015809c01eb601f00da06a03201300590802400a002000900300121c04e00f004001e00a0035a00f00690330190090028a801c00a204e02601200217e04001fc0f407603700fad807c03801b40d40640264b80dc03e01800bc04c00e86013003801000680280096004001840bc0580280082c008003081780b805801058010006102e01600a00209601b007803001680a80492c01e00c005a02a01200325003801800a404c0240044b00d803c01800b404800cbf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f008003e01a0074b80dc03e01780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a3005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800cd0062828012208e042c001fa0f407582ec15b0007e83d01e20eb05dfc83d81ca0d806482e2000f907b03d01920b88003f41e80ec06e02ef7017809d04d02501190107f03f01e00e00607f03c01de0ea07302ba000fd07a03b01b80bce0060028413c09c04c6702b813c08f045021b10148094046022010bd00b80548298148088e805c02c01520a60447603701a00cd06202332815409a0470230117e00c005882b81580a8d8068032418c0c40445180ac04e024011c00dd00d00648318188088dc06803341940c40467c83d81e80e806c02e2000f907b03a01b00b8,0x1477142013c91372131b12c4126e121711c01169111210bb1064100d0fb60f5f0f080eb10e5a0e030dac0d550cfe0ca70c500bf90ba20b4b0af40a9d0a4609ef0998094108ea0893083c07e5078e073706e00697064d060305ba0570052604dd0493044a040003b7036e032502dc0293024a020101b8016f012500dc0093004a0000) else (0x23c07f03080f807602000f807402d0007e83d01c20db05deec009c7007802000e806803200ce820f207802b80e002ed600ce057013805d7004001fc0e206c034010405f1c02680f007602000e80640172c02680f005e02d01500a78811e020808003e01a00c803a3009802c010403a01900b4a015006801b80bc05a029a080ec06002d01000740171e03f816c07602000f805a3009802c00dc03e01d00cf1025c07103380f805e02de106782c013209104702325c04f01f00c005e02a0134a006e03001780b40520089401a00ca03801800a404d280388194070030014809a3804d01e008003a01a00a7c83241520a605202200512801b80c005a02901300225803c01800b405401d002ca009203801800a404c0248e02700b804100e806803329022009002800c004001632046013005801c008003c241e807c03c01d40c8054a081e80dc06c03581280554103b01b80d0067023009a8207403601a00ca0440125040f405e02e016c09401a8e017007602000f80740296003f81c40c20580278082fc07f03b01c40c204f01f47004a02000e803c017fa0f907b03c41d00b89401a0060029007801e3802d0100074034005b805682a414c0910447283341780ad0550233880ff07d03e41dc0deff075833c19a0bb056f3832416e0a90520222ec14009d04a02441171802c010403a01900470832417009904b0246ec07e03c01dc0cc0569600ec05e02d01480335013809804a82125c11e05b82b80dc03701800bc04001f00d003a000fe05c02080e006e0300100074034014ac040010407603801800bc05a02401000330013004101f00c004001d00c80580118006c02080ec07002f01680900410007c83c41d00d806802e01600a28f017807c037010007c034019e405a02b008803a015005001ac008003881840bc04d0100076fc07f03b01b80b604f01f00ee3004901c008003201600a4600c205701b8080032014,0x15ea1579152f151714c01474143513d1136d131612b2125b120411ad115610ff10a810520ffb0fa40f4d0ef60e9f0e490df20d9b0d440ced0c960c3f0be80b910b3a0ae30a8c0a3509de0987093d08f408aa0860081707ce0784073b06f206a9065f061605cc0582054604ae0424039a031d02ad023c01d80176011200ae00570000)))) else (if page < 16 then (if page < 15 then (0x1e40ee06a034019e0cd064827c12408e02776a03901a80cc06402d01580a9c40bf047810007f030816c07c02000ff102fc12e07f02000fe06701f00c005fda8d5e07203501980c97e07c83c81d00cf06482dc13e09204001fc0c205b01f00ef5881680ac054ae051027812407f030817c0a802ed6207f030817c0a974014409e049007be41ec0e806a83241712808003e41b00b803a80e00600290047101471c02e00f007602000f80740191e030816c07c03b010007c01dc08d5e0e0030817c0a801fe046af08c01840b403701000740320168e02700c205b01d808003a0198c01840aa037010007c0331e030816c07c03b010007c02d1e02f00f807602000f807402d1e03f818407c02000f806801d7e04001fc0e605e01f70836c1760a004e82525007103280e006002900471023c03e017808003e019005f0833c17c09f04b02478814104001fc0dc030017805ff41f20f60708360171c40a082a00d00300148080032008fd07c83a01c20d805c71023c07f02d808003e0198f02780fe06102080dc03e0190076ec02d01580a9ac41ae05a02a74007001a80cc0640307140720192e982b005974c150028bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04ec680ae0176860640122fd02b015002c0146ec08c01840b40370100064011c08d5e118030816806e02000c80238812808c01600600290100064011c401800bc05202000f806401741032816407803801900c005202600cce80d605b01f00f007600be205f825c0fe04001fc0ce03e01800bc04dc40bf047810007f02b808003f8008002c010407803700f80640291e030815c07c037010007c0351802c015406e02000f8067811abc0b405602a70236183540b4056dd81c40a081840b403e010007c03a01a,0x14ad142313bd133f12c1127511b61184111410d51096104d0fcf0fb90f550ef10e980e180db40d5d0cf90c950c310be70b9e0b470ae30a9a0a3609ed097c093308dc086b0839080707bb07960771074c0727070206dd06b80693066e0649062405ff05da059b053504c2045103ed036f0318028d022901b9015500fe00bf00800000) else (0x4781f80e003f81f007c02000f804fe41dc0e7067832416e0a6ba00a204c0063f81e40e003f01a80cc0640307102fc11e04001fc0b603e010007ee9028813c09c00f0073c814409e04c01a80cc06400f0062fc83c815c09803501980c802e00c4001f20e506c0324171e80c505e02e0164099042df81e00e004001fc0e607001f007eaa83c81e00a204e02480e001caaa0f207803801440920380182aa83c81e00a204f02480e001eaaa0f2078028813009203800631b15541e00ae05102480e002eed406a03301900b4013ed41c40bf04b81fc08003f81c40d406402d01580a803e01800beaa83f01580a204901f00591802c00e0040019009f903c00e407002d01580a80120050018009d000e405a02b015002400a0030012c008003f81840ae0500100066c008003081540a002000e8067b5169c14405a02b01539f83f01e40f003e01c2d383f01900a203e0123a01bb4047d041e40f005401c0051da80b405602a008f9f1bb7c01c80c005a02c81580a80480097e03e41e40f1070833c1980a004e824a000f907903841b80d006782801257e04001fc0dc06b02f00ec06ff20f207883841920b8050027c1255541fc0a805101f80515541fc0ae05101f805d5541f80ae05101f005dda8d5e06a03301925c07f03380f806e03001780abb5071026c07f035019007c038017804ff019c07c03501980c804eba00fc07c83c81c20bb05b828812407c00f0062c008003f81840b60580100076e8028813809200e4a009203801b80c005e0290124601f20e805b82600ee07501c00dc040019d5e0f203901a80cc064011002800c004d5e0e003001680ac054f907903681b209904955408c01600700370100064014008aaa0fe070028812407e0305a82aa83f813809203f0072aa83f814409804901f8031da8d5e02397013c07c03b01800bc05a026e046af009f0235781cfb51c0fe41e40f107503a41452803400e006e03001780a40494102e815407803801900928208003081780aa03c01c00c8048020,0x16f31682162c15fa1597152614da146a13f713ad135712e61280121a11b4114e10e8109c0fce0f750f2b0ea10e2e0dca0d660d1a0cce0c820c5d0c110bd20bba0b4b0ace0a5d09f90989093d08f108a5086608020782072c0692062e05ef058b05000480043403eb0378031f02c6026d024801e401bf019a0182013900d5007e0000)) else (if page < 17 then (0xd6068708f03e41e40e106682f013a09204880f804001f00b7400e204b825011807f030015c0a804f02000fc07102080c005e02000f0067a0155038812e09403f815c0a804c01f80e203e01c00c003e018e205040ae0410130080032014d606870e204001f20f2078834015a09c048810407802000f8074033c407f03f01f20f2078838415c0a904f82481235502320d0058028012206e02e013407c03c01b80bc05402000e805358197438812e08c03f01f20f2078838413e09c049024407c03001780a804001d00ceb034387102e00fe07e03e41e40e106c03341920c004f824812208804001c40d8030d601c408e03e41e40f1070827012204101e00b004001e00e8068033c407f03f01f20f207883841380990490247a01bb4c6c5d10e204b82500ae05401c40cc03e01c00c005fc409b019c0ae03e0130067880f907903841b40990488207c41d60bb05682901230007e03841a00cf06602f817609f04e0246000f907903841b80cf0500248123e40e106e835813a0928003e41e40e106682ec13a092048c001f20f207883b81a00ad0510246000f9079038419a09f04902440c1c408c03e41e40f1070827c12208102a8080033c4079027c13a092048f02357955023006102d015006e02000c803c015c409404600b004901800a4040019e203e41e40f1067832415a09904902475817443880f907903c412409102600b2c015004001c00de06102f017009802000c804001fc407c83c81e20cd0568248123c409b04600ec03e014809404001900b0053c81d80e606e034019e0cd06482881198d8ba20ec06682ec12202e0167c83c81e20e106e027c124091bf45d109402b015003701800980118d015c0a801b809f1b174415c0a801b809f44197438811e08c03e41bc0d706a034019e0cc050027412409101f008003e01900a4781f20f207083701a00cf05e028013a09201f008003e016e106682f014009d04a02474419742300fc07c83c81e20e106802e014009201b808003a01900b5540138034014009c680ae05600ec057c408f02780fe057010007c03be40e004e02480d40660320180039e40f006701c00d4066032013bc81e00c803801a80cc0640245d2051027013001c00c6b0067028813c09203f81840bfc00ce05701fc0e206f0305d2051027813001e00c555054028813009201400880315541c00ae05102480c002e01157f07e028813807c00e6b10700182d382a014409e014007bf81f20f007383801b00c906002e016e080f907a039c1b00c905c02df811abc0fe06102f8153e41bc0d7067832416e09fe203e41e40e1066832418a0a2050027c125d58e0607f03881bc0c91802b812406e02000c8022e815541f80e005102480f8060bf03f01c009e04001fc0f806a03301900b405602a00f8044012,0x1fb01eef1dfa1d2c1cc81bed1b551a7a196b185c178116f6163515de157a153114a6143513ec137b130a1299120111b7111d10ac102e0fae0f090ea50e1a0d9d0d370cd40c610c220bd60ac70a0809b208d70898085907f50785072206bf0673060d05b7056b0505049f0453042e03e20358030202b6026001d50189013200cc0000) else (if page < 18 then (0x38812e09403c81c00ae04f027412408003881980c003e01c00c005e0290084780ba05b01f00ec04001f00b5c025c12805e02b815a0a404882000e206701f00dc06002f014f101f20f207002b8138091030010405c02100c55409400e00600290130064014006e205040f403e01e008003e019005d0417809d04602000c205701f00dc04001f00cf1025c12807c83c815c09204881c40cc03e01c00c005201e00e0063c81580a204e02480d406603200b0039e40ac05102600d406603200b003128038819c0820370148093c013c0980380184082021b802000e2068033818409e030f2078028813809203801a80cc06400e4b80e206e01f00dc05e0290077f03f01f20f107083381980ae05602a4123c408003f01c20cf066027c1380918003e41e40f1068033c15a0a2048fc83c81e20e106782b4144091bf01c407e03e41e40f107082b814009d0490244059a00c905802b41440a0049024411d7e03880f9079024812202c0145f80e203e41e40ad0548248122028bf01c407c83c81c20a004c8248122028c705702a014fc407e03e41e40f007083341800a90500274124091e203fc1f20f2070824b5783800fe06002f815003f5500520190050027ab9ac758808f58804f880f907902b415209d0490244059c409b04b80ce03801800bc054016e203d817c0b8054827c10fc407c83c81cc0ad054827412409101658010007103081700b604f0107c83701aa0d006783341920a204902441115501760b805682a414c091005001b880ff07c83c81e2092aa811804c00e0060029013008003201600a002b880fe07c83c81c009204881f80c0041018f101f20f207882b415209204880a38814107402e01600a904c015c0820300100074032014ba01c4079027412401e0087102820fe079038015c09d04c02480fc06102080b8040010e203f81f20f204e026412407e00f00700217004001c40ce05001800bc053c40a083f81c00ae04c01f80c2041017008003fc409704a02300fe07903c015c09d04c024810007e02080c005202000f00438812e09404601fc0f2057027413009204001f80e204101800a404001e0087101fc0e005702b013c09804901f80c203001600a40415541fc0a204f02480fc01ee203e41e409d04c8248123c407c83c813e0990490247811abc23006102d00dc04001f00c8053a01bb4c681c405702a00e205c01e00bc04001d00c802eaa071025812808f046013c03e01e00e006002d014808003e019aa81c409704b023c11802080f006002f016808003e019aa81c40970478082030017808003e0190024a007003701800a4048019003f1025c11e02080c005e029010007c03200ee203f01f20f207803841980ad0548274124091d5c11e07c83c81c20cd05e027412409101f008003e016,0x1f921e9f1e3b1d6f1cd71c641bf31b5b1a821a051995193e18e81884180717a3171916a8163715d4152d14bd145713e4136413351290124611ed11ae1196117e116610f51084102d0faf0f4b0ec10e4e0e040d6a0cdf0c6e0bbc0b630aa40a1909b5091d082a07370685062c05d5057e04fe044a037c02c8023b01d7014c00b40000) else (0x38817009704a01fe0fc07c83c81e00d806a03241700b705702a013e07c030810405e029e203fc1f20f2078032415c0a804c024410006102c0104041c408e04601fe0fc079038015009f04e02600f806102c010405002000cf1025c0ff07c83c81a80c905e02b815009f02080c005e029e204702300fc07002b815009c03e00f005c02000cf101f80f005702a013009104001f008202000c7101fe0f907903c015c0a804f0260122041e203fc1fa0f9070027bf01c009e04c01f0082021e203fc1fa0f907002738814107e03c01c00c805401f00c003001000678107102820c8030816407c02000f80678814107e03c01900ae05401f008202e0100067b5071023c11c08c02700c2059020808003e019e203f01f20f0070032415c0a804f027412208002080b8040019dc05e0274134094048f101f80f007002b813008003e01600ac04101800bc04001f00cf102820fc07802f015c0a804c024410007c0208063f01e00e005702040f80410177e03c01c009804081f0082018e203f01e00e005702a013c09c04c02000f805a02c0104041c409704782300fc04e02600f805802080c005e02000f8067f01800ae04f027013008003e016008203c01b80bbf01e00a803e010406202fe203e412207da082f015c0ad04882000e206702080f806e03001780a7811abc38811e07001840b4054010007c01dc407c83c81c00a804e0244082028010807b880f907902c015a0a90490244059c407c83c815c09d049024405c02c014007b880f907903c01380910380184082021e203fc1f20f207303901bc0cfe203e41e40cd05682a41237483880f90790270122061020808403dc407c83c815c09d04881c4082031014007b1b07101f20f205702440e204101880a3880f907903c015c09d04881c00820310140063880f907902b813a09204880b805802800c4b80e206b01f00ec06002f0137101e40f005702481220700170078039c407c83c81e20ef07083381600ae056827c124067027812407003001780a6aa05040dc04f02480f807003701800bc053cfc1fc0f207801f80e1ac40d40660325d00e203e41e409c0488104042018e203e41e40f107082b414009d0490247f81c009e04e01f80c0041010dd20e203e41e409c049024403c01c00c7101f20f205702701240910170078038018aa81c402080f005e02900f8066e807101f20f2049024403c018,0x1b261a0c194d186717a81703166b15e01596154014f6145e13de134612ac11e0119710cb10260fc30f600ea10de20d3e0ce80cb80c060b790aee0a7d09f20974091008b9083907ae072e0696060b05a70529043603a9035d032b02b8023a01d7015700cc00660000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1203 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8429 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000000000000000100000000000000004100000000009205000001100200018041008000000010000002000000020000820000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8430 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8430 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8430 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8430 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8430 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8430 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8430 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8430 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8430 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8430 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8430 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8430 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8430 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8430 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8430 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8430 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8430 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8430 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 51, refAt (1152+i.val)<8430 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1203) : refAt i<8430 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_14 : i<896
    · by_cases he9_11 : i<704
      · by_cases he9_10 : i<640
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8430, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1203) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8430, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1203
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x970060c026c018301170060c04cc018301510060c2534018309370060c0764018301a10060c03040347045d00d1c0be40347036700d1c1c34128901a1825780686096601a1804480686080e01a1820480686096a01a1823580686011601a1809980686012a01a18255806860f1201a181d380686063201a1838680686129e094480a8c12bc02a304b300a8c022402a3040700a8c102402a304b500a8c11ac02a3008b00a8c04cc02a3011700a8c026c02a3009700a8c025402a3093500a8c256c02a3014900a8c252402a301d900a8c05440343036100d0c0be40343036700d0c00640343010502b140546126a015182578054609660151804480546080e0151820480546096a015182358054601160151804b8054601360151808b8054612b6015184a48054603b20151849b805460292015183108054608a60151825880546089e015182c5805460342015180a88068e08ce01a3821f8068e034601b182ed806c6089a01b1810c806c603f2078480d0c12bc0343004700d0c24d4034304b300d0c02240343040700d0c1024034304b500d0c11ac0343008b00d0c025c0343009b00d0c045c034301d900d0c24dc0343013300d0c256c0343014900d0c1884034301e900d0c12c40343044f00d0c1d9c0343055100d0c082c034300bd00d0c02fc0343071300d0c1fbc0343081100d0c1cdc0343045f00d0c086c034301a100d8c1f34036303c100d8c1c3c099901a1825780686096601a1804480686080e01a1820480686096a01a1823580686011601a1809980686013601a1804b80686012201a18255806860b7a01a180d0806c6113601b18082806c60fba01b1808f806c6019605ce80d0c12bc0343004700d0c12cc0343008900d0c101c0343040900d0c12d40343046b00d0c022c0343013300d0c02740343009b00d0c0254034304ab00d0c15440343001900d0c1d340343088500d0c1d640343007d00d0c15140343001100d0c1f74034307c500d0c10bc0343024b027840546095e01518259805460112015182038054608120151825a8054608d6015180458054602660151804a80546126a015180a880686065201a181e0806860e1a094480a8c12bc02a304b300a8c022402a3040700a8c102402a304b500a8c11ac02a3008b00a8c024402a3009700a8c1c5c02a3004700a8c027402a3062100a8c114c02a305bd00a8c24d402a301e900a8c12c402a3044f00a8c154402a3024300a8c100c02a301eb00a8c008402a3078500a8c01f402a3021900a8c088c02a3060100a8c068402a3045900a8c0544036301b104a34090e095e024382598090e0112024382038090e08120243825a8090e08d6024380458090e01360243804b8090e0122024382de8090e0e160243831c8090e11360243808281d22036304af00d8c12cc0363008900d8c101c0363040900d8c12d40363046b00d8c022c036300dd00d8c02740363020f00d8c06c40487065b0121c19640487056d0121c02d404870945018e405260b7a0149849a805261196014984ac8052603ea014984298052612a601498255805260f12014982bd805260952014982528052609420149824e805260932014980a48090e12460243814a8090e007e02de80a4c16f4029308cb00a4c25640293085300a4c254c029304af00a4c12cc0293008900a4c10240293040700a4c12d40293046b00a4c24d4029301490121c08ac0487093f0121c2504048709370121c023c048700930121c0244048700970121c026c048703a50121c111c0487024304a84111e0962044780e78111e089e044783138111e088e060b82338257a074b035d01d2c04e406c1014982de805261196014984ac8052610a6014984a980526095e014982598052601120149820480526080e0149825a8052608d60149849a805260116014980498052601220149804b8052601360149808b8052612b6014984ae8052603b2014980a480e96048603a581a980e96018209608121c24dc048704ab0121c1e240487057b0121c12a4048705bd0121c12cc048704090121c1d9c048704af0121c1174048702d50121c12f40487071f0121c1f2c048703a50121c0e8c048702430305c08a40c17075d0305c127c0c1704a70305c12540c1704bb0305c031c0c1705210305c1c640c1704c50305c223c118d045d80608213a045304ab0114c1e24045304b30114c12bc045302d50114c1c7c045303e50114c1d74045304a70114c1a040e0901d9849b80766095601d983c480766095e01d9825980766011201d9820380766096a01d981d98076609aa01d981db8076606ba01d982dc807660a4201d9825d80766008e01d98253807660dae01d98251807660e7201d9824f8076611d601d982df80766105a01d980fc8076608a208fa80a4c24d4029305bd00a4c232c0293095900a4c214c0293095300a4c256c029304af00a4c12cc0293008900a4c101c0293040900a4c12d40293046b00a4c022c0293009300a4c12ac0293078900a4c258c029300bd00a4c02fc0293014900ecc0adc03b3072500ecc1d7403b3049b00ecc1c1403b3049f00ecc129c09450149825880526089e014980e78052604160149831480526017e0149805e805260b7a014984658052612a601498259805260812014982578052601120149820380526096a0149823580526011601498049805260122014984ae80526126e0149808b80526013a0149804d80526012e014980bb80526045201498112805260ece014982c5805260aa201498023805260e26014984b28052608ce014983b580526101e0149810c8052608be014983c2805260dd2014983a2805260436014980ec8052603f2014982018052607e2014981fc8052603c6014980008052600460149803e80526085e014982d6805260aee0149833e8052603fe01498457805260fb60149822880526089a014980b98052608ba014982208052608fa014980a48182e02da060b84678182e0c16096781038259e0c8a096781238259e05ca096783ae81f5a12cb04b104b2c113c12c9) (ReplayFast.packedGroup 3 0x18100d1c18640c5d01a1825780686096601a1804480686080e01a1820480686096a01a1823580686011601a1809980686012a01a180488068602b201a1822980686126a01a18255806860f1201a182bd80686095201a182de80686096201a1839080686073201a181cf80686062601a1824f806860e1a01a183a0806860ab601a1800c80686094601a1837a8068610fe01a1841a80686094e01a180d98068610ba01a18382806860b2e01a181f4820da018301490060c24d4018300c100d0c0544034303bb00d0c04d407650151809b80546027203c08060c0524018304af0060c12cc018300890060c1024018304070060c12d40183046b0060c24d40183008b0060c256c018300910060c02540183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4af00bdc011c02f7019b00bdc069c02f7015900bdc12d402f7045300bdc16f402f704b300bdc022402f7040700bdc12c402f7044f00bdc154402f7040300bdc07ac02f7002100bdc1e1402f7083300bdc1d4402f706a300bdc01f402f7021900bdc088c02f705ef00bdc17b402f7062900bdc1dac02f7057900bdc116402f7045700bdc05ec0303) (ReplayFast.packedGroup 0 0xbdc078c02f7))))
def a0 : List (Nat × Nat) := [(96,0x3880fc07c83c81e00e005702a013c09d04c0244082020), (164,0x3880ff07c83c81e00ae0540260122041), (168,0x3f81f80f004081f00c2041), (189,0x38813609403e41e40e106482b813c09d048810406002f014806402a009), (208,0x1c407f03f01f20f207803841a00ae04f027412208002080b8040019), (236,0xe205c025c12807e03c81e00e005702a012208003e018008202f), (276,0xe204702300fc06402700f806102a0120040019), (289,0x1c407f03c815c09d04c02000e205802080c005e0290100064028010), (558,0x1c409404600c204901800a4040019)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f100bdc19ec02f706f900bdc0e3402f7020f00bdc079402f7080900bdc21bc02f7021d030840306029200c1825780306096600c1804480306081200c1820380306096a00c1823580306126a00c18112803060182017b80bd806ce02a201b380c0806ce034601b3849b806ce011e01b38049806ce012201b3804a806ce013601b3804e806ce06ca01b38023806ce040601b3809a806ce065201b381de806ce048e01b38172806ce003201b3849d806ce105601b38372806ce07ca01b382c2806ce0d0601b3820781f0202f704af00bdc12cc02f7008900bdc102402f7040700bdc12d402f7046b00bdc022c02f7095b00bdc024c02f7009100bdc025402f7009b00bdc027402f7017b00d9c24dc036701b30121c084c048703650121c011c0487024301d1c080c0747032901d1c0ef40747024701d1c0b940747001901d1c24ec0747082b01d1c1b94074703e501d1c16140747068301d1c103c0f810365825780d96080e0365825980d96056e0365817c80d960476036581b280e8e06ce03a381f280e8e0b0a03a3837180e8e003203a3841580e8e0dca03a3820780e8e0d0607c08121c12bc048704b30121c0224048704070121c1024048704b50121c11ac0487008b0121c04cc0487009d0121c026c048700970121c0254048700910121c024c048704ab0121c12c4048700470121c16e4048706d70121c080c048707790121c0414048707ad0121c1d24048705a30121c14cc0487067d0121c14a4048705450121c13f4048705d104434080e095e020382598080e0112020381e18080e0926020381988080e05da0203825c8080e00320203849d8080e0b0a020383e18080e0b52020382078080e11fa073c80d9c24dc036704af00d9c12cc0367008900d9c101c0367040900d9c12d40367046b00d9c022c0367013300d9c045c0367009b00d9c025c0367009500d9c02440367009300d9c256c036704ab00d9c1e240367057b00d9c12a4036704a500d9c1284036705bd00d9c1d9c036704b100d9c0764036701ad00d9c0aac0367076d00d9c08dc0367033100d9c0be4036702f100d9c0f940367075d00d9c20e40367077900d9c16d40367068100d9c24f4036700bf00d9c0ca4036706d70400406b6095601ad84a5824ea02f704af00bdc12cc02f7008900bdc101c02f7040900bdc12d402f7046b00bdc022c02f7013300bdc025402f7009100bdc024c02f704ab00bdc0b4402f7024100bdc0e7c02f7039d00bdc0c4c02f7093900bdc253402f7058500bdc1c3402f707f700bdc252c02f7020300bdc103c0f8100c180a4803060b7a00c1849a803060182017b80ac805ee02f601ad8115806b6030201ad80d1806b6048601ad80ca806b610be01ad80d9806b6035a03a382cb80e8e091205e08121c12bc048704b30121c0224048704090121c101c048704b50121c11ac048709370121c023c0487009b0121c0254048701b10121c04d4048703290121c0d84048703ab0121c0054110901b18257806c6096601b18044806c6081201b18203806c6096a01b18235806c6011e01b1804d806c6012a01b181b3806c6066201b181d7806c6002a088480d1c0e640347013501cf4060605460181809a80a6a02f7014900bdc12bc02f704b300bdc022402f7040900bdc101c02f704b500bdc11ac02f7093500bdc12c402f7008b00bdc256c02f7009100bdc025402f7013300bdc05ec0303094d00c0c24dc0303018100d1c0d84034702f900d1c0cd40347023b00d1c0d940347036700d1c0d4c0347001900d1c1d340347070d00d1c1d040347010500d1c1a0c034705a300d1c00440a71018184ad80606095e01818259806060112018182038060608120181825a8060608d60181804580606129a0181849b80606012e0181804880606030201a381948068e074601a3800c8068e0f4601a3820181a0a030304af00c0c011c030304b300c0c02240303040700c0c1024030304b500c0c11ac0303008b00c0c025c030306d700c0405ee095e017b8259805ee0112017b8203805ee0812017b825a805ee08d6017b8045805ee0266017b804a805ee0122017b849a805ee12b6017b8060805ee02b2017b8229805ee0956017b83c4805ee0af6017b8254805ee0292017b82de805ee0962017b80cd805ee0342017b849b805ee02f601a381b08068e05f201a383928068e066a01a3811d8068e06ca01a381b38068e003201a383a68068e093601a383868068e0e8201a382ad8068e020a01a3824f8068e06ae01a382d18068e094601a3841a8068e002201a3843f8068e036601a3842e8068e0a7201a382cb820da02f7093500bdc052402f700c100bdc256c02f7019b00bdc068402f7093700bdc12bc02f704b300bdc022402f7040700bdc102402f704b500bdc11ac02f7008b00bdc027402f7009b00bdc025402f7055100bdc12c402f7004700bdc05ec0347071300d1c06040347032900d1c0d14034703c100d1c0ef40347024700d1c00640347074d00d1c2214034705af00d1c14ac0347054500d1c004409f9018182578060609660181804480606080e0181820480606096a01818235806060116018180998060601360181804b80606012201818229806060956018182de8060603d2018182dc80606030201a384538068e113601a3824b8068e0ef201a3824d8068e0f6201a3824f8068e094e04a280c0c12bc030304b300c0c02240303040700c0c1024030304b500c0c11ac0303008b00c0c026c030305b900c0c011c0303009d00c0c0254030304ab00c0c15440303001900c0c1d340303088500c0c01f40303054500c0c00440303042f00c0c06040347052b00d1c0414034707ad00d1c14cc09f90181804d80606095e01818259806060112018182dc806060496018181a48060609fa01818370806061266038480bdc066c02f701a100bdc12bc02f704b300bdc022402f7040700bdc102402f704b500bdc11ac02f7008b00bdc027402f7009700bdc024402f7093500bdc07a402f7071700bdc05ec0303070b00c0c090c0651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17b8045805ee0266017b804b805ee0122017b8049805ee0b7a017b8429805ee126a017b8255805ee0962017b8168805ee0e42017b81cc805ee073e017b81ce805ee069e017b84a6805ee12ba017b81f2805ee093e017b8039805ee0976017b8251805ee094e017b8290805ee02f6019b831b8066e0e8a019b83a78066e00f6019b80708066e0afa019b807d816ca02f7072100bdc127c02f704a300bdc055c02f7019b00bdc069c02f7007300bdc24d402f705bd00bdc214c02f702d100bdc0f9402f7076700bdc1ecc02f704af00bdc12cc02f7008900bdc101c02f7040900bdc12d402f7046b00bdc022c02f7011700bdc024c02f704ab00bdc1e2402f7057b00bdc078c02f708c700bdc00a402f7) (ReplayFast.packedGroup 2 0x33704b300cdc12bc0337024b00cdc0f0c0337049300cdc0d24033702ed00cdc12e4033703e500cdc1d74033707c300cdc1a040337073d00cdc1c6c033700c700cdc1f44033700bf00cdc00040337000300cdc19ec033700b300cdc196c033704ed0338405ee095e017b8259805ee0112017b8203805ee0812017b825a805ee08d6))))
def a1 : List (Nat × Nat) := [(96,0xe203f01f20f207802b815009e04c0244082020), (189,0x7101fc0fc07c83c81e00ae054027c12208002080b8040019), (192,0x7f03f01e009804081f0082018), (205,0x38816008e04601fc0fc079027010007e03e01c40c203c014808003c019), (209,0x7f03f01e00ae04081f008202e), (214,0xe204b823c11c08c03f013809803e0184082030017808003e019), (216,0x1c407f03f019c0a804f01f80f804101800bc040019), (257,0xe204d825c11e08e04601fc0fc079027813809803f01f00820300178098040019), (434,0x1c408f04702300fe07e02a013c09c04c01f00f006002080a0040019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d701d5c19f40757007d01d5c00440757008101d5c243c0757054101d5c1e7c0757022301d5c11ec075704a901d5c0fe4075700d501d5c1e8c075704d501d5c12f4075701a703a34097e0136025f804b8097e0b7a025f82578097e0966025f80448097e080e025f83b38097e095a025f81508097e0f26025f812f80eae0976087a81b0c12bc06c304b301b0c022406c3040701b0c102406c304b501b0c11ac06c3008b01b0c04cc06c3009501b0c1d9c06c307fb01b0c125c06c3046301b0c16f406c304b101b0c113c06c3028301b0c138406c3026501b0c0a1c06c3025901b0c12dc06c304a101b0c1c3406c307f701b0c129406c304a901b0c1dcc06c3020901b0c076406c300d501b0c205406c301df01b0c1bf406c3048901b0c116406c301d303a3407660af601d9803980766095e01d9825980766011201d9820380766081201d9825a8076608d601d9804580766026601d9804b80766012a01d980bd807660dae01d98403807660b2a01d983dd807660232090e80bdc12c402f704af00bdc01e402f7007700bdc12d402f704b300bdc11ec02f70085033940306029200c182de80306126a00c18060805ee02f601d984298076603b2036180c080d86007e0361817680d86026a02e480ecc16f403b3017b00ecc214c03b304ab00ecc1e2403b3057b00ecc12a403b304a500ecc128403b304af00ecc12cc03b3008900ecc102403b3040700ecc12d403b3046b00ecc1d9c03b304b100ecc076406c3003f01b0c0bb406c302e501b0c1e9406c302d101b0c0adc06c3006d01b0c125c06c3083901b0c023406c305b501b0c126c06c3009701b0c026c06c3013301b0c127c06c306d701b0c1de406c304a301b0c1ec4094d01d98255807660f1201d982bd80766095201d9825280766094201d9825780766096601d9804480766081201d9820380766096a01d98235807660ece01d9825880766054601d9814d807660ff601d981428076604d601d980828076600da01d9841c80766011a01d982da80766012e01d9804d80766026601d984a1807660dae01d983bc807660aee01d982288076600a208ec80bdc05ec03b3018100ecc00ec03b3032900ecc04d40661017b8255805ee0f12017b82bd805ee0952017b8252805ee0942017b82de805ee095e017b8259805ee0112017b8204805ee080e017b825a805ee08d6017b83b3805ee0962017b80bd80766007601d983b680766062601d9819480766066201d9817c80766092e01d9841c80766126e01d9824d80766011a01d982da80766093e01d9804b80766013601d9809980766094601d9836b807660ef201d983d88129a02f704af00bdc12cc02f7008900bdc102402f7040700bdc12d402f7046b00bdc0a6c02f7028500bdc097402f7006d00bdc00e402f7008d00bdc095402f7045304a140306029200c1849a80306095e00c18060805ee02f601d980c080766034601d9849b8076603b20361802380d8606c203ab809a80d9a03b304af00ecc12cc03b3008900ecc102403b3040700ecc12d403b3046b00ecc023c03b3009b00ecc024c03b3093500ecc054403b3022b00ecc16f403b3085300ecc06cc03b3013500ecc1f3403b302e500ecc0ecc03b307c300ecc0f9403b3085700ecc148403b308df00ecc1ca403b3072300ecc1b5403b30081036e406ce095e01b38259806ce011201b38204806ce080e01b3825a806ce08d601b38047806ce013601b38049806ce0b7a01b38429806ce126a01b38176806ce077601b381f2806ce10ae01b3846f806ce075201b381d7806ce0daa01b3804081b7202f705bd00bdc030402f7085300bdc24d402f704ab00bdc052402f704af00bdc12cc02f7008900bdc102402f7040700bdc12d402f7046b00bdc089402f7055100bdc12c402f7008b00bdc256c02f7009b00bdc045c02f7013300bdc05ec0367093700d9c06cc03b302b700ecc0d8403b3072500ecc0d9c03b3049b00ecc1de403b305b500ecc041403b3049f00ecc128c03b304a700ecc1ec403b3053500ecc15fc03b3042900ecc10940de501b3849b806ce095e01b38259806ce011201b38203806ce081201b3825a806ce08d601b38045806ce022e01b3804f806ce013a01b3804d806ce012e01b38048806ce012601b384ad806ce096201b380ba806ce0b7a01b38429806ce0ece01b38023806ce036601d983e680766068a01d981e080766048e01d98172807660f8601d981f2807660a4201d9843c80766094e01d9825180766093e01d9824d80766092e01d9826b80766092a01d9826280766074601d980ec80eae074a03ab80f680eae0e9203ab83a580eae021a072281d2c0f94074b04af01d2c011c074b04b301d2c0224074b040901d2c101c074b055101d2c01f4074b08af01d2c015c074b067d01d2c00a4074b0129023f40e8e07ca03a3825980e8e095e03a383ae80e8e0e7a03a3838d80e8e018e03a3833d8231a036704af00d9c011c0367093700d9c12cc0367008900d9c101c0367040900d9c12d40367046b00d9c022c0367011700d9c03740367009d00d9c026c0367009700d9c02440367009300d9c256c036704b100d9c05d4036705bd00d9c214c036701f500d9c12ac0367076700d9c16e4036706d700d9c06cc0747024b01d1c0f0c0747049301d1c0d24074702ed01d1c066c074704b901d1c0f94074701d901d1c1f0c0747087901d1c1484074704a701d1c128c0747049f01d1c126c0747049701d1c135c0747049501d1c13140747024301d1c07b40747001b01d1c1d2c074708f701d1c0ebc07470107033e4090e095e024380238090e0966024380448090e080e024382a88090e00fa024384578090e0446024382d6819f2036704af00d9c12cc0367008900d9c101c0367040900d9c12d40367046b00d9c022c0367009700d9c011c036706d700d9c026c036705b900d9c04cc0367009d00d9c0244036704b100d9c1de40367010500d9c1eb40367074900d9c168c0367053300d9c19f40367052900d9c1514036704fd00d9c1744110d) (ReplayFast.packedGroup 3 0x54101ddc046c077707f701ddc00440777078d01ddc1c140777068901ddc146c07770783035d40ebe095e03af825980ebe011203af820380ebe081203af825a80ebe08d603af804580ebe013603af803680ebe020a03af829980ebe026603af808b80ebe012a03af82b880ebe0ece03af83fd80ebe0b7a03af82a880ebe09ba03af840980ebe103603af824e80ebe0e1a03af83fb80ebe0b3203af825080ebe094a03af825480ebe0ee603af848780ebe07de03af829a80ebe080204e281d5c12dc075704af01d5c12cc0757008901d5c01b40757010501d5c14cc075704a301d5c129c0757052101d5c16f40757040701d5c12c40757044f01d5c1544075704b501d5c011c075708f101d5c15dc0757))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d012fc026c04bf0097012fc025404bf0093012fc1d9c04bf07fb012fc125c04bf049b012fc127c04bf04a3012fc129c04bf0551012fc12c404bf0361012fc01b404bf025f01d5c0414075705b501d5c1de40757053301d5c14a40757074901d5c168c075704b701d5c0ebc0757004701d5c0eac077706d701ddc19f40777007d01ddc1fcc0777) (ReplayFast.packedGroup 1 0x12fc12bc04bf04b3012fc022404bf0407012fc102404bf04b5012fc11ac04bf008b012fc04cc04bf))))
def a2 : List (Nat × Nat) := [(96,0x3880fc07c83c81e00ae0540260122041), (189,0x38817e08f01fc0e205e01f009c04001f), (217,0xe204001fc0fc07c83c813e09103f01800820300178098040019), (236,0x3ab1ac43880fe04001fc0e205e02080a404001f), (289,0x2aa071026c12e08c02600fc07803501900ac04101800bc052022010006402c014), (303,0x7101fc0fd07c83c815c0a804f02601220800388104040018), (465,0x6ec2aa071023811804e01840ac03c014808003a019), (466,0x2aa0710274136097046013007f02080c005e0290100074032016)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3af837e80ebe09120746813ec101c04fb076f013ec0fb404fb00c7034a409b60966026d8257809b60112026d8203809b60812026d825a809b608d6026d8045809b60132026d8292809b603ce026d804d809b600da026d8082809b60a66026d8258809b602ea026d8099809b60b7a026d80f4809b60aa2026d803c809b6009a026d8327809b60cca026d8108809b6044e026d8042809b6023e026d8136809f6102a027d80ab809f603be027d82eb809f6090a027d80a58121a04db01330136c193c04db01170136c14d404db05290136c024c04db03ab0136c033404db04030136c1ad404db06d5029b405f6095e017d8259805f60112017d8203805f60812017d825a805f608d6017d8045805f60266017d8082805f60a52017d825b805f600da017d83a4805f6013a017d804d805f6012e017d8290805f608c6017d82de805f60962017d8227805f60aa2017d8023805f611e2017d82bb805f60dae017d803e805f60102017d8041805f60a82017d8111805f60b9e017d80b9805f609aa017d80ef805f60dfa017d824481d1a02e7040700b9c203402e703ed00b9c031c0d29016180368058601360161804b805860ece016183fd80586092e0161824d80586093e0161825180586094e016182578058609660161804480586080e016182568058604da01618023805860b720161836b805860f620161837080586126602768079c097c01e704af0079c12cc01e700890079c101c01e704090079c12d401e7046b0079c022c01e701170079c025c01e707670079c1fec01e704970079c030401e704630079c052401e705bd0079c12c401e7044f0079c0a0c01e704e10079c099401e702870079c12dc01e704a10079c01cc01e704a50079c12a401e7057b0079c03cc02c306d700b0c201c02c3016100b9c084c02e701df00b9c1bf402e7085700b9c122402e7027b00b9c1d0c02e7021902a34058605060161825b805860ece016183fd80586092e0161827080586094201618252805860952016182bd805860292016181438058604ca0161803980586095e01618259805860112016182038058608120161825a8058608d60161804580586012e016180608058604be01618079805860dae01618403805860b7a016184298058603ea016184828058602660161808b8058604fe016180b0805ce11d601738070805ce0a860173808c805ce080601738322805ce010a01738327805ce01ae069480b0c09fc02c3028300b0c12dc02c3076700b0c1fec02c3049700b0c138402c304a100b0c129402c304a900b0c15ec02c3014900b0c0a1c02c3026500b0c01cc02c304af00b0c12cc02c3008900b0c101c02c3040900b0c12d402c3046b00b0c022c02c3009700b0c030402c3025f00b0c03cc02c306d700b0c201c02c305bd00b0c214c02c301f500b0c241402c304b100b0c05d402c3013300b0c045c02c300dd00b0c024c02c3045500b0c118c02c3044f00b0c162c02c3036100b0c243c02c3022300b0c086c02c307bb00b0c084402c3076f00b0c173402c300d100b0c0fb402c300c700b0c09f402c3063300b0c18c402c3014700b0c07c402c301e500b0c15bc02c3014b00b0c116402c301d700b0c05cc02c3016100bec07e402fb044d00bec1a6402fb043700bec10d402fb017d01d7c191c075f054701d7c0874075f027b01d7c06bc0bf9017d813e805f604fe017d8112805f60432017d8074805f60a9a017d813c805f60416017d80c9805f60c0e017d832c805f602fa03af830f80eba02c304b500b0c075c02c3007300b0c12bc02c304b300b0c022402c3040700b0c102402c3046b00b0c022c02c300dd00b0c026402c3009700b0c115402c3055100b0c1b3402c3065300b0c16dc02c304e300b0c09e402c301e300b0c09bc02c3041100b0c064c02c3065900b0c17d402c300b500b0c05840777027b01ddc06bc0bf900f383b3803ce0ff600f3824b803ce09c200f38250803ce094a00f38254803ce00e600f38141803ce096e00f38143803ce096200f3825a803ce02ea00f38257803ce096600f38044803ce080e00f38204803ce08d600f38045803ce026600f3808b803ce012e00f38231803ce0b7a00f38227803ce00f200f38025803ce06c200f381fd803ce01ca00f383a7803ce03c600f381dd803ce102a00f380ef803ce0dfa00f3842b803ce091200f3813d803ce0e8e00f3807980fbe0aae03ef80b580fbe0e96027c81ddc1d9c077707fb01ddc125c077704e101ddc1284077704a501ddc12a4077705bd01ddc214c077701f501ddc2414077704af01ddc12cc0777008901ddc101c0777040901ddc12d40777046b01ddc022c0777013301ddc045c077700dd01ddc11540777046301ddc1544077706b701ddc0eac0777021f01ddc0ebc0777046f01ddc08740777042701ddc138c077703ed01ddc1dbc0777067301ddc11e40777022701ddc083c0bf903af813e80ebe028e03af810380ebe016e03af805a80ebe04f203af813d80ebe0efe03af80db822d20757013301d5c045c0757053501d5c193c075704e301d5c0fb40edd036182bd80d86100e036182d98243a04bf04af012fc12cc04bf0089012fc101c04bf0409012fc12d404bf046b012fc022c04bf0133012fc026c04bf0097012fc025404bf0767012fc1fec04bf0497012fc126c04bf049f012fc128c04bf04a7012fc148404bf00c1012fc115404bf0463012fc052404bf05bd012fc12c404bf044f012fc162c04bf0551012fc097c06c307e301b0c0a6406c3028101b0c0a7406c3026901b0c096c06c304b701b0c011c06c3006b01b0c1c3406c307f701b0c130406c3070f01b0c16d406c305c101b0c15f406c3057b01b0c1c1406c3021501b0c0fec06c306d901b0c10cc06c304a901b0c1e8c06c3065301b0c086406c3042101b0c138c06c304bd01b0c078c06c3068f01b0c07ac06c303ed01b0c0f3c06c3027301b0c113406c3025301b0c166406c3044501b0c161c06c3048f01b0c043406c300d501b0c0a3406c3029101b0c154c0b19) (ReplayFast.packedGroup 3 0xb98333802e6017205168116c12d4045b04b30116c12bc045b05770116c020c0c9900f382de803ce04be00f38429803ce03ea00f38257803ce096600f38044803ce080e00f38204803ce096a00f38235803ce011600f38099803ce013a00f3804d803ce0ece00f383fd803ce092e00f3824d803ce093e00f38251803ce094e00f38060803ce08aa00f38231803ce029200f38258803ce089e00f382a8803ce01e6022d8036808b602c2022d8082808b60b6a022d83bc808b60e92022d82d1808b602fa022d826e808b6045a03af812680ebe093a03af825080ebe094a03af825480ebe121e03af813680ebe08ea03af803e80ebe010203af804180ebe044603af82e780ebe04fa03af840a80ebe03be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb98035802e6095e00b98023802e6096600b98044802e6080e00b98204802e6096a00b98235802e6011600b98099802e601ba00b9804e802e6013600b98251802e6094e00b982de802e60aa200b98258802e6101a00b98116802e6021a00b98146802e60eea00b98382802e6023600b982d4802e600fa00b9832d802e60cba00b981e9802e60192) (ReplayFast.packedGroup 1 0xb983b3802e60ff600b9824b802e6093600b9824f802e6053200b9825b802e6098200b982e0802e60af600b98254802e6097a))))
def a3 : List (Nat × Nat) := [(92,0x3880f907903c01d009f04c02000fe070030815009004101780a404001d00c0040012004), (121,0x1c407c83c81e00ae05402601220800388104040018), (176,0x38814107f02f015c0a804c024410007e038810405e018), (185,0x3811abc10007f030817c082037018008003a01a), (190,0xd5e1c407e83e41e40ae04882000fe071035019808202f014808003c018), (278,0x7102fc12e04001fc0dc05e01f00c005e029), (303,0x1c407c83c81e00ae05402781300910400104040018), (310,0xd621c407e83e41e409f04882000fe071032810405e027010007402400f), (318,0x1ac410007f030817c082037018008003a01a), (432,0x3ab1ac42fc0fe04001fc0ec071033019007c03b), (469,0x358850410007f03b01c40dc06503080f807803801900c004801d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18783a98061e02f60187807d8061e01fe0187825b8061e0dae05408088c12bc022304b30088c0224022304070088c1024022304b50088c11ac0223008b0088c0244022300970088c01cc0223045d0088c04cc022309350088c1d9c022305510088c12c4022301b50088c0c1c022300f70088c0854022303fb0088c0394022306d70088c07ec022300770088c01e4022306b70088c0c2c022301930088c07640223021f0088c1ff40223045f0088c0444030f076f00c3c0fa4030f00bf031c40446095e01118259804460112011182038044608120111825a8044608d6011180458044602660111835b804460616011182e2804460ece011182de804460eda0111824b8044609c20111825080446094a0111806e80446013201118048804460aa2011183c0804460ce6011183b9804460106011183e980446017a01118340804460a7e011180888061e016a0187832d8061e080a0187817e8061e0d7e018783958061e041e018780a18061e0af2018780c38181203b3011700ecc14d403b3059500ecc138c03b303e903b7403de118a00f782bd803de095e00f78259803de011200f78203803de081200f7825a803de08d600f78045803de012200f7804b803de00e600f7822e803de026600f7808b803de013a00f782a8803de100e00f78025803de039600f7820d803de11d600f78070803de023200f78433803de0d8200f78473803de07ee00f782a3803de0c8e00f7803e803de07b600f78304803de01ee066e80e5c23140397057b00e5c201c039704af00e5c12cc0397008900e5c101c0397040900e5c12d40397046b00e5c022c0397013300e5c0244039704b100e5c0d840397090f00e5c01ec039707bb00e5c1dbc039703e900e5c02fc0c71004b84628012e0966004b82588012e095e004b803c8012e0096036080dac2314036b00d500ec4052e0e42014b824f8052e0946014b82538052e0a42014b80488052e0126014b82318052e0b7a014b82598052e0812014b82588052e089e014b83b38052e096a014b82568052e0f6a014b83c48052e0af6014b80a5806d610a601b58169806d602c201b5826a806d603be01b5837e806d610ae01b58244806d6098e01b583a1806d60de201b5810c806d6118e074480b0c0f9402c304b300b0c12bc02c3075d00b0c1c6402c3068100b0c1c1402c308c700b0c031c0cf5014b83b38052e0f6a014b804c8052e012e014b804a8052e0122014b825a8052e08aa014b82318052e0b7a014b82578052e0966014b80448052e0812014b82038052e0962014b82278052e062a014b84468052e06da014b805c8052e03be014b837e8052e0c5a014b82448052e0e8e014b80e88052e03a6014b822f8052e090e014b80e581872017304ad005cc1e2401730721005cc127c017304a3005cc129c01730521005cc227c09a900358060800d60292003582de800d6095e00358259800d6011200358204800d6080e0035825a800d608d600358258800d6089e003583b3800d60ff60035824b800d609360035824f800d6094600358253800d60a420035805c800d6006a014b814c8052e0502014b814e8052e04d2014b825b8052e008e014b80358052e0982014b80468052e0b6a014b82e08052e012e014b804d8052e0266014b82bd8052e0ef2014b82548052e0afa014b81fd8052e0db2014b83d18052e0432014b825e8052e01e6014b826a8052e1252014b8429823a201e701a703a1400d60ece003583fd800d6096a0035822a800d608c6003582de800d6095e00358259800d6011200358204800d6080e00358235800d6096200358227800d601e600358036800d6011a0035804c800d6013600358099800d602c2003583bc800d6020a003582da800d60b460035801a8052e09ba014b83998052e093a014b82508052e094a014b82548052e121e014b810a8052e0a4a014b81318052e029601b5840e806d610a601b58497806d603be01b5837e806d60c5a01b58244806d608be01b580e881d1a029701f700a5c00f40297003900a5c00540297081500a5c09340297026700a5c06d4029701df00a5c06540f79003580f3800d6095e00358259800d6011200358203800d608120035825a800d608d600358036800d6011a00358099800d6020a00358294800d6096e0035804d800d6012e003580fb800d60ece003583fd800d6092e0035824d800d6093e00358251800d6094e00358290800d60b7a00358258800d6008e00358116800d60dae00358108800d6006a014b83f98052e0a82014b84788052e02ea014b80208052e0bae014b82ea8052e09aa014b80a58097e02e2025f80ef8097e090e04848079c1d9c01e707fb0079c125c01e704630079c16f401e704af0079c12cc01e700890079c102401e704070079c12d401e7046b0079c12c401e7044f0079c1cc401e704e10079c099401e702870079c126401e704a10079c01cc01e704a50079c023401e704a90079c045c01e700f3012fc207404bf0853012fc05d404bf0923012fc205404bf01df012fc1bf404bf0857012fc122404bf027b012fc1d1c04bf0743012fc05ac04bf0219012fc1d2c04bf0547012fc040c0e5900f38254803ce03ee00f38231803ce007a00f3801c803ce102a00f38128803ce036a00f380ef803ce0cee00f3842f803ce10b600f3810e803ce0e5a00f3813d803ce0206046c805cc1d9c017307fb005cc125c0173049b005cc127c017304a3005cc129c01730521005cc030401730149005cc16f4017304af005cc12cc01730089005cc102401730407005cc12d40173046b005cc07a4017304b1005cc113c01730551005cc022c01730097005cc026c01730133005cc097c01730853005cc03cc01730299005cc0a040173029d005cc09a401730253005cc12dc01730047005cc01ac017304c1005cc1c3c017305b5005cc17040173057d005cc15ec017303fb005cc1b64017304a9005cc1e8c01730653005cc086401730423005cc12f4017304e3005cc0fb4017303cf005cc02e4051b02910146c069c0e85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x24d84638093609c6024d80168093611ea024d8422809360256068a8088c01cc022307210088c127c022304a30088c129c022307310088c1264022304af0088c12cc022300890088c101c022304090088c12d40223046b0088c022c022300910088c024c022305bd0088c24d4022307670088c1544022301870088c1db4022304970088c1384022304a10088c1294022304a90088c03dc022301110126c0fec049b07f50126c1d74049b057f0126c0f94049b04330126c1a040ee5018780398061e095e018782598061e0112018782038061e08120187825a8061e08d6018780458061e02660187804b8061e012a018780488061e0032018783a08061e0e1a018783ad8061e01aa018782b18061e0e0a) (ReplayFast.packedGroup 2 0x24d839080936093e024d825180936094e024d8257809360966024d804480936080e024d820480936096a024d8235809360116024d809980936013a024d804a809360122024d82de809360ece024d82a880936061a024d819d809360032024d83a0809360e1a024d840c809360f3a024d81f4809360e0e024d831b809360822))))
def a4 : List (Nat × Nat) := [(26,0x7101f20f207802b81500980488200082018), (37,0x1ac438817e07f02000fe07103200f8052027), (92,0x7102820fe07002b813007e02080b804001f), (121,0x1fa0f907403841920b8), (123,0x6b10e203f810007f03e01c40c806102080a4040019), (136,0xe203f81f20f2057027812208003f81c40c204101700a4040019), (165,0x1c40a083f81fa0f907902b815009804881f808203001700a4040019), (176,0x702357955038811c08c02700c203c014808003a019), (195,0xd5e1c407f03c813c08003f81c40c2041014808003e019), (218,0x1ac43880fe04001fc0e206102080a404001f), (229,0x35887101fc08003f81c40cc0640308104040019), (236,0x1ac42820fe06002000fe07603881b80ca06102080f807803801900c0048019), (294,0xe2038015c09e04001fc0c004101700a4040019)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76d00c5c229c0317017500c5c1e94031703e500c5c1d740317068100c5c1dcc031700bf00c5c031c031706eb00c5c196c031706cb00c5c07b40317021100c5c07c40add013b8257804ee0e82013b8386804ee0eb60772806cc00d401b304af006cc12cc01b30089006cc101c01b30409006cc12d401b3046b006cc022c01b3014b006cc1c8401b3049f006cc128c01b304a7006cc04cc01b30095006cc024401b30093006cc16f401b300c1006cc077c01b301e9006cc1d9c01b300d9009dc0e44027706f7009dc17040277057b009dc12a4027704a5009dc1284027704e1009dc1f8402770497009dc0394027708a7009dc0584122d00e58257803960e8200e58386803960eb60704806cc00d401b304af006cc12cc01b30089006cc101c01b30409006cc12d401b3046b006cc022c01b3014b006cc1c8401b3049f006cc128c01b304a7006cc148401b30117006cc025c01b30093006cc16f401b300c1006cc077c01b30463006cc052401b30225006cc1d9c01b30551006cc12c401b30073006cc036401cb04d50072c0e4c01cb033b0072c08fc01cb024d0072c12dc01cb08190072c214c01cb02cb0072c0f9401cb01110072c0fec01cb00e5009dc1b5c0277074f009dc15fc027701fb009dc001c027708c7009dc109c02770535009dc0e1c027706e7009dc1bc40277067b009dc11bc0277021f009dc207c02770369009dc0e2c0277020f009dc081c027707fd009dc0514027701cd04214044607ca0111803980446095e01118259804460112011182038044608120111825a8044608d60111804580446013e01118048804460126011182588044601c20111803c8044600f60111808c80446023601118457804460dd601118341804460a8201118388804460cf60111820781f0201c308070070c01cc01c301330070c045c01c300930070c12d401c304550070c12bc01c304b30070c022401c305b30070c199401c305410070c089c01c300850070c0384022306cb0088c191c0223020f0088c08740bf900d9803980366006a00d9825780366096600d9804480366080e00d9820480366096a00d9823580366011600d980a580366026600d9808b80366012e00d9804880366012600d9806080366029200d982de803660ece00d982a880366096200d9822e80366022200d9842980366027600d981fd8036601ca00d9836b8036603f600d9803b8036600f200d9813380366043e00d980c580366095200d9825280366094200d9841c803660f4a00d982bf803660dd600d982138036608de00d9806c8071e01b601c783398071e010a06ca80c5c12bc031704b300c5c02240317040700c5c1024031704b500c5c11ac0317008b00c5c04cc031705c500c5c02440317055100c5c062c038f03e500e3c15fc038f068100e3c10cc0ee5018b82578062e0966018b80448062e080e018b82048062e096a018b82358062e0116018b80998062e0d6e018b810a8062e0b7a018b84298062e08c6018b83b38062e0962018b81628062e0592018b80a38062e0326018b83fe8062e08be018b80e38062e0422018b82e68062e1016018b80c78062e0316045880e3c12d4038f01d500e3c12bc038f04b300e3c0224038f040700e3c1024038f046b00e3c022c038f013300e3c1714038f00dd00e3c0264038f045500e3c1544038f067300e3c1e04038f008300e3c1dcc038f053f00e3c02f4038f02bb00e3c196c038f01c70134c083c0bf90267808b8099e0b7a026782578099e0966026780448099e0812026782038099e096a026782358099e0ece026782a88099e0a6a026782a38099e0c8e026780ec8099e0afe026781638099e043a0267807a8099e0952026783d28099e10820267825281282027704b1009dc12d402770149009dc00d4027704af009dc12cc02770089009dc101c02770409009dc11ac0277008b009dc052c02770111009dc05d4027705bd009dc214c02770091009dc025c02770073009dc117402770721009dc127c027704a3009dc129c02770133009dc03740277009d009dc024c027700c1009dc077c02770935009dc1d9c027700f7009dc12a4027704a5009dc12f4027704a1009dc138402770497009dc1e94027703e5009dc1d7402770681009dc098c0277021f009dc03ec027700ff009dc040c027706f5009dc051c02770193009dc099402770211009dc06340277080b009dc05fc0277013b0133c04b404cf056f0133c07b404cd013b80c9804ee07ca013b82de804ee10a6013b8259804ee0812013b83b3804ee096a013b80f8804ee02aa013b823e804ee0d96013b836a804ee08b2013b809d809a6041e0269845a8131a04cf03e50133c12bc04cf04b30133c022404cf04090133c101c04cf04b50133c11ac04cf05510133c1d7c04cf08450133c150404cf057f0133c10b4096d0265808180996043e0265825380996078a02658343809960ea60265826380996096e026583bf80996100e07028131c12bc04c704b30131c022404c704070131c102404c704b50131c11ac04c7008b0131c024c04c7075d0131c01cc04c701330131c045c04c7025f0131c038404c705430131c046404c706450131c021404c705950131c035c0d95025f82578097e0966025f80448097e080e025f82048097e096a025f82358097e0116025f80998097e0a52025f825b8097e0122025f82588097e089e025f83b38097e02e6025f81118097e00f6025f83af8097e0dd6025f82a08097e0416025f810d8097e1022025f83148117a02e704af00b9c12cc02e7008900b9c101c02e7040900b9c12d402e7046b00b9c022c02e7013300b9c11cc02e7059500b9c16cc02e7008500b9c150402e5014b83908052e093e014b82518052e094e014b82908052e0f86014b80608052e0292014b84888052e06a2014b80398052a03bf04b500efc115403bf046300efc12c403bf044f00efc1d9c03bf01df012fc1bf404bf0489012fc1d1c04bf0743012fc074404bf01d3012fc121c04bf061d012fc121404bf0461012fc075408bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5770067c16fc019f07df0067c1df4019f04fd0067c16a4019f00cf0089c0fc40227065d0089c044c0f09014b80358052e095e014b82598052e0112014b82038052e0812014b825a8052e08d6014b80458052e012e014b80238052e0dae014b804d8052e0b72014b82568052e012a014b82de8052e0102014b80288052e0e12014b844c8052e1266077c806cc12bc01b304b3006cc022401b30407006cc102401b304b5006cc11ac01b3008b006cc04cc01b300dd006cc025401b30091006cc024c01b30035006cc16f401b300c1006cc077c01b301e9006cc1d9c01b304b1006cc1cc401b3014b006cc03640317072500c5c13740317034b00c5c1384031704a100c5c1294031704a900c5c04ec0317) (ReplayFast.packedGroup 2 0x19f006b0067c12bc019f04b30067c0224019f04070067c1024019f04b50067c11ac019f008b0067c025c019f00470067c1b5c019f009b0067c16e4019f04ad0067c0374019f009d0067c0254019f00910067c1544019f00190067c1c54019f08850067c1d64019f075b0067c01f4019f05450067c0044019f042f0067c052c019f))))
def a5 : List (Nat × Nat) := [(103,0x7101fc0e005e02b815009e04c024410007e038818408202f014808003e019), (108,0xe203e41e40f005702a0130091040010405c020), (112,0x75638187102820fe07e83d013808003f81d80e206402080a403a019), (114,0x3811abc38817e08f046010007f030808003e019), (136,0xeac7032aa07101fc0fd07a027013008003f81e00e407103201800820290100074032012), (157,0x1ac438817e08f046010007f030808003e019), (185,0x3ab1abc3880fe04001fc0ec07103701980c806102080c004001d), (239,0x3880fd07c83c81c2092), (303,0xd5e1c407f03e41e40f0070032413008003f81c40dc06603201840b4041018008003a019), (305,0x6af0e203f81f20f2078038019209c04c02000fe07103701900c2041014808003a019), (306,0x1ac0d0e17e0b003c81a00cf064827c12408e04001fc0e206f03201840bc05a02b00f804001d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad826a802b60df600ad827e802b60ba208868031c12bc00c704b30031c022400c700d90031c12c400c700b50031c052400c7006b0031c16d400c704070031c102400c704b50031c11ac00c7008b0031c026c00c701330031c011c00c7070f0031c027400c700970031c024400c700930031c00d400c705bd0031c030400c701df0031c115400c704630031c07a400c7044f0031c089400c707670031c162c00c705510031c117400c700cf0031c008400c708250031c071c00c700630056c087c015b010d0056c214c015b01750056c209c015b08e50056c051c015b01930056c0f94015b075d0056c1a04015b002f0056c1cf4015b057d0056c1304015b04b70056c10b4015b042f0056c1d4c015b057f0056c01f4015b02110056c07e4015b01ed0056c0634015b080b0056c1134015b056f0056c05fc015b01530056c0554015b04690056c110408b1002f8104800be017e002f8063800be08ee002f8375800be0d96002f80f6800be03e2056e8010c12bc004304b30010c0224004304070010c1024004304b50010c11ac0043008b0010c0244004300970010c01ac0043045d0010c011c004301330010c03740043009f0010c02740043009b0010c1544004304170010c1064004303fb0010c1c4c004306d90010c221c004306530010c1f64004304230010c000c004304e30010c0fa4004300210017c01f4005f011b0017c081c005f010d0017c04b4005f01290017c1974005f065b0017c02b4005f06670017c13ac005f04ef0017c015c005f002f023f4081e095e020780238081e045a0207833e8081e019605388031c12bc00c704b30031c022400c704070031c102400c704b50031c11ac00c7008b0031c024400c700970031c01ac00c7045d0031c12c400c705b50031c026c00c701330031c011c00c7070f0031c025400c705bd0031c1d9c00c701c70031c075400c70741003140756064e01d583b680756096e01d5824b80756098201d5824d807560afa01d5824f807560a4201d582538128a00c7006b0031c12bc00c704b30031c022400c704070031c102400c704b50031c11ac00c7008b0031c04cc00c7009b0031c025400c700910031c12c400c7070d0031c221400c707eb0031c1d6c00c7006300eac12dc03ab073d00eac13040b4901c7804d8071e026601c782578071e008e01c783878071e012e01c7825a8071e096601c782588071e0a6601c782948071e0b4601c781168071e0cfa01c7827c8071e09ee01c7806a8071e01a201c782d88071e0d62066a8067c12bc019f04b30067c0224019f04b10067c01ac019f05b50067c101c019f04090067c12d4019f046b0067c022c019f009b0067c04cc019f00470067c1c3c019f00970067c0244019f01050067c1b5c019f05330067c14a4019f05a30067c08b4019f067d0067c13dc019f00d50067c0344019f066b0067c1744110d00b5806c802d6095e00b58259802d6011200b58203802d6081200b5825a802d608d600b58045802d6013600b5804a802d6012200b58049802d6006a00b582de802d6018200b580ef802d608aa00b580a4802d603d200b583b3802d6095a00b583c4802d60af600b58254802d6094a00b58250802d6093a00b5805a8033e0e4a00cf826e8033e06c600cf81af8033e0f6e00cf848f8033e093600cf824f8033e094600cf82538033e019e01c784538071e0f4a01c781f28071e0eba01c783408071e0ebe01c7838c8071e0e0a01c7800d8071e018e01c7833d8071e0c6201c781e68159a019f04af0067c12cc019f00890067c0064019f08890067c1d64019f03e70448402d6095a00b58257802d6096600b58044802d6080e00b58204802d6096a00b58235802d6011600b5804d802d6012e00b58023802d600d600b5805a8033e077200cf81da8033e097600cf82dc8033e0dae00cf839c8033e0dc200cf849980dea016b006b005ac12bc016b04b3005ac0224016b0407005ac1024016b04b5005ac11ac016b008b005ac026c016b0097005ac0244016b0093005ac16f4016b01e9005ac1d9c016b00b50067c2444019f03470067c0924019f07c30067c1484019f04a70067c128c019f049f0067c126c019f04970067c135c019f04950067c1314019f09030067c2274019f02e70067c0f94019f068101d1402d6095e00b58259802d6011200b58203802d6081200b5825a802d608d600b58045802d6012200b5804b802d600d600b5822e802d6008e00b58256802d601ba00b5804e802d6013600b58049802d60b7a00b582a8802d60b7200b5836b802d6019e00b58429802d6022600b581f2802d60eba00b58340802d6029600b5810f802d6020e00b58080802d60f6200b58253802d60e4600b5838f802d6028e00b580c9802d6016a01c783be8071e031601c782178071e0036007c805ac1c8c016b0209005ac1f44016b077f005ac02d40e51018b83ef8062e00d6018b82578062e008e018b82de8062e0966018b80448062e0812018b82038062e096a018b82358062e0ece018b82a88062e0f9e018b83be8062e092a018b82168062e098a018b82bf8062e11ee018b835a8062e00ae058880a5c12bc029704b300a5c02240297040700a5c1024029704b500a5c11ac0297008b00a5c0244029703e500a5c1a040297009300a5c1d740297006b00a5c025c0297004700a5c1b5c0297009b00a5c16e40297011700a5c16f40297076700a5c238c0297057700a5c19f4029705a700a5c0204029708f700a5c1b2c029700c700a5c1f3c0297049500a5c1314029707d900a5c1f7c029700db04504044e00d60113804b8044e095e011382038044e008e0113836b8044e0136011382598044e0112011382dc8044e095a011382de8044e0ece011383d28044e092e0113824d8044e093e011382518044e094e011383d88044e0dc20113849980b0a019f006b0067c12b4019f04af0067c12cc019f00890067c101c019f04090067c12d4019f046b0067c022c019f009b0067c025c019f00910067c033c0227087d0089c0cbc0975) (ReplayFast.packedGroup 3 0x4af0031c12cc00c700890031c101c00c704090031c12d400c7046b0031c022c00c701330031c026c00c700970031c00d400c705bd0031c030400c701df0031c052400c707670031c154400c704b10031c011c00c7006b0031c1c3c00c705b50031c018c015b00ad0096c1f9c025b03b10096c240c025b04b70096c0c7c025b04c10096c214c025b07390096c0b6c025b03fb0096c1b64025b042302bf402b6095e00ad8259802b6011200ad8258802b600d600ad82da802b6080e00ad8204802b6096a00ad8235802b6011600ad804d802b6026600ad8023802b60e1e00ad804b802b6012200ad8082802b60dae00ad8299802b60a5200ad83a4802b60b4600ad833e802b6096e00ad82a2802b60a82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad824d802b6093e00ad8251802b6094e00ad8257802b6096600ad8044802b6080e00ad8204802b6096a00ad8235802b6011600ad8099802b6012a00ad8048802b6012600ad82de802b60ece00ad80e5802b60a8200ad8254802b601ca00ad8252802b6094200ad824e802b609ba00ad8453802b60f4a00ad83ae81d7a00c700b50031c036400c7) (ReplayFast.packedGroup 0 0x2b60e4a))))
def a6 : List (Nat × Nat) := [(16,0xe202000fe070032818408202f0148080032010), (23,0x11c08c03c81c00cf06002f813e09c04c02480c2055020808003a019), (49,0xe203e41e40f005702a01300910400104052020), (86,0xeac1c407f03c815008003f81c40d40660320184082028010006402c010), (90,0xe203e41e40f005702a013009104001f8082020), (103,0x3880fe057026010007f038818408202f0148080032010), (137,0x38814107f02f015c09c04882000fc07102080bc05201c), (165,0xed41c404e0260100071037018408202f014808003a019), (197,0x76a0e204a023806a03301900b405602a010405e0290100074032006), (227,0x38814107f02b810007f03c01c00dc06a032018409003e01800bc052010), (234,0x1e40f0051027812407003501980c801e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91900b1c004402c7059900b1c003c02c701fb00b1c22cc02c7027700b1c0ff40b6d00c1810980306006a00c182de80306126a00c1825580306053600c183c4803060af600c1825480306094a00c1825080306093a00c1824c803060182016384aa8058e007a016384298248a018304b30060c24d4018302850060c16f4018301490060c0144018302310060c1d9c018302610060c12ac018307890060c15ec018304a90060c1294018304a10060c1274018304990060c1364018304cf0060c13140183006d0060c0a7c018304bb0060c1fec018304970060c126c0183049f0060c128c018304a70060c1484018304af0060c0224018304090060c101c018304b50060c11ac0183008b0060c02640183009b0060c030402c7025500b1c149402c706e700b1c1b3c02c7059b00b1c159c02c7004d023a40526126a0149813a8048e02c6092c806cc084c01b304b3006cc12bc01b30565006cc009c01b30761006cc1c2401b3064b006cc1c1401b30599006cc0fac0b8d00c1804d80306013200c1849a80306053e00c1825580306097600c18142803060ece00c183fd80306092e00c1824d80306093e00c1825180306094e00c18290803060b7a00c1825880306089e00c182598030610a600c1812e80306018200d9806c8048e0afa012382928048e117e0274806cc16f401b304af006cc12cc01b30089006cc24d401b30217006cc1b8401b308b9013a40306013600c1804c80306046200c182de803060ece00c1813080306095600c183c4803060af600c1825480306094a00c1825080306093a00c1824c8030609b200c1826780306098a00c181428030600da00c1825780306096600c1804480306081200c1825a803060a3200c1848c80306002200c182cc80306001e00c180fd80306116600c1813a8030607fa05b68056c255c015b085304a9400d60b7a003580a4800d60182003580ef800d6006a00ad8031802b601b200ad8021802b6007600ad801f802b6015a0123809a8076201b30149006cc16f401b300c1006cc077c01b30035006cc018c01b30463006cc12bc01b304b3006cc022401b30409006cc101c01b304b5006cc11ac01b301e9006cc1d9c01b300d90091c081c024701350091c0e44024703590091c1f9c024700470091c01ac024709030091c023c024701d90091c0244024700970091c026c0247009d0091c027c024703a50091c006c024708f70091c015c0247067d0091c00a402470123023f4081e03d2020780a48081e0182020782318081e006a020782de8081e03be020780318081e01b2020782578081e0966020780448081e0812020782038081e096a020782358081e044a020783b38081e095a020781cb8081e0686020781af8081e0772020783cb8081e115a020781da8081e0976020780238081e1206020780478081e015a020780488081e012e0207804d8081e013a020781f28081e0dae020782dc8081e10f20207839c8081e0486020780808081e00360207833e823da01b3022b006cc16f401b304af006cc12cc01b30089006cc102401b30407006cc12d401b3046b006cc12c401b3044f006cc1d9c01b30551006cc04dc01b30139006cc244401b3039b006cc0d1c01b30249006cc0d8c01b307c3006cc011c01b3006b006cc148401b3008f006cc129c01b30093006cc024401b30097006cc027401b304a3006cc117401b3049f006cc1c7c01b3049b006cc189c01b30497006cc088c01b304d7006cc01f401b30495006cc007401b30019006cc131401b308a7006cc0e8c05cd0063803180366052200d9809a80a5a00c701370031c04e40539003582de800d60182003580ef800d6029200358257800d6096600358044800d6081200358203800d6096a00358235800d609620035801a8018e00c600d9802180366007600d9801f80366015a00d9805a8036603b200d9803680366020a00d98046803660b6a00d983a480366013a00d982938036601b20207817a8081e10a6092e80ecc0c7c03b30853016d40366095e00d9825980366011200d9820380366081200d9825a8036608d600d9803580366011a00d9804d80366012e00d98023803660b7a00d980f4803660dae00d984148036610a608fe805ac0c34016b08530165402b6064a00ad842980b8200c700350031c16f400c700c10031c077c00c701490031c12bc00c704b30031c022400c704090031c101c00c704b50031c11ac00c705510031c12c400c7008b0031c026c00c701170031c04cc00c700d90031c02d400c700630056c1c94015b049b0056c127c015b04a30056c129c015b05210056c02b403b3035900ecc0d6c03b304d500ecc01b403b3054f00ecc041403b304b700ecc16d403b3077900ecc0bd403b3054100ecc214c03b3053500ecc04b403b3057f0159402b60e4a00ad824d802b6093e00ad8251802b6094e00ad8257802b6096600ad8044802b6080e00ad8204802b6096a00ad8235802b6011600ad8099802b601ba00ad804a802b6012200ad8049802b60b7a00ad8258802b6015a01d983e3807660b8201d982bd8076601ca01d9817b8076610a601d980ba80766056a01d981f2807660eba01d98340807660ebe01d9838c807660e0a01d9801180766018e01d983e880766005e01d9832d80766015e04d28056c12bc015b04b30056c0224015b04070056c1024015b04b50056c11ac015b008b0056c04cc015b01170056c026c015b00950056c16f4015b01e90056c1d9c015b05510056c12c4015b006d0056c0414015b05b50056c1de4015b05290056c1d24015b04b70056c02b403b3053500ecc04b403b3057f00ecc054c03b304a900ecc129403b304a100ecc127403b304dd00ecc1e9403b3085300ecc158c114d015382598054e0812015382a88054e00da0153808b8054e020a0153829a8054e095e015382038054e025a015382718054e07d2015380998054e0136015380448054e096a015382358054e0962015380ec8054e00f2015383b78054e08ea0153804181932025b04290096c10940de5) (ReplayFast.packedGroup 3 0x49d00b1c126402c701630103c208c040f0207010ac0144042b0525010ac1b3c042b059b010ac11d4042b004d010ac0104042b06e702b34081e0246027680b1c12b402c7078900b1c15ec02c704a900b1c129402c704a100b1c127402c7049900b1c0a8402c704bb00b1c0a1c02c7076700b1c1fec02c7049700b1c126c02c7049f00b1c128c02c704a700b1c148402c705bd00b1c12c402c7044f00b1c12cc02c7085300b1c207402c701630103c081c042b057d010ac1494042b08bf013b4081e0b7a020782578081e0966020780448081e042e020783708081e1172027680b1c0a1c02c7006d00b1c1d9c02c705bd00b1c1e4c02c704af00b1c12cc02c7008900b1c102402c704b500b1c146402c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49700b1c126c02c7049f00b1c128c02c704a700b1c148402c7003500b1c16f402c704af00b1c12cc02c7008900b1c102402c7040700b1c12d402c7046b00b1c030402c700ad00b1c0a7402c704ad00b1c0a1c02c702a100b1c1e4c02c7078900b1c12ec02c7006d00b1c15ec02c7008d00b1c12a402c7009900b1c026c02c704a500b1c128402c7) (ReplayFast.packedGroup 0 0xb1c084c02c7076700b1c1fec02c7))))
def a7 : List (Nat × Nat) := [(26,0x1c407c83c81e00ae0540260122041), (49,0x3f81e00e004c0204082018), (86,0xe203fc1fa0f90790380124091), (90,0x3880f207002b812409103000b803c01c), (96,0xe203f01f20f207802b81300910400184082018), (108,0x702357955038811e08e02700c203e017808003e01d), (145,0xe203e41e40ad054824812202c), (150,0xb802000fe071032810405e025), (164,0x3880fc07c83c81520980490244058018), (169,0x35887102820fe04001fc0e2065030810405e019), (177,0xe203e41e40f0057026012208003f0184082018), (236,0x3880f20780380124091038018003c01c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x497008ec126c023b049f008ec128c023b04a7008ec1484023b04af008ec12cc023b0089008ec1024023b0407008ec12d4023b046b008ec24d4023b04b1008ec0234023b0099008ec026c023b0133008ec0474025301df0094c12ac025302a30094c0a7c025301490094c12ec025305b50094c1de40253052502be40476095e011d8259804760112011d8203804760812011d803680476096a011d823580476011a011d8099804760136011d804c804760b7a011d8077804760ece011d83fd80476092e011d824d80476093e011d825180476094e011d8290804760962011d81498047609aa011d814b80476096e011d82da804760ef2011d82a0804760a4a011d8091809c201df09350077c232c01df00ad014a40306050a00c180ef809fa014f07670053c1fec014f04970053c126c014f049f0053c128c014f04a70053c1484014f00350053c16f4014f02130053c081c014f00c10053c058c014f00ad0053c029c01df07e30077c0a6401df02810077c12dc01df04c10077c170401df057b0077c12a401df04a50077c128401df049d0077c126401df00ab0077c03bc023b0253008ec0474006300690018c12cc006300510018c0804006304af0018c0224006304070018c1024006304b50018c11ac0063008b0018c04cc0063009f0018c02740063009b0018c0264006305510018c12c4006305b50018c1de40063057d0018c0ffc006306e70018c1b3c006306930018c1a3c006305670018c109c0063004d0018c15a4006303d70018c138c0063007d0018c11d4006300310094c04a408fd011d8091809ca01df02130077c081c01df04af0077c12cc01df00890077c101c01df04090077c12d401df046b0077c029c01df02990077c12dc01df04c10077c170401df057b0077c12a401df04a50077c128401df049d0077c126401df00ab0077c022c01df01330077c026c01df00950077c0a0401df07670077c16f401df07e30077c030401df00ad0077c058c01df07fb0077c125c01df049b0077c127c01df04a30077c129c01df05210077c00d401df01fd0077c154401df04b10077c214c01df091d0077c096c01df05b50077c1de401df070d0077c1fdc01df00d50077c15f401df07050077c123c01df07810077c10040b3100a782de8029e042600a781038029e018200a780568029e02c600a7801a8029e095e00a782598029e011200a782048029e080e00a7825a8029e08d600a782588029e014e00ef8036803be020a00ef8046803be0b6a00ef83a4803be0b4600ef804c803be013a00ef8293803be023a00ef801e803be008200ef8055803be01de0215824c80856093a0215825080856094a0215825480856121e02158292808560246024e808ec12bc023b04b3008ec0224023b0105008ec101c023b0409008ec12d4023b046b008ec01b4023b008d008ec04cc023b0529008ec12dc023b009d008ec1d24023b0527008ec026c023b0099008ec0254023b04b1008ec16f4023b0213008ec02b4023b05b5008ec1d9c023b07fb008ec125c023b049b008ec127c023b04a3008ec129c023b00cb008ec03bc023b011d010ac0144042b0525010ac11d4042b090f010ac01e4042b04a9010ac05cc042b04a5010ac241c042b04a1010ac12740931011d82de80476095e011d8259804760112011d8258804760426011d80568047600da011d82da80476080e011d820480476096a011d823580476011a011d804c80476013a011d8082804760e92011d829380476012a011d80658047601de011d808b804760136011d83b3804760ff6011d82a8804760246011d812b8047609be011d81278047611da011d811780476093a011d8096804760a6a011d82508047609c6011d82528047607da011d8254804760ede011d8136804760b9e011d8041811d201df07670077c12cc01df08530077c1fcc01df05250077c22fc04ad00cb82578032e096600cb80448032e096a00cb806a8032e08f600cb80428173a014f02130053c081c014f00350053c16f4014f04af0053c12cc014f00890053c1024014f04070053c12d4014f046b0053c1cc4014f04990053c090c014f00710053c02ac014f00a70046402ae0b7a00ab83b3802ae007a00ab840e802ae10a609228053c04cc014f00dd0053c0264014f05bd0053c00d4014f02430053c01c4014f07670053c1fec014f04970053c1384014f04a10053c1294014f04a90053c084c014f02070053c0304014f00ad0053c058c014f01fd0053c12bc014f04b30053c0224014f04090053c101c014f04b50053c11ac014f04b10053c113c014f02250053c1544014f02150053c0944014f06e70053c0154014f00a70055c14fc015703ff0055c0204015700830055c09f4015705cb0055c19cc015707810055c088c015707730055c1e9c015700c50055c082c015704790055c1534015700b70055c071404f100a783b38029e0ff600a7824b8029e09c200a782508029e094a00a782548029e0af600a781418029e096e00a782578029e096600a780448029e096a00a784038029e0fe200a782a18029e023200a780428029e04fa064e802ac04cc00ab0117002ac026400ab0071002ac12bc00ab04b3002ac022400ab0409002ac101c00ab04b5002ac11ac00ab0415002ac106c00ab011d002ac03ec00ab00f1002ac0154014f07bb0053c191c014f06c30053c157c014f05f10053c0344014f00cb0053c029c015700ab0077c17e401df00ef03344090e0246026e810bc04cc042f0095010bc024c042f04b3010bc1c34042f07f7010bc15940ee50215809980856012a021583b3808560ff60215824b8085609c20215825080856094a02158254808560af60215814180856096e021582de80856095e021582598085601120215820480856080e0215825a8085608d6021582a88085610a60215848d8085604b202158038808560e1a021583fb8085601aa021583b9808560f02021581ff80856100e021582ca808560f760215808c81fc2040f05bd0103c24d4040f00630103c02b4127d) (ReplayFast.packedGroup 3 0x4a30060c129c018302130060c16f4018309350060c07a4018307670060c12c4018301770060c02b4018304ab0060c1ecc018307890060c15ec018304a90060c1294018304a10060c1384018304970060c00b4018303130060c229c018302d10060c0f940183075d0060c1a04018307050060c1f440183002f0060c02cc071d002d804a800b60122002d8021800b60426002d8257800b60966002d8044800b60032002d83ad800b60eb2002d83b0800b61262002d829d800b6005a08508053c00d4014f05bd0053c24d4014f00a70060c0304023b00ef008ec018c023b011d0094c0a6c025301df01484018e0b7a00638031804a603be0180808ec01b4023b05bd008ec03bc023b0767008ec1fec023b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11d825580476073e011d83c48047601ca011d81898047610a6011d80ba8047605a2011d81f2804760eba011d8340804760ebe011d83828047600f6011d8017804760d6e038e8060c12cc018304b50060c11ac018304090060c12bc018300890060c101c018300430060c1584018300dd0060c0244018300930060c04e4018307210060c127c0183) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11d804480476080e011d8021804760ac2011d809980476012a011d8048804760126011d809c804760e42011d824f804760946011d8253804760426011d82de804760962) (ReplayFast.packedGroup 0 0x4760966011d825a8047608d6011d820480476095e))))))
def a8 : List (Nat × Nat) := [(22,0x7023579550388141030810403e019), (24,0x3a01bb4aa81c407f02000fe04101780b404001d), (42,0x1c40a083c010007f03c01c40d606102080b405000a), (49,0x3880fe07c83c81e009804081f0082018), (83,0x1c407c83c81e00ae04c0244082018), (85,0xba41c407c83c81300910308104042018), (96,0xe203fc1f20f20570260122071030810405c019), (101,0x38811e04001fc0dc061020808003e016), (119,0x1c407f83e41e409804902440c0018), (142,0x1c407f03f01e40ae04c02440f8071030810405c019), (267,0xd621c40a082000fe06101f008003e01d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc381058030e097a00c380e28030e0a9a00c381118030e02d200c3803e8030e0c2a00c381ea8030e03f200c382718030e085a00c382808030e0d8a00c381e48145200a700a70029c12cc00a704b50029c11ac00a704090029c12bc00a700890029c101c00a700430029c158400a700a50029c053c00a700710029c00d400a701fd0029c030400a701e90029c02e400a700fb0029c085400a709350029c047400a704550029c118c00a700dd0029c024400a705510029c014c018702090061c0fa4018700bf0061c1ae4018706390061c07b4018700c30081c0ffc040d00c384628030e0af600c382588030e096a00c380ba8030e096600c382358030e081200c382578030e011200c382038030e008600c382b08030e026600c3808b8030e027200c381098030e0b7a00c380e58030e100e00c381178030e0a8600c3806f8030e042200c380428030e0ade00c3813e8030e02aa00c381648030e058a00c384058116200a707670029c1cc400a704990029c230c00a704d90029c230400a704b10029c12d400a701750029c01c400a704b30029c11ac00a704090029c12bc00a700890029c101c00a700430029c158400a701330029c026400a700930029c04e400a705bd0029c113c00a7058b0029c1dbc00a7022f0029c14fc00a700f50029c0ffc00a701ff0029c020400a700830029c014c018706510061c172c0187015d0061c19cc018701e50061c1dcc018701030061c088c0187007b0061c1d74018702c90061c22ec018704d10061c1e94018701470061c1314018704970061c1384018704a10061c058c018701eb0061c0f9c0187044d0061c110c018704bf0061c11f40187060f0061c0814018701890061c1af4018700c30163408be118a022f82bd808be0272022f8021808be095e022f8259808be0112022f8204808be080e022f825a808be08d6022f80e5808be100e022f808c81652042b0091010ac024c042b0731010ac1264042b0043010ac16f4042b04b3010ac1024042b0767010ac12bc042b07f5010ac1db4042b02ef010ac08d4042b03e5010ac1d74042b06e7010ac125c042b04db010ac1a04042b04e1010ac1254042b04a1010ac1314042b04a5010ac12a4042b0773010ac02fc042b00c7010ac1a84042b06eb010ac18c4042b03cd010ac006c0acd00fb80fa803ea029f00a500a7c07a4029f00a700a7c0304029f00b900a7c12cc029f04b500a7c11ac029f040900a7c12bc029f008900a7c101c029f004300a7c1584029f013300a7c0374029f009500a7c0244029f009300a7c04e4029f073100a7c084c029f003500a7c07f4029f05bd00a7c1d9c029f04b100a7c2354029f012300a7c1384029f02bb00a7c137c029f04a100a7c0f94029f075d00a7c1294029f068100a7c12a4029f013b00a7c1dcc029f076d00a7c02fc029f017500a7c1ae4029f002f03964029603d200a5805380296018200a5805c80296096a00a5849a80296023a00a5822a8029608c600a582598029608d600a5820480296095e00a5804480296080e00a58021802960ac200a5809980296013200a5839880296093200a5801a8029603fa00a582de802960ece00a582a880296096200a584298029601f600a5817780296046a00a58188802960eda00a5849580296124200a5826d80296096e00a5824b80296092a00a5827080296098a00a5825080296094a00a5825480296014a014f829f8053e01ea014f81ff8053e03fe014f80408053e0106014f80298053e0ca2014f80f28053e02ba014f80818053e0616014f81038053e0ede014f80a78085600f606728103c0fa4040f043302714053e095e014f82598053e0112014f809c8053e096a014f82358053e0812014f82038053e0086014f82b08053e0266014f82e58053e094a014f82548053e0b7a014f82588053e089e014f83b38053e0b16014f83b78053e0ee6014f83398053e02c6014f80f58053e07ce014f82268053e0886014f82828053e097e014f80a78081e0c46020783078081e041e0207810281af202c7009100b1c12cc02c7040900b1c12bc02c7040700b1c154402c704b100b1c138c02c7068300b1c1e8402c701c50397405760966015d825a8057608d6015d820480576095e015d804480576080e015d8021805760ac2015d808b805760272015d82a8805760b9e015d829a805760ede015d81f48138a014b04a50052c12a4014b057b0052c0804014b04b30052c12d4014b046b0052c1024014b04af0052c0224014b04070052c010c014b05610052c04cc014b01170052c0264014b00910052c04e4014b01fd0052c12c4014b044f0052c162c014b05510052c072c014b08070052c150c014b01190052c1654014b00830052c1adc014b076f0052c0334014b03e90052c02fc014b063b0052c18e4014b00770052c006c014b01290052c037c014b072f0052c19b4014b01c50052c029402bb060900aec1b0402bb011500aec07e402bb044d00aec152402bb043d00aec057409210115806e8045601320115832b804560f060115808a8196201bf00b7006fc037c0c89012981fe804a6079a0654807fc04e401ff0043007fc105401ff041b00e5403ee096600fb825a803ee08d600fb8204803ee095e00fb8044803ee080e00fb8021803ee0ac200fb8099803ee013200fb804a803ee012200fb809c803ee0e4200fb824f803ee094600fb8253803ee0b7a00fb800c803ee01aa00fb809d803ee01ca00fb82b1803ee0ea600fb829d803ee095200fb807d803fe01fe0129825b804a6010201298252804a60a8201298250804a609c20129848f804a60a7e08d4805cc12cc017304b5005cc11ac01730409005cc12bc01730089005cc101c01730043005cc1584017300dd005cc024401730093005cc04e401730721005cc127c017304a3005cc129c01730213005cc16f4017304b1005cc02e4025304ad0094c2294025303150094c1e24025302d30094c05d40253057b0094c0f940253075d0094c1a04025307050094c1f440253002f0094c02cc0de9) (ReplayFast.packedGroup 3 0x4070061c1584018700930061c0264018700710061c040c018700910061c0f94018706810061c1b9c018701170061c04e4018704a30061c129c018705bd0061c1d9c018705510061c1c14018705c90061c135c018704950061c051c018706eb0061c030c01b7053f006dc03d401b703ff006dc020401b704e3006dc18cc01b70423006dc036c08dd014781f08051e0036014782628159a020704b50081c12cc020706af0081c02040d9d00c380488030e008600c382578030e07ca00c383408030e013a00c381098030e03fa00c382598030e011200c382048030e080e00c3825a8030e08d600c3849a8030e03d200c382588030e089e00c381128030e0aa200c383488030e0dd600c383418030e03c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5380488014e01ba005380608014e023a005382318014e0172005380528014e029e005380388014e01f60053810a8014e02ea005380298030e095200c382528030e094200c382708030e092e00c383d28030e0eba00c380618036e017e00db80178036e0d7206f48061c12cc018704090061c010c018704b50061c11ac018704af0061c02240187) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53801a8014e03fa005382de8014e095e005382598014e0112005382048014e080e0053825a8014e08d60053849a8014e03d2005383b38014e0962005382b08014e0126) (ReplayFast.packedGroup 0 0x14e0e420053824f8014e014e005380218014e0426))))))
def a9 : List (Nat × Nat) := [(41,0x7101f20f207802b8130091038818408202e), (111,0xb802000e206e0338184092030), (127,0x6b10e203f80fe0710358184082019), (129,0x1c40960470078030016808003a005), (138,0x50410007103481840b005501e00e006403001680a8048020), (148,0x4b007803001680a8012005), (163,0x15f812403700c805c014004), (259,0xa081940aa03c01c00c8048019), (279,0x1ac43880fe03f81c40c806102f0104060019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x767007dc1a0401f7070b007dc18dc01f707cf007dc253c01f701e3007dc125401f701c5007dc185401f704c5007dc07e401f705b703ef403d6078600f58249812e2017b05bd005ec214c017b04b3005ec12d4017b046b005ec1024017b04af005ec0224017b0407005ec010c017b0561005ec04cc017b00dd005ec0254017b0091005ec04e4017b01fd005ec07a4017b08bf005ec2354017b049b005ec127c017b04a3005ec129c017b00bd007ac1d6c016d00bd8259802f6096a00bd8235802f6081200bd8257802f6011200bd8203802f6008600bd82b0802f6026600bd804d802f600da00bd809c802f60b7a00bd8453802f6060a00bd826f802f60ef200bd824e802f6094200bd8252802f6095200bd80a98072a016f0213005bc12cc016f04af005bc0064016f074d005bc1d64016f00db005bc12b4016f023d005bc0ce4016f0789005bc1c14016f0891005bc1d84016f0931005bc1c64016f00bd005bc0f9c016f065d005bc0044016f00b7007ac13940cd900db82578036e003200db825a8036e096600db80828158a018704b30061c12d40187046b0061c1024018704af0061c0224018704070061c029c018700430061c15840187009b0061c0264018700950061c0244018700930061c014c0187006d0061c084c018700350061c16f4018709350061c1d9c018704b10061c05dc018700ad0061c12ac018707890061c15ec018704a90061c1294018704a10061c1274018704990061c030c01b701ad006dc036c01eb0051007ac149401eb06e1007ac053c01eb00f5007dc102c01f7040d007dc02fc01f7063b007dc18e401f70129007dc01dc01f7001b007dc047401f70919007dc1fd401f702f1007dc1b9c09f900f58036803d6096600f5825a803d608d600f58204803d6095e00f58044803d6080e00f58021803d60ac200f5804c803d6095600f58292803d6013600f58370803d6029e00f5807a803ee023a00fa80a7c16f4029f04b300a7c1024029f076700a7c100c029f03e500a7c16dc029f07a500a7c1ec4029f049700a7c129c029f049b00a7c128c093d011d8257804760966011d804480476096a011d8235804760812011d8203804760ac2011d804d804760dc2011d804c804760a4a011d8028804760962011d80bb8047600da011d80f68047600ee011d848c804760f1e011d823a804760b12011d83d580476043e011d80f380476037a011d83548047602e20674807dc12bc01f704b3007dc022401f704b5007dc11ac01f70409007dc101c01f70043007dc158401f7009b007dc1b8401f70099007dc149401f70201007dc12c401f701cf007dc024401f70093007dc01b401f705bd007dc113c01f70683007dc18e401f70637007dc08a401f7020b007dc078c01f701c5007dc1dac01f70629007dc180c01f70483007dc112c01f70549007dc1a9401f701fb007dc249c01f70919007dc1e3c0f5500f58259803d600a200f58021803d6096a00f58235803d6081200f58257803d6011200f58203803d60ac200f58049803d6012200f5804a803d6013600f58036803d6035a00f58255803d60f1200f582bd803d6095200f58252803d6094200f5824e803d6093200f5804c803d60ece00f583fa803d6046e00f58196803d605e200f581f2803d60eba00f58081803d60dce00f58340803d609e200f582d3815a201b70935006dc12ac01b70789006dc15ec01b704b3006dc12d401b7046b006dc102401b704af006dc022401b70407006dc010c01b70561006dc037401b70091006dc024c01b70139006dc084c01b701fd006dc16f401b708d5006dc048c01b7049b006dc0c0c01b702c1006dc127c01b703e5006dc1d7401b704a3006dc1a0401b704a7006dc1c1401b707d1006dc00bc01b700b302694030e126a00c382de8030e042600c380568030e095600c382588030e039e00c382598030e096a00c382358030e081200c382578030e011200c382038030e008600c382b08030e022e00c3804d8030e013200c380488030e027200c380f48030e089e00c384298030e014a00c380608030e0eb600b88060c12bc018304b30060c0224018306e10060c1494018302010060c12ac0183006d0060c16f4018304090060c12d40183046b0060c0cb4018308a70060c12ec018304970060c126c0183049f0060c128c018304a70060c1484018307b10060c166c018309190060c16dc018300f10060c191c018301fb0060c07e40183021902a4402e6095e00b98259802e6011200b9825a802e608d600b98204802e6080e00b98021802e60ac200b9804d802e60dc200b9804c802e60a4a00b98100802e608a600b9804a802e6012200b98036802e6027200b982de802e60ece00b9800c802e6111600b983ac802e6017200c181ef80306080600c18262803060d2600c1824a8030603ca00c1847981f3a017304b3005cc12bc01730019005cc022401730043005cc12d40173046b005cc102401730407005cc158401730095005cc1d6401730789005cc024401730139005cc16f4017304b1005cc113c01730767005cc1a040173070b005cc18dc017307cf005cc082c0173094f005cc078c01730495005cc18a4017301c5005cc131401730603005cc1f7c0173044b005cc086c017306a5022f402960b7a00a5842980296126a00a58255802960f1200a580fe802960ece00a5845f8029611aa00a58181802960fb600a5824d80296005a00a5824f80296094e04a28029c029c00a700430029c084c00a705bd0029c12cc00a704090029c12d400a7046b0029c24d400a707670029c12bc00a707210029c127c00a704a30029c129c00a705210029c1f0c00a700530052c0e64014b06f70052c02b4014b05c10052c2444014b057b0052c04dc014b05030052c12a4014b00930052c0244014b00950052c04cc014b04a50052c0394014b04a10052c0c3c014b09170052c1f84014b08530052c0f94014b075d0052c1a04014b075f0052c1c64014b07050052c006c014b00c70052c19ec014b06310052c0f340acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb9825a802e608d600b98204802e6095e00b98044802e6080e00b98021802e60ac200b98099802e6013600b9804c802e6012200b98036802e6027200b982de802e603d200b98258802e610a600b9805e802e600a200b98292802e60dc200b9805c803ee114e00fb824b803ee093600fb824f803ee094600fb8253803ee01b600fb8082803ee0b6a00fb83a4803ee0a5200fb823a803ee096e00fb803c803ee0a8200fb8327803ee101a00fb81f4803ee017e0638806dc12bc01b704b3006dc022401b706e1006dc149401b70051006dc01b401b705bd006dc102401b70767006dc12b401b70897006dc1ec401b70519006dc246401b705b7006dc03c401b7004d006dc0ff401b705f1006dc0f740acd00b98257802e6096600b98044802e6096a00b98235802e6081200b98203802e6008600b982b0802e6013600b98370802e6013200b98292802e600a200b98100802e603e600b98099802e6013a00b9804a802e6012200b98036802e6027200b982a8802e6096200b9800c802e60e9a00b983ad802e6111600b9806d802e6095a00b9805c803ee044600fb80b4803ee00fa00fb81f9803ee009a00fb807d8047607be011d82018047607ce011d8273804760d26011d82d08197a01f70789007dc12cc01f704af007dc006401f70089007dc010c01f704b5007dc11ac01f70409007dc101c01f70561007dc025401f70759007dc024401f7075b007dc026401f70139007dc16f401f704b1007dc113c01f7) (ReplayFast.packedGroup 0 0x2e60966))))
def a10 : List (Nat × Nat) := [(41,0x3880f907903c015c098048818408202e), (82,0xe205041f80f907902a413a0910308104058019), (91,0x6af0e205f82c011e08c03f815809e04001c40c205401f00bc058028010007c032010), (92,0x1c407f03e41e40ae0548274122071030810405e019), (96,0xe205c025c12c07e03c81e00b805702a413c09d04001f00e204101780b403c010), (97,0x7101fe0f907903c015c09804881c40c2041), (109,0x6af0e204b82580fe05702780fc07102080bc05a01e), (122,0xe7e0fe07e03c80fc07c), (167,0x3b5071025809c03881980c804101800b4032015)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4090066c101c019b00430066c12d4019b046b0066c01a4019b008f0066c0274019b009b0066c0244019b00510066c22f4019b00fb0066c1d6c019900fb8257803ee096600fb8044803ee081200fb8203803ee096a00fb8235803ee00d200fb8047803ee013200fb8028803ee08aa00fb82de803ee0ece00fb82a8803ee03aa00fb81ff803ee0d1e00fb832a803ee0b4200fb810e803ee084e00fb80f2803ee063600fb8271803ee037200fb80f5803ee0bfa00fb80b88188a019b01370066c12bc019b04b30066c0224019b04090066c101c019b00430066c12d4019b046b0066c01a4019b008f0066c04cc019b00990066c0254019b00910066c0144019b02130066c1d34019b07eb0066c1d64019b070d0066c1cfc019b00d50066c12dc019b073d0066c0044019b053b0066c1304019b03e30066c1f24019b07d70066c14e4019b0129031b4030e095e00c382598030e011200c382048030e080e00c3825a8030e08d600c380348030e011e00c3804d8030e013200c3804a8030e012200c382de8030e0ece00c384888030e068e00c381248030e065600c383e18030e111600c382908030e098a00c382538030e092a00c382518030e09ae00c3824f8030e09360496805ec010c017b0213005ec07f4017b05bd005ec12cc017b0409005ec12d4017b046b005ec12c4017b04af005ec2354017b0123005ec126c017b0381005ec0df4017b049f005ec04dc017b0503005ec12dc017b04a3005ec024c017b0091005ec0254017b00dd005ec04cc017b04c1005ec129c017b05c1005ec0394017b0301005ec214c017b0175005ec0afc017b03e5005ec1d74017b0681005ec1d7c017b0719005ec1c14017b0023005ec00bc017b00c7005ec0dc4017b00d1032d402e60b7a00b98257802e6096600b98044802e6081200b98203802e6096a00b98235802e6126a00b980f4802e60ece00b983e6802e6068a00b98123802e60f8600b98290802e6094e00b98251802e6093e00b9824d802e6092e00b9846a802e609ae00b98034802e600a200b9824a802e6011e00b98262802e6012600b98048802e6012a00b9804c802e6013600b98445802e6114e00b98172802e6020600b98373802e60ace00b982d3815a2016700530059c029c016700430059c084c016700350059c16f4016704af0059c12cc016700890059c1024016704070059c12d40167046b0059c1d9c016704b10059c04e40167006d0059c1584016700930059c0244016700990059c026c016700c30059c02e4016700b3005ec1494017b06e1005ec02dc017b0077005ec0074017b0019005ec054c017b0919005ec1e3c017b04ad005ec1ec4017b04a7005ec1c8c017b04a3005ec127c017b049b005ec125c017b07a5005ec1db4017b075d005ec040c017b06e7005ec05d4017b0147005ec00bc017b07cf024a402de096600b7825a802de08d600b78204802de095e00b78044802de080e00b78021802de0ac200b78048802de016e00bd81f4802f6017e0638805bc12bc016f04b3005bc0224016f04b5005bc11ac016f0409005bc101c016f0043005bc1584016f009b005bc1b84016f0099005bc1494016f0051005bc04cc016f0095005bc01b4016f0139005bc07a4016f04b1005bc02dc017b0105005ec16d4017b05a3005ec14cc017b0529005ec032c017b0475005ec13dc017b0079005ec0134017b06b7005ec1714017b064f005ec19ac017b00cd005ec0f2c09fd00b78257802de096600b78044802de096a00b78235802de081200b78203802de008600b782b0802de013600b78370802de013200b78292802de00a200b7804e802de012200b78036802de027200b78109802de03fa00b782de802de126a00b780f4802de096200b78227802de044a00b783b3802de0aa200b78256802de029e00b78340802de0d0600b7831c802de0c6e00b78105802de03c600b78094802de016e00bd8253802f6094600bd838f802f6093e00bd80e2802f6093600bd82a6802f6092e00bd8111802f602d200bd83d2802f600fa00bd8369802f6009a00bd8225802f603f200bd8289802f60d8a057e805bc12b4016f0789005bc15ec016f04a9005bc1294016f04a1005bc1274016f0499005bc12cc016f04b5005bc11ac016f0409005bc12bc016f0089005bc101c016f0043005bc1584016f009f005bc026c016f0093005bc01b4016f05bd005bc1d9c016f07b1005bc1e44016f0705005bc1464016f04d9005bc1d74016f0711005bc0f44016f079502b3402ce096600b3825a802ce08d600b38204802ce095e00b38044802ce080e00b38021802ce0ac200b38099802ce01ba00b3804a802ce012200b38049802ce00da00b3809c802ce042600b380fe802ce0b7a00b380f4802ce096200b3846a802ce024600b3824d802ce093e00b38251802ce094e00b3805b802ce017a00b380ba802ce01f600b3800e802ce02a600b38161802ce023a00b38017802ce0fa200b3805980dd202a7010503a440476095a011d8161804760f12011d83ae81c1201f704b3007dc12d401f7046b007dc102401f704af007dc022401f70407007dc010c01f70561007dc04cc01f70117007dc026c01f70091007dc024c01f7006d007dc04e401f705bd007dc1d9c01f70551007dc12c401f700fb008ec0414023b05b5008ec1de4023b0529008ec12dc023b011d00a9c04b402a7015300aac14d402ab04a900aac15fc02ab04a500aac1e9402ab04a100aac127409bd011d83b3804760966011d82578047611de011d82a0804760eba075e807dc12cc01f704af007dc12b401f702c3007dc1e2401f7075d03af402f60e6a00bd8259802f6096a00bd8235802f6081200bd8257802f6011200bd8203802f6008600bd82b0802f6012200bd8049802f600da00bd809c802f60b7a00bd83b3802f60fea00bd83b6802f6060a00bd81f2802f60eba00bd826f802f6020a00bd8340802f6093a00bd83a4802f6094200bd8375802f6094a00bd805f802f60ee604a8805bc12bc016f01f5005bc1d6c016d) (ReplayFast.packedGroup 3 0x7050012c0094023b05cb008ec196c023b0227008ec083c0bf900fb8257803ee096600fb8044803ee081200fb8203803ee096a00fb8235803ee00d200fb8047803ee013600fb804c803ee012600fb8028803ee0b7a00fb83b3803ee055200fb83f2803ee020600fb8373803ee0ace00fb82d3815a2019b00430066c12cc019b04af0066c2444019b02e70066c1f0c019b03e50066c1d74019b06eb0066c1a04019b00bf039e4030e095e00c382598030e011200c382048030e080e00c380218030e096a00c382358030e00d200c380478030e013600c380288030e0b7a00c382588030e10a600c3806180336026e00cd82da80336019a00fb83d7803ee003200fa8066c12bc019b04b30066c0224019b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb8472802ee092e00bb825b802ee07fe00bb824d802ee098200bb8347802ee0caa00bb82d0802ee093e00bb82e0802ee043a00bb8213802ee094600bb8271802ee094e00bb81f3802ee101a00bb8012802ee0b8a00bb808f802ee00f200bb82d5802ee08fe00bb82e7802ee0b1200bb832f802ee082600bb805d82122004b080d0012c1c64004b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbb8235802ee00d200bb8047802ee026600bb806e802ee013e00bb804c802ee012200bb8028802ee08aa00bb82de802ee0ece00bb82a8802ee096200bb83d2802ee05c6) (ReplayFast.packedGroup 0 0xbb809b802ee095e00bb8259802ee011200bb8204802ee080e00bb8021802ee096a))))))
def a11 : List (Nat × Nat) := [(18,0x1c08d5e17e0b004601fa0f407602f010007f03081680a803e01b8080032015), (89,0x3880f907903c015c09804881c40c2041), (91,0xe203f81f20f005702a413809804881c40c204101780b4032016), (92,0x1c407e03e41e40f004c02440e004101780a0040019), (93,0x3880fd07a03c81e009c03f81c00d4066030815008202f0168070032010), (94,0x1c407f03e41e40f005482601220700308104058019), (97,0x3880fe07e83d01e40f004e82440e006102080bc05a019), (102,0x38811c08c03f81e40f004e02600fc0700308104032016), (125,0x1c407903c013c09c04c01c008202f016808003c019), (169,0xe2050410007f03880c005e017)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1170061c02740187009b0061c0264018700950061c0244018704530061c16f4018708530061c01b4018709350061c07a4018704b10061c113c018704ab0061c030c01f70051007dc149401f706e1007dc033401f70135007dc041401f705b5007dc054c01f700c1007dc168c01f70533007dc14a401f707ad007dc1ddc01f7054f007dc1d3401f70011007dc220401f70729007dc14740b4100cd82de80336096600cd8204803360ece00cd807a80336069200cd812580336066200cd83e180336111600cd829080336098a00cd825380336092a00cd82518033609ae00cd824f80336093604968061c24d4018704ab0061c1e24018704b30061c12d40187046b0061c1024018704af0061c0224018704070061c1584018701330061c045c0187009d0061c0254018705bd0061c214c0187006d0061c07f4018705510061c12c4018708d50061c048c018703830061c126c018703790061c0e14018703030061c127c018701590061c2334018701350061c0414018705b50061c1d040187070d0061c14ac018704a30061c0dbc018704a70061c151c018707770061c1c14018704250103402d600da00b582de802d6095e00b58259802d6011200b58204802d6080e00b5825a802d608d600b5849a802d60ece00b58465802d6015a00b58255802d60f1200b5826a802d60a4200b58253802d6094600b5824f802d6093600b5824b802d611aa00b58401802d600a200b5805a8030e05be00c3801f8030e0ac200c380498030e013200c3804d8030e0dce00c380818030e0ace00c382d3815a2016b006d005ac16f4016b04af005ac12cc016b0089005ac1024016b0407005ac12d4016b046b005ac07a4016b0853005ac229c016b0955005ac1584016b0091005ac0254016b0099005ac026c1115001b80298006e014e001b801a8006e0b7a001b849a8006e0166001b805d8006e00e2001b805e8006e026a001b805a8006e003600c3801f8030e05a200c380ef80b2a003704af000dc12cc00370089000dc101c00370409000dc12d40037046b000dc02340037009d000dc026400370091000dc024c003705bd000dc02f4003704b1000dc113c00370225000dc1d9c00370551000dc030c003701df000dc0cec003702cb000dc2064003703e5000dc040c003706e7000dc159c0037001b0066c1a44019b06eb0066c1a0c019b03d50066c082c019b03870066c01f4019b01c50066c088c0a9900c3804e8030e013200c380488030e012600c383908030e093e00c382518030e094e00c382908030e095e00c382598030e011200c382048030e080e00c3825a8030e08d600c382588030e089e00c381128030e0ece00c382a88030e095600c383d98030e073a00c381688030e097600c381f28030e020600c383738030e078e00c382b38030e003600c383488030e0dd600c383418030e03c600c381ea8030e041600c381c48030e00fa00c380e28030e044600c3808c8030e0a4600c383148030e0c0600c382bf8030e089600c381ff8030e0d4a00c3826581322016b05bd005ac24d4016b0853005ac02d40187003b0061c0c4c018701df0186402d603e600b58257802d6096600b58044802d6080e00b58204802d60b7a00b5805d802d600e200b5825a802d608d600b5849a802d6016600b5805e802d6026a00b58046802d6026600b5804a802d6012200b58100802d60e4200b5824f802d6094600b58253802d6096200b58227802d6044a00b582a8802d6018600b580ef802d6016a00cd800c803360e8200cd8386803360f3a00cd81f4803360e0e00cd834180336041600cd820880336070e00cd827180336038a00cd80fc803360a9a00cd80b481522018705bd0061c214c018709350061c02cc018700bd0061c04d4018704b50061c12cc018704b10061c12bc018703950061c0c4c018701a10061c156c0187019501c7402f6072e00bd80ef80e7a01770935005dc048c0177036b005dc077c06d100b3849a802ce119600b3805680e5200a700a70029c00d400a701fd0029c16f400a704af0029c12cc00a700890029c102400a704070029c12d400a7046b0029c07a400a707670029c154400a704b10029c084c00a700430029c014c016700b3005dc02e401770463005dc02b4017700bd005dc01a401770051005dc023c01770093005dc02440177009b005dc04cc017700c3005dc0334017703e1005dc01ec01770077005dc00740177001b005dc00640177078f005dc1624017700fb005dc05d40177011d005dc04dc017705b5005dc1ebc017705c5005dc02ec02ab011f00aac239402ab002f04134047e07fe0206805dc12bc017704b3005dc022401770409005dc101c01770043005dc12d40177046b005dc01a40177008f005dc026c01770051005dc1ebc01770099005dc024c017700bb008fc040c023f06e7008fc19ac023f07d7008fc107c09d1011d825880476096a011d80ba80476095e011d8259804760112011d820480476080e011d80218047608d6011d8047804760132011d8048804760126011d8109804760b7a011d825680476077e011d817380476075a011d825d804760eba011d8081804760dce011d801781f52019b04af0066c12cc019b00890066c1024019b04070066c010c019b04b50066c11ac019b00690066c023c019b00910066c024c019b04b10066c0334023b0137008ec16d4023b011d008fc0fa4023f00bf031c40476026e011d8257804760966011d8044804760812011d8203804760086011d825a8047608d6011d803480476011e011d804e8047600a2011d804d80476117a011d8048804760126011d81008047608c6011d82a8804760962011d805d8047607ca011d83ae804760d02011d8341804760e7a011d808e8047e096e011f82608047e0b4a011f81ff8047e0d1e011f8213815fa023b04af008ec12cc023b0089008ec1024023b0407008ec12d4023b046b008ec12c4023b044f008ec1544023b042d008ec10bc023b03a1008ec15fc023b007d008ec0714023b01f9008ec07ec0a91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x990060c026c0183011700604030e0b7a00c384298030e00da00c382578030e096600c380448030e081200c382038030e096a00c382358030e03d200c382588030e0ac200c380488030e012a00c3804c8030e013600c380998030e0186011d80ef8047601f6011d8292804760dc2011d808e80556026a01558082805560b6a015582a7805560a520155845380556096e0155824b805560a820155824d8055609aa0155824f805560a42015582538128a023b05bd008ec12cc023b0409008ec1d9c023b0325008ec1e5c111500fb8036803ee0b7a00fb8091803ee05fe00fb81bd803ee026a054e8061c12cc018704b50061c11ac018704090061c12bc018700890061c101c018705610061c04cc0187) (ReplayFast.packedGroup 2 0x18300a70060c00d4018300530060c006c018301fd0060c02d4018300c30060c00ec018301f70060c16f4018308530060c01b4018304af0060c12cc018300890060c1024018304070060c12d40183046b0060c24d4018301e90060c12c40183044f0060c2554018303310060c2334018301350060c220c0183008d0060c0c0c0183))))
def a12 : List (Nat × Nat) := [(13,0x3880f907903c015c09804881c408202e), (41,0x1c407c83c81e00ae04c02440c2041), (89,0x1c407f83e41e40ae04902440c002e), (90,0xe203fc1f20f204c02440e206002080bc050019), (93,0x3880f907902b8152092048818005c02c), (94,0x3880fe07c83c815c09203f01f00c002e), (96,0x7101f80f907903c015c09d04c02440e2041), (97,0x7101fc0f907903c015c0a904e82440e206002080bc040019), (102,0x1c409704b023c11807f03f01e409e03f01f008203001780b4040019), (125,0x3880fe07c83c81c00ae0548278122071030010405e02c), (143,0xa081940aa03c01c00c805a019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb58204802d6080e00b58258802d60d0600b58402802d610aa00b5803d802d60e0a00b58015802d60d0a00b58097821b2014f03e50053c16f4014f04b30053c1024014f04af0053c101c014f00930053c0244014f06f10053c18c4014f06830053c002c028d0053849a8014e0b7a0053801a8014e0956005383c48014e0af6005382548014e094a005382508014e09c20053824b8014e03c2005383b38014e0f66005384588014e095e005382598014e0112005382048014e080e0053825a8014e08d6005380f48014e10a6005380ac8014e114e0053842d8014e12160053846c8014e0f7e005384708014e069e005380378014e011e005380488014e012a0053804b8014e0132088c801ac12c4006b044f001ac1d9c006b04b5001ac118c006b01dd001ac1154006b062b001ac1e1c006b06b3001ac176c006b01d1001ac074c006b045f001ac0724006b05fb001ac1894006b01d7001ac116c08b1002381098008e0e420023824f8008e0946002382538008e0b7a002382598008e08120023825a8008e08d6002383b38008e0962002382578008e0956002381428008e073e002383d98008e0f12002380218008e026e002382818008e0126002380488008e01ba002380168008e0626002384298008e02ea002381688008e07ca002383ae8008e0d020023838c8008e0ebe002383828008e004600358017800d6018e003581c7800d601a2065a800dc16f4003704af000dc12cc00370089000dc102400370407000dc12d40037046b000dc24d400370767000dc00d4003701fd000dc029c00370053000dc006c016b004d005ac02d4018301df0060c1f9c018303b10060c12dc018304c10060c1704018304d50060c1484018304a70060c128c0183049f0060c126c018308d50060c01a4018300510060c02e4018301d90060c00fc0183008f0060c024c018300990060c026c018306e70060c040c018305670060c169c0ad100b98034802e6095e00b98259802e6011200b98204802e6080e00b9825a802e608d600b9801d802e6011e00b98048802e6012a00b9804c802e60136088a805ac16f4016b0935005ac02e4016b003b005ac00fc016b0329005ac214c05c9004d81c88013603be0398800dc014c003700a7000dc00d4003701fd000dc16f4003704af000dc12cc00370089000dc102400370407000dc12d40037046b000dc1d9c003704b1000dc006c009b006d0026c02d4009b00c10026c01340187003f0061c1e94018704970061c126c0187049f0061c128c018704a70061c1484018700c300a7c077c029f02e100a7c0b74029f04d500a7c04d4029f010500a7c16d4029f04b700a7c0234029f074900a7c0264029f009b00a7c0274029f011700a7c04cc029f052700a7c053c02ab052502a04030e0ece00c382de8030e0f4a00c3824b8030e093600c3824f8030e094600c382538030e00da00c382578030e096600c380448030e081200c382038030e096a00c382358030e126a00c382588030e095600c381768030e05d200c3809a8030e020a00c382da8030e011a00c383a48030e013200c3804e8030e018601558293805560a4a07768026c0304009b00350026c07f4009b00a70026c014c009b001b0026c02d4009b006d0026c16f4009b04af0026c12cc009b00890026c1024009b04070026c12d4009b046b0026c07a4009b04b10026c1584009b00930026c0244009b00990026c026c009b01170026c04cc009b004d00aac077c02ab014f00aac149402ab06e100aac055402bb013500aec041402bb05b500aec054c02bb05a300aec14cc02bb052900aec20a402bb04f300aec169c02bb03e500aec040c0a25015582578055609660155804480556096a0155823580556081201558203805560ac20155804d805560dc20155804c805560a4a015580498055600da015582de805560ece015583fc805560f2e01558170805560a3201558373805560206015582d38159a029f006d00a7c07f4029f05bd00a7c12bc029f04b300a7c0224029f040900a7c101c029f04b500a7c11ac029f055100a7c12c4029f08d500a7c048c029f037700a7c0af4029f049b00a7c0dec029f04b700a7c127c029f013500a7c0414029f05b500a7c128c029f077900a7c129c029f052100a7c1354029f054100a7c04b4029f053502bf401360966004d825a8013608d6004d820480136095e004d804480136080e004d82b0801360266004d804d801360132004d80488013600da004d80fe80136126a004d80f4801360962004d8255801360186004d8028801360a4a004d837080136029e004d808e80136026a004d8082801360b6a004d80a9801360a66004d82948013608ea004d8279801360d06004d831b80136009a01558094819b2023b04b3008ec0144023b009b008ec0264023b0093008ec16f4023b04af008ec0224023b0409008ec101c023b04b5008ec11ac023b0767008ec03d4023b0349008ec092c023b02ed008ec1f0c023b06e7008ec040c023b0521008ec129c023b04a3008ec127c023b049b008ec125c023b04d7008ec1254023b04c5008ec159c023b05a702b44030e126a00c382558030e026600c3808b8030e013600c380368030e03fa00c382de8030e095e00c382598030e011200c382048030e080e00c3825a8030e08d600c382a88030e096200c3846a8030e024600c381c18030e093600c381c28030e058200c3824f8030e026a00c380828030e0b6a00c382518030e0ef200c382538030e0eee00c380968030e0a6a057e8060c00d4018301fd0060c029c018300530060c006c018300b50060c01b4018305bd0060c12bc018304b30060c0224018304090060c101c018304b50060c11ac018301e90060c12c4018308530060c030c0183003b0060c229c018304970060c126c0183049f0060c128c018304a70060c1484018300c1008ec077c023b00fb008ec0c94023b0321008ec1354023b0135008ec0414023b05b5008ec12dc023b008d008ec1d24023b0099008ec0274023b0527008ec14940a81) (ReplayFast.packedGroup 3 0x4a50005c1284001704e10005c125c001704d70005c12540017019f0005c0784001707b30005c22c40017039f0005c1c840017049f0005c128c001704a70005c12bc001704b30005c0224001704090005c101c001704b50005c11ac001704b10005c113c0017036b0005c211c001701650005c236c001708590005c21dc0017038d0005c0e3c0017021f0005c0c4c0017083f0005c055c0017020f0005c1ee4001703890005c001c001700a70005c022c001700b50005c00cc001706f10005c18c4001701e50005c002c014705e50051c159c014701470051c079c014700490051c028c0d8d00b581f2802d6126a00b582de802d6006a00b58255802d60f1200b582bd802d6095e00b58259802d60112))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80448002e0812000b82038002e096a000b82358002e0962000b82278002e0aa2000b8005801be07ee006f80378028e0afe00a380478028e0dce00a380488028e012e00a384638028e0f3200a3810581da2001709350005c16f4001700350005c014c001702d10005c0f940017033d0005c1d9c001704ab0005c1e240017057b0005c12a40017) (ReplayFast.packedGroup 1 0xb849a8002e0b7a000b801a8002e00a6000b81688002e03c2000b83b38002e0f66000b82578002e0966))))
def a13 : List (Nat × Nat) := [(5,0xe203e41e40f107082b812204101700a4040019), (13,0xe203e41e40f00570260122041), (17,0x7101fc0fc07902b813009103e018408202e), (26,0x3880fd07c83c81e2092), (38,0x3880f907903c015c09203e01c00c002e), (41,0xe203e41e40f107082b813a09102080b8040019), (83,0xafc1c40a0817009a049020808003a019), (90,0xd5e1c408c03e41e40f1070827c13809104081fc0dc04f024810405802000f0074032008), (92,0x155038804101780b403e019), (142,0x7102820fe07e03c813809803f01f008203001780b4040019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8782108021e0b620087807c8198a00df04ab0037c1e2400df057b0037c12a400df04a50037c128400df049d0037c16f400df04b30037c102400df04b50037c11ac00df07670037c12bc00df07250037c137400df03350037c08ec00df03670037c0be400df049b0037c135c00df01370037c127c00df04950037c140c00df04a30037c131400df002d02534016e0b7a005b84298016e126a005b801a8016e0956005b84588016e0442005b82578016e0966005b80448016e0812005b82038016e096a005b82358016e03d2005b83b38016e0962005b80238016e00d6005b80478016e0136005b80998016e00b6006f83b6801be0662006f8196801be092e006f809b801be0936006f82d7801be0e1e006f8010801be093e006f83bb801be094e04a2802dc12bc00b704b3002dc022400b70409002dc101c00b704b5002dc11ac00b7006b002dc023c00b7009d002dc026c00b70095002dc024400b70047002dc084c00b70935002dc16f400b70035002dc12ac00b70767002dc154400b70019002dc240c00b7075b002dc1d3400b70885002dc1d6400b7007d002dc151400b707db002dc004400b7042f002dc12ec00b7005b0037c1ffc00df011b03ea4016e126a005b82de8016e006a005b82558016e0976005b80a18016e0966005b82578016e0112005b82048016e080e005b825a8016e08d6005b80478016e012a005b800c8016e0eb2005b83a68016e0122005b83ad8016e08a6005b84298016e1162005b83b38016e0496005b80d88016e0faa005b80cb8016e11ba005b8115823ca00a709350029c16f400a7001b0029c00d400a704ab0029c1e2400a7057b0029c12a400a704a50029c128400a7049d0029c126400a7000b0029c22c400a704af0029c12cc00a700890029c102400a704070029c12d400a7046b0029c1d9c00a707fb0029c08c400a702610029c125c00a704d90029c126c00a704cf0029c127c00a704c50029c128c00a704a70029c148400a70053002dc135400b701e1002dc067c00b7005b0037c095400df006f0043c07f4010f01c30043c059c010f08ab0043c21d4010f01490043c1774010f025d0043c01a4010f00510043c087c010f00270043c023c010f05110043c026c010f0599031e401be126a006f82de801be0036006f801a801be00b6006f812a801be0956006f83c4801be0ece006f83fd801be092e006f824d801be093e006f8251801be094e006f8290801be00a6006f826a801be033e006f80f0801be0af6006f8254801be094a006f8250801be093a006f8005801be095e006f826e801be1072006f8035801be00de008781008160200df04af0037c12cc00df00890037c102400df04070037c12d400df046b0037c023c00df009b0037c024c00df019f0037c078400df05bd0037c00d400df09350037c08c400df07670037c12ac00df07890037c15ec00df04a90037c129400df04a10037c127400df04990037c098400df04d90037c133c00df04c50037c1fec00df02750037c212c00df08db0037c216400df028f0037c087c00df06dd0037c198400df067d0037c020400df00130037c1b5400df03eb02b34016e0036005b849a8016e0b7a005b801a8016e0956005b83c48016e0ece005b83fd8016e092e005b824d8016e093e005b82518016e094e005b82908016e00a6005b826a8016e033e005b80f08016e0af6005b82548016e094a005b82508016e093a005b80058016e1162005b825a8016e02b2005b842d8016e1216005b83df8016e04ea005b84708016e0b0204dc8029c1d9c00a707fb0029c125c00a7049b0029c127c00a704a30029c129c00a705210029c16f400a7001b0029c00d400a709350029c08c400a704ab0029c1e2400a7057b0029c12a400a704a50029c128400a7049d0029c126400a702610029c136400a704cf0029c131400a7029f0029c12ec00a708b10029c0a8c00a7000b0029c12bc00a704b30029c022400a704090029c101c00a704b50029c11ac00a705510029c12c400a701370029c140c00a700970029c026c00a7009d0029c037400a701330029c014c00b701f5002dc214c00b70907002dc00c400b7084b002dc052400b700c9002dc137400b70839002dc01ac00b7070f002dc16bc00b7057d002dc0fec00b706d9002dc1e8c00b70219002dc108c00b70289002dc138c00b703ed002dc203400b7065b002dc11e400b705a9002dc02c400b70705002dc1dd4051d005382598014e08120053825a8014e08d6005382de8014e0036005384588014e126a0053801a8014e0546005382578014e026e005382818014e02660053804a8014e0ece005383fd8014e092e0053824d8014e093e005382518014e094e005382908014e0462005382558014e0f12005382bd8014e0952005382528014e09420053824e8014e0932005381308014e09b2005382678014e098a0053814f8014e0976005380058014e0112005382038014e0aa2005382588014e04ba0053806a8014e0e1a005383fb8014e0e0a005383c08014e0046005381358014e0292005380348014e00a2005381ff81692004704b10011c12bc0047006b0011c0fe40047059902474002e126a000b82de8002e0036000b801a8002e0956000b83c48002e0af6000b82548002e094a000b82508002e03d2000b81428002e09c2000b824b8002e00160023801d8008e007e0023845380b42001709350005c16f40017001b0005c00d4001704ab0005c1e240017057b0005c12a4001704a50005c1284001704e10005c125c001708b10005c008c001703950005c067c001701e10005c0e7c001702850005c12bc001704b30005c0224001704090005c101c001704b50005c11ac001704b10005c113c001707670005c014c001702d10005c0f940017000b002dc1c9400b708d5002dc070c00b70167002dc21d400b7068d002dc1db400b7020b002dc069c00b70027002dc24e400b7056b002dc0e2400b70033002dc024400b70087002dc156400b705c3002dc023c00b70125002dc016c08fd) (ReplayFast.packedGroup 3 0x35d0060c1c740183015904854028e0b7a00a384298028e006a00a382598028e081200a3849a8028e0ece00a380438028e02b200a384858028e0fb600a3848180c0a010f04ab0043c1e24010f05bd0043c12cc010f04090043c1d9c010f04d50043c0c8c010f05210043c240c010f04a70043c200c010f04a30043c125c010f049f024d4016e0b7a005b84298016e006a005b84588016e0442005b82578016e0966005b80448016e0812005b82038016e096a005b82358016e126a005b81128016e00de005b80358016e00b6008780478021e00a2008781fb8021e01220087804a8021e012e0087804c8021e0136008782bb8021e0dde008783d18021e0d1e008783c28021e019a008780848021e0216))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a5002dc128400b7049d002dc1d9c00b70853002dc016c018700a30061c0304018704dd0061c0cd40187023b0061c0be4018704d70061c02e401870495026240306040200c1849a80306010e00c180f080306033e05808051c24d4014705bd0051c00d4014704ab0051c1e240147057b0051c12a4014704a50051c12840147049d0051c028c0183) (ReplayFast.packedGroup 0 0x2dc24d400b705bd002dc00d400b704ab002dc1e2400b7057b002dc12a400b7))))
def a14 : List (Nat × Nat) := [(5,0xe203e41e40ae04c024408202e), (17,0x15503880ae04f017808202f014809404001f), (41,0x1c407c83c815c0980488104040018), (45,0xe203e41e40f1054027413009102080bc040019), (55,0x7101fc0fc05402780f806102080a0040019), (67,0x3880fc07002780f806002080bc052019), (81,0xe203e41e40f1054027412206002080bc058019), (96,0x3880fc07c83c415009e048818008202f01680a4040019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b30002c0224000b04090002c101c000b04b50002c11ac000b04b10002c113c000b071d0002c211c000b01650002c236c000b08590002c21dc000b03550002c0d5c000b021f0002c0be4000b083f0002c055c000b020f0002c1ee4000b03530002c029c000b008b0002c023c000b005f0002c0014003b0873000ec021c003b0831000ec2154003b0131000ec01ec003b001d0019c1a140e09000580ab8001609460005825380016033e0005849a800160b7a0005801a800160956000583c4800160af600058254800160966000582048001609620005822780016096a000582578001601020005802b8001610da000580198001610620005805a80016000a01468043c16f4010f083f0043c083c010f01570043c0f94010f019f0043c12bc010f04b30043c0224010f04090043c1924010f08730043c079c010f00b50043c078c0bcd005f81f28017e095e005f82598017e0112005f82048017e080e005f82588017e00ee005f802f8021e10e606828001c016c000705bd0001c00d4000708b10001c0884000704af0001c12cc000700890001c1024000704070001c12d40007046b0001c24d4000701e90001c0894000700470001c01ac0007008f0001c025c000700990001c026c000700030043c0144010f011d0043c0304010f03f70043c1ba4010f069b0043c1e3c010f05890043c1ebc010f01f50043c1e8c010f068f0043c221c010f04210043c16c4010f03dd0043c03b40cd5000380358000e095e000380238000e0b7a0003801a8000e11620003849a8000e0962000382278000e0ece000380018021e03ea00878043802be03c200af80cf802be02ae00af80d9802be10ae00af846f802be0f7200af8057802fe043e00bf8086802fe10b203728057c12bc015f04b30057c0224015f04090057c101c015f04b50057c11ac015f006b0057c023c015f009b0057c024c015f09350057c16f4015f00350057c12ac015f07890057c15ec015f07670057c15dc015f00810057c21b4015f08170057c08cc015f02d50057c0b64015f04c504894021e095e008782598021e0112008782048021e080e0087825a8021e08d6008780358021e011e0087804b8021e0126008780238021e126a008782de8021e006a008782558021e0f12008783b38021e09aa0087816f8021e06f2008782908021e07ca008784238021e094e008783948021e0daa008782518021e0de2008780408021e093e008782c48021e0936008782d38021e092e00878401823da000704af0001c12cc000700890001c1024000704070001c12d40007046b0001c01ac0007008f0001c02740007009b0001c0254000700910001c024c000700470001c24d4000705bd0001c00d4000704ab0001c1e240007057b0001c12a4000704a50001c12840007049d0001c1264000708b10001c1d9c000702030001c021c000701e10001c067c000700030057c1fd4015f03030057c21b4015f08590057c0204015f021f02bb4000e03c2000382578000e0966000380448000e0812000382038000e096a000382358000e00d6000380478000e013a0003804d8000e012a000380488000e008e000382de8000e006a0003849a8000e0962000382278000e0ece000382a88000e0032000384818000e1276000382958000e110a0003803e8000e0fb6000381058000e0e260003800a8000e04460003846d8000e0c02000383d58000e043607868000c006c0003000b0000c014c0003005b0000c24d4000305bd0000c00d4000304ab0000c1e24000308b10000c12cc000304090000c12d40003046b0000c12c4000304af0000c084c000300010001c1c94000703670001c01bc000702b70001c126c000701370001c05d4000703e50001c127c000705030001c128c000700930001c0244000700dd0001c129c0007075d0001c1a04000707050001c02fc000700c70001c00bc000707d10001c196c000700af01ab400060036000180058000600a60001802d800060b7a0001801a8000611620001811080006095e000182598000601120001820480006080e0001825a8000608d60001849a8000603d20001811280006008e0001803580006011e000180498000601220001804a80006012e0001804c8000601360001822e80006035a000180008000e00a20003808e8000e07ee000383748000e0d36000383c78000e0b12000383d78000e0d1e000384438000e0842000382d88000e07ba00038076819aa000309350000c014c000304af0000c12cc000300890000c1024000304070000c12d40003046b0000c002c0003006b0000c023c000300930000c0244000300950000c16f40003001b0000c00d40003009b0000c06b4000300970000c1174000301330000c011c000302130000c12ac000308b10000c0884000301e90000c0894000307670000c12c4000300c30000c05d4000300010001c04dc000700210001c16bc0007070f0001c1ec4000701c70001c129c0007010d0001c128c0007071f0001c1eac0007049f0001c0704000707750001c126c000704970001c1c9c000707a50001c211c000703e50001c00bc000707290001c1a04000706d50001c062c000700810001c169c0ad100018257800060966000180448000608120001820380006096a000182358000600d6000180478000601360001804880006012600018023800060b7a0001801a8000611620001849a8000603d20001807a8000606920001812580006070a00018176800060f86000184238000607ca000183ae800060e36000181d4800060daa000180008000e000600f98378803e6010200f98274803e60b1200f9836e819aa018704af0061c12cc018700890061c1024018704070061c12d40187046b0061c023c018700930061c24d4018705bd0061c00d4018704ab0061c1e240187057b0061c12a4018704a50061c12840187049d0061c1264018707670061c1fd40187061b0061c1db4018703190061c0c0c018703e50061c212c0187019d0061c0594018706d50061c235c018700810061c079c0b11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x182528000609420001824e80006001600018257800060966000180448000608120001820380006096a00018235800060ece0001802d80006000200038001800160e4a000581ae8001609ba0005819a8001604760005815b8001609360005826b80016093e0005824a80016098a000580028007600d2001d8028800760172001d80478007605f2001d804880076013608708002c1c94000b049b0002c127c000b04a30002c129c000b05bd0002c00d4000b09350002c08ec000b03350002c1d9c000b04ab0002c1e24000b057b0002c12a4000b04a50002c1284000b049d0002c1374000b04d70002c1254000b04c50002c0adc000b03e50002c067c000b01e10002c22c4000b03670002c12bc000b) (ReplayFast.packedGroup 2 0x1c16f4000701fd0001c22ac000700350001c22c4000704af0001c12cc000700890001c1024000704070001c12d40007046b0001c24d4000700a50001c0e140007013700454000600a60001849a800060b7a0001800d80006006a00018255800060f12000182bd800060952))))
def a15 : List (Nat × Nat) := [(0,0x1c407c83c815c0a804c0244082020), (1,0xe203e41e40f1054827412206102080b0040019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17800b8006600ca001983d18006603f2001981fd8006610c6001983d8800660f0e0019802c800660152001982ef80066043a054a800bc01ac002f04af000bc12cc002f0089000bc101c002f0577000bc19f4002f0661000bc0164002f01e7000bc004c002f0777000bc1794002f05e7000bc146c002f0567000bc0284002f01e5000bc078c002f07a3000bc0fac0d91000380358000e03c2000382de8000e006a000382578000e0966000380448000e08120003849a8000e096a000384858000e10b60003813a8000e0516000383df8000e00a2000381478000e0dde0003803381e3a0003000b0000c16f40003001b0000c00d4000308b10000c12bc000304b30000c0224000304090000c101c000304b50000c11ac000309350000c07a4000304b10000c113c000300530000c0004000701c30001c059c00070003000bc005c00330019000ec01a4003b0051000ec023c003b0093000ec0264003b009b000ec0474003b001d001bc07d4006f0875001bc0914006f0341001bc0b7c006f0087001bc1b9c006f0103001bc1b74006f063f001bc169c006f04e9033540076095e001d8259800760112001d820480076080e001d825a8007608d6001d8047800760136001d80b3800760386001d849a800760956001d83c4800760af6001d825480076094a001d825080076093a001d824c800760962001d8227800760ece001d800e800de0646003783fa800de03c2003780cf800de010e003782ee800de043e0474800ec12bc003b04b3000ec0224003b0409000ec101c003b04b5000ec11ac003b008f000ec026c003b0095000ec0244003b0093000ec24d4003b04b1000ec113c003b0767000ec24ec003b020b000ec0074006f01e1001bc067c0d19001d83a0800760956001d83c4800760966001d826a8007605be001d82c2800761056001d820781cf20033001b000cc002c00330053000cc000400330003000cc005c003305bd000cc07f4003308ab000cc059c003301c3000cc24d400330035000cc12ac00330789000cc15ec003304a9000cc22c4003304af000cc12cc00330089000cc102400330407000cc12d40033046b000cc12c40033044f000cc1d9c00330551000cc235400330379000cc0e14003302c1000cc126c003301e1000cc067c00330875000cc0f940033049f000cc1a3400330303000cc082c003301a7000cc0064003b0027000ec1c2c003b056b000ec12f4003b0091000ec00dc003b007f000ec1564003b008f000ec1bb4003b0127000ec018400f9001782de8005e03fa001784558005e02ce001780e18005e126a0017801a8005e0956001784588005e095e001782598005e0112001782048005e080e0017825a8005e08d6001780f48005e0962001782278005e0ece001782a88005e04260017800e8005e00d2001780288005e011e001780498005e01220017804a8005e01320017804d8005e023a001780d68005e0f5e0017809b8005e0b5e001780198005e02ea0017802d8005e09460017824f8005e09360017824b8005e0f4a001781f28005e0dce001780818005e0eba001784548005e00be001780438005e0dba0017831f8005e0e46001782d38005e005e001783358005e0f8a0017800b8022e09d2008b81f08144a010f04af0043c12cc010f00890043c12d4010f046b0043c12c4010f01fb0043c01dc010f06130043c078c0d21005f83c48017e0f62005f808f81c1200b70137002dc12cc00b70051002dc01a400b704af002dc022400b70409002dc101c00b704b5002dc11ac00b7008f002dc026c00b707af002dc04cc00b70099002dc1e2400b7057b002dc154400b704b1002dc129c00b707b1002dc0ffc00b7011f002dc1a3c00b705a1002dc203400b7021d002dc131c00b70199002dc141c00b7021f002dc11d400b700790327400ce095e00338259800ce011200338204800ce080e0033825a800ce08d600338047800ce013200338048800ce012600338255800ce0f12003382bd800ce095200338252800ce09420033824e800ce0932003382de800ce0ece003383b6800ce0fea00338178800ce092e00338373800ce0206003383ae800ce09b60033824d800ce092a0033824f800ce028e00338251800ce0ebe04a6800ec24d4003b05bd000ec00d4003b04ab000ec1e24003b057b000ec12a4003b04a5000ec1284003b049d000ec22c4003b04b3000ec1024003b04b5000ec11ac003b0767000ec12bc003b08d5000ec0e14003b0337000ec0b04003b04df000ec126c003b0137000ec0f94003b04d7000ec127c003b0503000ec1254003b04a3000ec024c003b0091000ec129c003b075d000ec1a04003b0719000ec1d7c003b0705000ec031c003b067b000ec18c4003b03cd00a34000e0b7a0003800d8000e0002000380fe8000e1156000380298000e00160003849a8000e006a000382558000e0f12000384588000e0ece0003825a8000e10a60003800180076000a001d826a800760646001d81bc800760a42001d805c80076094e001d8401800760946001d824b80076093e049a8002c0784000b01590002c216c000b07bf04704000e0b7a000384298000e02ce000380e18000e126a0003801a8000e0956000383c48000e1162000382578000e0966000380448000e0812000382038000e096a000382358000e03d2000382a88000e0962000380018001600d20005802880016011e0005804880016012a0005804c8001601360005809980016019a0005809b800160f5e000582d780016000a001d845380076092e001d824d80076093e001d825180076094e001d83d88007607fe001d808f800760d1e001d82d080076101a001d810e80076063a001d80cc800760be6001d810f8007608ea001d803c8193a000b01370002c12bc000b04b30002c0224000b04090002c101c000b04b50002c11ac000b00690002c023c000b01330002c0254000b00910002c084c000b04ab0002c16f4000b07670002c02e4000b075b0002c1ffc000b07410002c1c34000b04c50002c1f3c0929) (ReplayFast.packedGroup 3 0x28b000bc0a3c002f0017000cc09d40033067f000cc019c0f1d001782de8005e0036001784588005e126a0017801a8005e0546001780058005e096a001780008005e0956001783c48005e0af6001782548005e094a001782508005e093a0017824c8005e01560017814a8005e03c2001780fb8005e04d6001782578005e0ece001783fd8005e1072001780018005e033e0017812a8005e00720017812e8005e10ae001782588005e02ea001784308005e051e001780868005e0516001782278005e0f72001781448005e00d60017824b8005e09360017824f8005e0946001782538005e0462001781308005e09b2001782678005e098a0017814f8005e080e001782598005e02ca0017842c8005e122a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10001c12ac000707890001c15ec000704a90001c1294000704a10001c1274000704990001c02ac000702950001c067c000701e10001c1d9c000707fb0001c07dc0007000b0001c12bc000704b30001c0224000704b50001c12c40007026b0001c20e40007006b0001c000c002f0255000bc00e4002f025d000bc05d4002f0857000bc2184002f) (ReplayFast.packedGroup 0 0x7001b0001c16f4000700350001c24d40007))))
def a16 : List (Nat × Nat) := [(0,0xe203e41e40ae04c0244082020), (1,0x1c407c83c815c0a804c0244082018), (2,0xfe07e03e41e40f107082ec15c0ac0548274124091), (25,0xe203f013c09c03e0184082030016808003c019), (47,0x3b51abc28206a03301680ac03c01c00c805a019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59000cc135c00330495000cc007400330037000cc00640037001b001dc19840077022b001dc087c0bb100378253800de0326003780c8800de0e3e00378394800de0f460037820181b52003b04ab000ec078c003b013f000ec194c003b05f7000ec1c7c003b0403000ec0fec003b00e9000ec038c003b05c7000ec0ef40ef9001b82538006e0946001b824f8006e0936001b824b8006e0ece001b82578006e0966001b80448006e0812001b82038006e096a001b82358006e011e001b804d8006e013e001b80138006e0962001b82278006e0b7a001b80008006e012a001b83918006e0026001b800b8006e07ea001b826b8006e092a001b802b8006e03fe001b80bb8006e039e001b80498006e0b16001b800c8006e0b0e001b83208006e043e001b81f08006e03da001b800f8006e098a001b80b68006e0aba001b84678006e0a0a018c800cc1c8c003304b3000cc009c003305bd000cc1024003301e7000cc006400370729000dc1b54003703df000dc0fac003704c502cc40066096a00198228800660ece001980a2800660d4e001983558006608be00198245800660d52001980c780066031a001980ed800660312001980c2800660306001982348006608b20019821c8006602f2001982228185a002f04af000bc12cc002f0089000bc1024002f0475000bc11fc002f021f000bc089c0d51001381088004e0902001383ab8004e0876001380d28004e03da001382ce8004e028205ea8005c12bc001704b30005c0224001704090005c101c001704b50005c11ac0017008f0005c0254001700270005c1c24001700930005c1594001700dd0005c12ac001707890005c12c4001705210005c1e440017078d0005c1d84001707050005c1f0c001707570005c123c001700c50005c171c001707cd0005c007c0017000f0005c1d94001703eb0005c04e400170687028f4001e01360007804b8001e126e000782558001e0f12000782bd8001e0952000782528001e0942000782de8001e095e000782598001e0112000782038001e0ece0007825a8001e05ca000783d28001e056e000781608001e02720007824b8001e1072000782dc8001e08a2000784998001e09360007836b8001e093e000783d88001e094e04a28001c24d4000704ab0001c1e24000705bd0001c0004000708950001c224c000704af0001c12cc000700890001c1024000704070001c12d40007046b0001c07a4000704b10001c1c84000703990001c0c4c000702d10001c127c000705610001c128c000700930001c0254000701330001c129c000703c50001c000c000f02130003c232c000f01a90003c056c000f00bd0003c068c000f082b0003c156c000f07f70003c0e3c000f07030003c1c14000f01950003c165c000f03ed0003c178c000f020f035d4000e0e420003824f8000e0946000382538000e09660003825a8000e08d6000382048000e095e000380448000e080e000381cc8000e0ac20003806e8000e012a000380498000e0626000381688000e004e0003819e8000e0482000382558000e0f12000381ca8000e1282000383848000e0aca000383b08000e0e0a000383ab8000e0aaa000380628000e0b8e0003800f8000e116e000383b28000e07d6000381ee814f2000305bd0000c24d4000307670000c006c000308b10000c00d4000304ab0000c1e240003057b0000c12a4000304a50000c12840003049d0000c1264000300010001c000c000f00430003c00ec000f003f0003c001c0017000b0009c1fd400270875016f4002e0b7a000b800d8002e000e000b80fe8002e1156000b80008002e006a000b84588002e126a000b825a8002e10a6000b800282552000f00010003c000c000f003f0003c00ec000f00430003c07dc000f09350003c16f4000f001b0003c00d4000f04ab0003c1e24000f057b0003c12a4000f04a50003c1284000f049d0003c1264000f000b0003c12bc000f04b30003c0224000f04b10003c113c000f07670003c005c000f02b70003c1fd4000f07a50003c0b7c000f00470003c01ac000f07b90003c0784000f02d50003c215c000f00070009c237c002702d90009c004c003304df000cc20f40033006503c74004e0b7a0013800d8004e11620013801a8004e0002001380018004e007e0013849a8004e002e001381768004e0016001380218004e05be001383b38004e0956001383c48004e0af6001382548004e094a001382508004e093a0013824c8004e0076001383fa8004e03c20013842b8004e11be0013816c8004e021a001383d28004e092e0013824d8004e093e001382518004e094e0013816b8004e056e001380fb8004e0962001382278004e0f720013816a8004e000e001380cf8004e04660013840b8004e098a001380358004e095e001380238004e055a001381748004e080e001382598004e02ca0013842c8004e122a001380098006600ca001982fb80066091a0019810c800660f62001982ef8006600b20019805480066043a054a8009c001c0027006b0009c12bc002700470009c12cc002700890009c101c002705770009c19f4002706610009c0164002701e70009c004c00330777000cc1794003308f7000cc146c00330567000cc0284003301e5000cc0f9c0d91001780008005e00060017801d8005e0086001780fb8005e00160017849a8005e0b7a0017800d8005e006a001782558005e0f12001782bd8005e0952001782528005e0942001782578005e0966001780448005e0812001780f48005e096a001784298005e114e001780518005e12aa0017817c8005e092e0017841c8005e00d2001780288005e03c20017824d8005e10b60017824f8005e063a001783df8005e0946001783778005e09a60017803381e3a000700010001c24d4000705bd0001c006c000700350001c12ac000707890001c15ec000704a90001c1294000704a10001c1274000704990001c22c4000704b50001c02ac000702950001c000c002f01fd000bc22ac002f0875000bc0014002f025d000bc00e404a9) (ReplayFast.packedGroup 3 0x3f8227800fe003a003f801d800fe041a003f83ac800fe0b8e003f83cd800fe03da003f80f5817aa007704af001dc011c007704ab001dc12cc00770089001dc101c0077073d001dc1f0c007707cd001dc03d4007706d703ee4006e0962001b82578006e01a6001b800a8123a003304b5000cc12c400330177000cc073c003304a7000cc128c0033049f000cc126c00330497000cc12bc003304b3000cc022400330409000cc101c0033046b000cc24d400330003000cc24dc0033008f000cc025400330027000cc1c2400330093000cc159400330047000cc027c0033009b000cc025c003305bd000cc000400330895000cc113c00330767000cc1c8c00330013000cc005c003301ff000cc0fd40033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e9000cc12c40033000b000cc129c0033001b000cc0064007f0151001fc00fc008705b90021c16d40781003f849a800fe02a2003f8257800fe0966003f8044800fe0812003f8203800fe096a003f8235800fe011e003f804a800fe004e003f8384800fe0126003f82b2800fe008e003f8099800fe0136003f804b800fe0b7a003f844a800fe0962) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5bd000cc000400330895000cc000c003304af000cc12cc00330089000cc102400330407000cc12d40033046b000cc24dc0033008f000cc001c0033009b000cc224c0033) (ReplayFast.packedGroup 0 0xcc24d40033))))))
def a17 : List (Nat × Nat) := [(0,0x7101f20f20570260122041), (1,0x3880fc07c83c81e00ae048810405c020), (3,0x38814107e03c015c0a804e02440f806102080bc05801c), (5,0x1abc3880fc07903c01c00ae04f02700f806102080c005e02c010007c03a010), (9,0x4781fe0f9079037c19e0b804c824812203e01d808003e01d), (11,0xe204e825c0ff07c837808203001780a804c01a), (12,0xe203f01f20f2078038015c0ad05402440c204101600a404001f), (13,0x3880ae04f018409e04101800bc04001f), (14,0x68609404701f80f004e026412208903e01a80c205602a00ec070030014809804001d), (27,0x1ab825011c068833c12203c01c00dc06002f014808003a01a), (29,0x38817e09704a01fc0fc07903c010007c03501680ac05402080c005e029)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9810080026095e000980448002608120009820380026096a0009823580026011e0009804d80026012e0009849a800260956000983c4800260af60009825480026094a0009825080026093a000982de800260002000984498002603de000980f480026044a000984808002605f20009841c80026107a000982c18002607a20008801dc12cc00770409001dc12bc00770089001dc101c007704b5001dc11ac0077008f001dc024c00770099001dc040c00770051001dc08040077009f001dc07a400770027001dc143c0077047f001dc07940077000d001dc14bc007701e7001dc005400770011001dc142400770009001dc0d5c0077019101aa4002609660009802880026095e000980448002608120009820380026096a0009823580026011e0009804d80026012e000983748002607ee0009836d800260aee00098004800ee0856003b8347800ee0a2e003b8087800ee0842003b8075816c2003304b3000cc014400330201000cc24dc003304ab000cc1e240033057b000cc12a4003304a5000cc12840033049d000cc16f4003304af000cc022400330409000cc1d9c003302e5000cc1e94003302e9000cc0ab4003302b7000cc16e400330525000cc1b8400330839000cc20f40033069b000cc1bbc00330583000cc13d400330129000cc0f740cbd000782578001e0966000780448001e0812000782038001e096a000782358001e126a000780018001e126e000780478001e02660007804d8001e012e000782558001e0f12000782bd8001e0952000782528001e0942000782de8001e0002000784498001e03de000783b38001e0962000780038006611960019800c800ee0652003b83d4800ee05f2003b8198800ee0b72003b824b800ee1072003b809a800ee0ef2003b824d800ee0dae003b824f800ee0f62003b82538128a00330935000cc16f400330001000cc225400330003000cc12bc003304b3000cc022400330409000cc101c003304b5000cc11ac00330937000cc023c00330097000cc026c00330133000cc001c003308cb000cc006400770095001dc224c00770027001dc00fc007704a7001dc128c0077049f001dc126c0077083b001dc1c9c0077003b0021c1c8c008700150021c1434008706610021c041c0781003b8000800ee02b6003b80d4800ee095e003b8259800ee0112003b8204800ee080e003b825a800ee08d6003b8047800ee0126003b82de800ee032a003b802d800ee0076004381158010e10ca004380dd81782007704b3001dc009c007704af001dc022400770409001dc101c007704b5001dc11ac0077008f001dc02540077009d001dc14b400770001001dc056c007705bd001dc24d400770893001dc000c007708cb001dc00fc007704a7001dc128c0077049f001dc126c007708d1001dc04cc0077009b001dc025c00770043001dc01640077003b0030c1fdc0781005b81048016e07da005b82cb8016e0d76005b81078178a00b30935002cc000c00b304af002cc12cc00b30089002cc102400b30407002cc12d400b3046b002cc023c00b3009b002cc16f400b308cb002cc000400b3015b002cc224c00b3003f002cc129c00b304a3002cc127c00b3049b002cc234400b30043002cc114400b30027002cc025400b3009d002cc14b400b30133002cc025c00b30093002cc12ac00b30551002cc12c400b306d7002cc24cc00b30053002cc041400b307f7002cc1eb400b30533002cc14a400b305a3002cc19f400b3003b002cc004400b3051b002cc0fb400b30783035d4014e095e005382038014e0dae005380ad8014e0352005382598014e01120053849a8014e0962005382278014e044a005382a88014e0692005381e18014e09f60053834e8014e00fa005380f68014e0d3e005382f48014e074e005380f18014e01d205f68021c12bc008704b30021c0224008704b10021c16e4008705b501e0400fe095e003f8259800fe0112003f8204800fe080e003f825a800fe08d6003f8047800fe0266003f808b800fe0136003f804a800fe0126003f8255800fe0f12003f82a8800fe0962003f8290800fe0f16003f83e1800fe0f9a003f807a800fe026a003f8415800fe0fee003f83bc800fe0b6a003f8382800fe0eee003f81f6800fe025a003f83c181aea00330937000cc12ac00330789000cc15ec003304a9000cc1294003304a1000cc16f4003304af000cc12cc00330089000cc101c00330767000cc0b94003307a5000cc0adc003302ed000cc16e400330497000cc20e400330135000cc1c3c0033049b000cc1b5c0033049f000cc1ec4003304a702514001e095e000782598001e0112000782048001e080e0007825a8001e08d60007849a8001e00060007849b8001e011e0007804d8001e012e0007804a8001e0956000783c48001e0b7a000780008001e112a000784498001e0ece000782588001e000e001981d98006609aa001981db8006606ba001981918006605be001982dc800660a420019825d80066008e0019801380066094e0019836b8006609460019839c80066093e001984758006602020019824d8006607f20019834b80066092e0019840181662000f04af0003c12cc000f00890003c1024000f04070003c12d4000f046b0003c24d4000f00030003c24dc000f008f0003c0254000f00930003c16f4000f00010003c2254000f08930003c07a4000f0007000cc00fc003300190021c1c94008702f90021c126c0087000b0021c127c008704a70251400fe0956003f83c4800fe0b7a003f8257800fe0966003f8044800fe0ece003f8393800fe0fb6003f8181800fe0936003f806c800fe093e003f82538128a003304af000cc000c00330047000cc12cc00330089000cc102400330407000cc12d40033046b000cc24d400330937000cc023c0033009b000cc025c003304ab000cc16f400330001000cc224c003301ef000cc114400330019001fc0ca4007f0901001fc04e4007f05b9001fc1b5c007f0933001fc125c007f07b1001fc126c007f04a7001fc128c093d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a3000cc129c00330521000cc1e2c003307c3000cc12ec003307cd000cc0024003304d5000cc232c003300f5000cc04d400330105000cc023400330749000cc025c0033009b000cc027400330527043440026007a09228003c16f4000f00010003c2254000f08930003c07bc000f04af0003c12cc000f00890003c1024000f04070003c12d4000f046b0003c24d4000f01e90003c0894000f00030003c24dc000f008f0003c024c000f00970003c0264000f009b0003c027c000f00070004c0804001300510004c1834001300190004c040c00130009001dc009c0077003b001fc143c007f047f001fc232c007f01e5001fc14bc007f003f0021c079c008700150021c1b7c0e45000982598002600a2) (ReplayFast.packedGroup 2 0xf05bd0003c0004000f08950003c07bc000f04af0003c12cc000f00890003c1024000f04070003c12d4000f046b0003c24d4000f04ab0003c1e24000f057b0003c12a4000f04a50003c1284000f049d0003c1264000f0007000cc243400330497000cc13740033049b000cc13840033006b000cc127c0033))))
def a18 : List (Nat × Nat) := [(3,0x1c407e03e41e40f005702a0122041), (4,0x5d20e203e41e409c0488184082021), (41,0x38813609403f81f80f9070826412207e03881a80cc05602080c0052026), (45,0x11c07903841b00d0067828012405501d808003e01d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8262800fe0942003f82b3800fe094a003f8024800fe0952003f836b8243a005704b30015c1024005700290015c12bc005700890015c101c005704b50015c11ac0057008f0015c024c005700990015c0064005701030015c1b9c005701330015c0254005705bd0015c001c005701df0015c02b4005701e90015c12c4005700270015c00ac007f034d001fc0d44007f0333001fc08e4007f034b001fc04e4007f055b001fc1bfc007f0755001fc007c0a79002b8259800ae0812002b8257800ae0112002b8203800ae096a002b8235800ae011e002b8049800ae0132002b8081800ae0dce002b804b800ae0e42002b824f800ae0946002b8253800ae0a42002b8000800ae03de002b82de800ae126a002b80f4800ae0ece002b81fb800ae0056003f8026800fe09aa003f81c9800fe0676003f840c800fe11d6003f82db800fe096e003f82b3800fe0a82003f802481b5a005703f70015c12cc005700270015c1024005704af0015c0224005704070015c12d40057046b0015c023c005700930015c0264005701030015c1b9c005701330015c025c005700950015c1c840057049f0015c128c005704a70015c1d9c005704b10015c15940057003b0015c1c24005703e10015c01dc0057001f0015c1b44005706cd0015c159c005705170015c1ed4005704e50015c04dc0057077b0015c17240e0900198398800660932001982de80066000e001980ef80066015a0019800080066112a001980f780066003209068014c12bc005304b30014c0224005304090014c101c005304b50014c11ac0053008f0014c04cc005300970014c16f4005300070014c077c005300ad0014c1154005304630014c0004005308950014c224c005301ef0014c00fc005303150014c0c3c005309050014c0c34005303110014c0bcc005309010014c0bf4005301370014c12dc005304970014c1384005304a10014c1294005304a90014c15ec005300590014c1b5c005308070014c00a40057027d0015c1654005707bb0015c0464121d002982bd800a6061e0029818a800a605e600298257800a6080e00298259800a6011200298204800a6096a00298235800a6011e0029804b800a60dae00298403800a6046a002982de800a60ece00298398800a6093200298177800a609b60029824a800a6098a00298186800a6026e00298099800a6012600298258800a6089e002982c5800a603e200298042800a6010200298015800a60052006782e58019e0a86006782398019e0c9a006783b98019e0a82006781118019e01a2006781f68019e018e006781858019e0c62006780f28019e00ca00678033801fe03f2007f8226801fe0872007f8282801fe097e007f80af801fe0c1e007f82e9801fe040a007f810e81b0a00cf030d0033c0c5400cf01370033c0bcc00cf02250033c16ec00cf06cd0033c086400cf03070033c06ac0a99006581fc80196079a0652802cc08d400b305bd002cc1d9c00b30731002cc126400b302ef002cc136c00b30495002cc131400b30315002cc04dc00b30311002cc12bc00b304b3002cc022400b30409002cc101c00b304b5002cc11ac00b3008f002cc04cc00b300dd002cc025c00b30455002cc154400b304b1002cc01e400b30049002cc012c00b305c5002cc0fec00b3074f002cc016400cb027d0032c1a1c00cb04710032c1e0400cb03090032c089c00cb073b0032c073400cb05fd0032c06dc00cb01af022c40166095e005982598016601120059809b801660266005982588016600f2005982e2801660126005982de801660812005983b380166096a0059804280166005200598339801660b960059834480166105e005983b880166018e0630801fc12bc007f04b3001fc0224007f0409001fc101c007f04b5001fc11ac007f008f001fc16f4007f0007001fc077c007f00ad001fc0004007f0895001fc0064007f003f002cc1c9400b3034d002cc0d4400b3034b002cc138400b30139002cc085c00b304a1002cc12a40949003f8259800fe004e003f8257800fe0112003f8204800fe080e003f825a800fe08d6003f8047800fe0266003f804e800fe012a003f8049800fe0e42003f824f800fe0946003f8253800fe0b7a003f80ef800fe015a003f8231800fe0002003f844a800fe126a003f80f4800fe0aa2003f801f801660a5a0059802c80196009a0065805e80196102a0065809a801960fee006583ce8019607da0065835d801960daa0065831a80196041e006583c180196098e006580f28019603f2006581b480186096a0061822a801860966006180e6801860ba6006180b7817f200b304b3002cc009c00b304af002cc022400b30409002cc101c00b304b5002cc11ac00b3008f002cc025400b3009d002cc14b400b30133002cc025c00b30093002cc1c8400b3049f002cc128c00b304a7002cc12c400b30565002cc00ec00b303e1002cc01ec00b3001f002cc010c00b30137002cc035400b3077b002cc1d4c00b3064f002cc1c1400b304b7002cc170400b304c1002cc1b5c100d004380498010e0aca0043806e8010e012a004383908010e093e004382518010e094e004382048010e095a0043819f8010e0736004383c48010e0272004383828010e0ec2004380628010e0b8e004383b18010e0d0e004383b28010e07d6004381ee8147a007f04b3001fc009c007f0095001fc024c007f0721001fc127c007f04a3001fc129c007f05bd001fc077c007f00ad001fc12bc007f0089001fc1024007f0407001fc24d4007f01e9001fc1544007f04b1001fc0fcc007f0077001fc0124007f0641001fc11ec007f003b001fc02f4007f023f001fc2324007f03ed001fc1aec007f06d5001fc18d4007f0783001fc0f74007f03f9028f400ee0966003b8013800ee012a003b8049800ee095e003b82b2800ee0e12003b837f800ee0eb2003b8382800ee095a0788800cc16f400330767000cc0b2c003302b1000cc0b34003307a5000cc0b4c00330139000cc06d400330497000cc12a4003304e1000cc12940941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f810b800fe0942003f825481292005704b30015c009c005707210015c127c005704a30015c129c005705210015c1f0c005704af0015c0224005704090015c12d40057046b0015c0e44005709110015c1bdc005701370015c1704005705030015c024c005700950015c04cc005705650015c1c240057077b0382400a6003200298398800a60932002982de800a6000200298449800a603de00298257800a6096600298044800a6081200298203800a6096a00298235800a60ece00298047800a601260029804b800a6013200298014800ae0dce002b8081800ae0056003f8187800fe05de003f811a800fe05e6003f8480800fe09b6003f81fb800fe092e003f824a800fe11d6003f82db800fe09c2) (ReplayFast.packedGroup 2 0xcc16f400330001000cc224c00330029000cc0064007f030f001fc01cc05e500198014800660032003f82de800fe000e003f80ef800fe015a003f8257800fe0966003f8044800fe0812003f8203800fe096a003f8235800fe0056003f82b0800fe00ea003f8039800fe06a2003f81a5800fe123e))))
def a19 : List (Nat × Nat) := [(12,0x3880f907903c015c0a8048810405c020), (21,0xe203f81e40f007002b80e0041017008003e01d), (29,0xd5e1c40a083f80c203e010007c03a016), (33,0xa083f81e00e005702700fc06102b010407c03b01700b004001f00e8048020006), (48,0xe203f41e80dc06682b414808c), (50,0x4a0070030014809801a005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67824d8019e093e006782518019e094e006782908019e0f86006780ef8019e015a006784498019e0962006782278019e044a006783b38019e0aa200678033801ce12220073809b801ce0e1e007382da801ce03aa007381fd801ce0db200738073801ce084600738329801ce04320073818b801ce09c6007380f1801ce0356007380f5801ce0a9a007380b5817aa00cf04af0033c011c00cf04b30033c022400cf04090033c101c00cf04b50033c11ac00cf008f0033c04cc00cf009b0033c16f400cf00010033c07bc00cf09010033c125c00cf049b0033c127c00cf04a30033c129c00cf01df0033c02b400cf04550033c224c00cf05b90033c04e400cf00670039c1c3c02f9006782578019e008e006782038019e012e0067836b8019e0966006780448019e0136006782dc8019e0132006782568019e065e0067806d8019e0eee0067849980c12009b04af0026c12cc009b00890026c1024009b04070026c12d4009b046b0026c023c009b01330026c026c009b05bd0026c0004009b01ef0026c008c009b09010026c125c009b049b0026c127c009b04a30026c129c009b00190026c001c009b01df0026c02b4009b08950026c224c009b01e90026c228c009b02a90026c0a9c009b02a50026c04dc009b05b90026c1de402f90023800c8008e0b7a002380038008e03be002380568008e00020023844a8008e1126002382578008e0966002380448008e08120023825a8008e08d6002380118013600da004d80358013606b2004d83e38013606c6004d839280136056a004d82e080136026e004d824d801360a06004d824f801360126004d804a801360266004d8251801360aca004d8415801360ef6004d83828129a004700190011c16f4004700070011c077c004700ad0011c12d4004704550011c0004004708950011c224c004700230026c013400cf00670039c0d6400e7035f0039c04d40a9d006783928019e09360067824f8019e0946006782538019e0966006780138019e095e006780448019e0812006782038019e096a006782358019e011e006780998019e012a006780498019e0962006782b28019e0e120067801d8019e00f600678033801ce026e007380a9801ce0b8a007383e3801ce0b8207048033c1c9400cf049b0033c127c00cf04a30033c129c00cf07670033c12b400cf07b70033c1e2401b1004d8259801360b7a004d8000801361126004d844a80136096a004d80038013608aa004d80ef80136015a004d800c801360046004d801380136095e004d8044801360812004d82038013608d6004d8047801360136004d804b80136012a004d8049801360ece004d80238013600b2004d80268019e00ce007383f3801ce0b32007382c1801ce0c820073802b801ce003e05668033c12bc00cf00470033c16f400cf04b30033c022400cf04070033c1d9c00cf05b90033c153c00cf06d70033c04d400cf07970033c1fe400cf05990033c04040b1d004d825780136080e004d8259801360812004d804480136096a004d823580136011e004d804980136012e004d82de801360002004d844980136112a004d80038013608aa004d80ef80136015a004d800c801360046004d801380136008e004d802c80136012a004d804e801360a5a004d80998013603de004d80f4801360036004d82b2801360092004d80268019e026e0067837f8019e0ef6006783aa8019e0fd6006781f08019e003e0067800781f5a00b303eb002cc01940c69004d825780136008e004d825980136004e004d8044801360812004d820380136096a004d823580136011e004d804b80136012a004d804980136068e004d8124801361222004d83e1801360e02004d83ac801360b8e004d83b180136003e004d82018013607d6004d80078013609ca004d83d1801360a2e06528024c12bc009304b30024c0224009304090024c101c009304b50024c11ac0093008f0024c024c009305650024c009c009300950024c0274009300470024c14b40093009b0024c025c009305b90024c04e4009306d70024c0124009b003b0026c00fc009b0153025640126095e004982598012601120049820480126080e0049825a8012608d6004980478012601360049804c80126012e00498253801260e460049825180126093e0049824d80126006e0049839380126105a004983748012607ee0049833c80126021e0576801bc12cc006f0027001bc12bc006f0089001bc1024006f0407001bc12d4006f046b001bc023c006f0093001bc118c006f00370024c07e4009304030024c1aec009306d50024c18d40093020f0024c1ca4009301e50030400de095e00378203800de096600378204800de01120037825a800de08d600378047800de01260037804b800de006e0049825380126008e0049822a8012608c6004982de8012609620049822780126044a004983b3801260b16004983d1801260f0a00498329801260e3e0049810c8012603c6004980d5801260bde004982f6801260a9a004983f68012602fe004980b5801260aea00498234801260bd6004980af801260892004980f5801260ba60049836a80126039a0728801fc1e24007f04b3001fc12bc007f07b1001fc1c14007f08eb001fc100c0b8d002382578008e0966002380448008e0812002382038008e096a002382358008e011e0023804a8008e005200238011800fe056a003f815c800fe0272003f8082800fe02a600ca8014c0b6c005302e10014c04d40a9d002383b38008e0b7a002383d28008e092e0023824d8008e093e002382518008e094e002382908008e0f86002382578008e0966002380448008e0812002382038008e096a002382358008e011e002380998008e012a002382a88008e0052002384888008e0fd2002381718008e026e0023806a8008e0ef6002383868008e096e00238011800fe0982003f83c0800fe0b8207048014c12bc005304b30014c0224005304090014c101c005304b50014c11ac0053008f0014c0254005301390014c044c005301050014c054c0195) (ReplayFast.packedGroup 3 0x738254801ce121e00738096801ce0a6a007381d5801ce09c60073803c801ce07da0073823a801ce0ede007380418173a00cf04af0033c12cc00cf00890033c102400cf04070033c12d400cf046b0033c023c00cf01330033c026c00cf00970033c16f400cf00010033c07bc00cf09010033c125c00cf049b0033c127c00cf04a30033c129c00cf05210033c077c00cf00ad0033c224c00cf00470033c019c00e703210039c0c7c00e704d50039c0c9400e704b70039c16e400e706d70039c150400e7013503874019e095e006780238019e0966006780448019e0812006782038019e096a006782358019e011e006780998019e01360067804b8019e0b7a006780008019e03de006784808019e092e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d8480801360032004d80038013603be004d8056801361126004d8257801360966004d8044801360812004d820380136096a004d8235801360aa2004d825880136011e004d804d80136022e004d809980136009a00678033801ce05ea0073817b801ce05f60073826e801ce027200738082801ce0ef20073824e801ce0b6a00738250801ce094a) (ReplayFast.packedGroup 0 0x4d82de801360002004d80f7801360046))))
def a20 : List (Nat × Nat) := [(17,0x3880f907903c015c0a8048810404001f), (20,0xe203f81e00e005702700c004101800bc03e01c), (27,0x1ab83880fe07e83e41e00e006782b4132091040010406002f014808003e01d), (31,0x3b51abc38812808e02700e206a03201840ac05402080a404001d), (36,0x1c407f03f41f20f007002b815009c04c82440e2061027010406002f014808003e01d), (38,0x3880f907903c015c0a80488104060020), (44,0x4a023803c01c00c00520260100074034005)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x930006c12c4001b01770006c073c001b00070006c07f4001b00010006c16f4001b044f0006c1d9c001b058b0006c129c001b07230006c128c001b00130006c127c001b049b0006c2354001b08d30006c0144001b050f0006c11fc001b00170006c0794001b000d001cc089c0073052f001cc07ec00730729001cc17fc007301e7001cc05b400730191001cc122c0073050b001cc1194007301bf001cc05340c05000b82578002e0966000b80448002e0812000b82038002e096a000b82358002e011e000b804a8002e004e000b83848002e0126000b82b28002e013e000b804d8002e0132000b82558002e0f12000b83c58002e001600398382800e600a200398292800e60dc20039823f800e6024207768004c24d4001304ab0004c1e240013057b0004c12a4001304a50004c12840013049d0004c0004001300070004c04f4001305bd0004c2254001304af0004c12cc001300890004c12c40013044f0004c1d9c001302e50004c1e94001302e90004c125c0013049b0004c127c001304a30004c129c00130009001cc246400730019001cc1494007306e103bb40066024604de8004c1d9c001305bd0004c1e94001304970004c126c0013049f0004c128c001304a70004c08cc001308170004c1314001302e90004c12ac001304af0004c12cc001300890004c1024001301fb0004c013c001306ad0004c0b04001305250004c1ddc001305190004c16dc001303fd02cc4001e0b7a000780008001e112a000784498001e126a000780038002611620009801a8002610d600098255800260f12000982bd800260952000982528002609420009824e8002609320009800c80026001200398191800e6007202de800cc24d4003305bd000cc001c00330035000cc12ac00330789000cc15ec003304a9000cc1294003304a1000cc127400330499000cc000400330895000cc22c40033086b000cc224c003301ef000cc12bc003304b3000cc022400330409000cc101c00330767000cc12c4003300190020c0104008b09010022c0c8c008b02370022c0cb4008b02f10022c0aac008b02f90022c0cc4008b04970022c20e4008b04bb0022c136c008b006b0022c04dc008b05910022c126c008b04950022c16d4008b00970022c026c008b00dd0022c04cc008b049f0022c1314008b070f0022c128c008b04a70022c1484008b07770022c00c4008b03fb0022c137c008b084b0022c1e8c008b00c90022c0c64008b084d0022c2084008b04d30022c02c408f1004182de8010611620041801a80106003200418255801060f1200418257801060966004180448010608120041820380106096a00418235801060ece004180208011606ba0045816f8011609aa004580238011600d600458013801160a420045804780116094e0045804980116012a0045804b801160136004582518011600b20045824f8011609360045824b801161006004582cc801160b06004583208011600ae0045800f8159a008305bd0020c22c4008300350020c0064008304ab0020c1e240083057b0020c12a4008304a50020c12840083049d0020c12bc008304b30020c0224008304090020c12d40083046b0020c1d9c008300410022c01ac008b07250022c0cd4008b023b0022c0adc008b03670022c1374008b049b0022c04dc008b04d70022c127c008b05030022c1254008b04a30022c024c008b00950022c1314008b00d90253401060b7a0041801a801060956004183c480106116200418257801060966004180448010608120041820380106096a0041823580106011e0041804980106012a004180998010600820045839280116056e004581b3801160936004582b28011610560045809b801160fee0045824f801160e0a004582538128a008304af0020c12cc008300890020c1024008304070020c12d40083046b0020c023c008301330020c026c008300970020c0254008300930020c16f4008308b10020c00d4008300190020c12ac008304b10020c011c008300410022c04dc008b07ff0022c0354008b07790022c1c34008b07f70022c16d4008b07530022c123c008b04bb0022c0044008b000f0022c0114009b00270026c1594009b005903ea401160956004582598011608120045825780116080e004583b3801160aa2004582b980116055a004583e7801160a3607808020c12bc008304b30020c0224008304090020c101c008304b50020c11ac0083008f0020c025c008300950020c024c008305bd0020c00d4008308b10020c12c40083044f0020c03d4008302ed0020c1f0c008300270020c1c040083020d0020c1d64008305c70020c1e6c008301ed0020c100c008301eb0020c17ac008301e30329400660956001983c480066095e001982598006601120019820480066096a00198235800660e42001981898006605a2001981ca80066073e0019824f80066026e00198251800660a06001982538006601260019804a800660266001982b2800661056001983bd81c12000f05bd0003c0004000f08950003c224c000f01ef0003c12bc000f04b30003c0224000f04090003c101c000f04b50003c11ac000f04b10003c001c00330455000cc077c003300ad000cc00640083090d0020c125c0083049b0020c127c008304a30020c129c008305210020c008c0083003d0020c24bc008300470020c01ac008300410022c0c84008b031f0022c2424008b04d50022c12dc008b01350022c0414008b008d0022c16d4008b07490022c025c008b009d0022c149c008b06d702a04010600d6004182de8010600020041844a8010603de00418257801060966004180448010608120041820380106096a0041823580106008a00418494801060082004d8046801360226004d804b801360136004d8099801360ef208f0801ec00f4009b00390026c0b6c009b006d00144008e0b7a002380008008e112a002380f78008e0e620023847c8008e09320023801e8248a003305bd000cc000400330893000cc0064004700230026c013400cf006d0033c01ac05ed) (ReplayFast.packedGroup 3 0x983fb800260e1a0009827080026094200098252800260952000982bd800260ee6000983c08002607fe000984038002601960009803d8193a000700070001c16f4000709350001c02b4000700030004c00240017006d0005c01a40017012301bf40026126a000982de80026015a00098255800260f12000980018002600020009844a80026112600098257800260966000980448002608120009820380026096a000982358002603d2000980478002600360009804c800260136000980048002e001a000b82908002e0f16000b80058004e098607c28006c12cc001b00270006c12bc001b00890006c1024001b04070006c12d4001b046b0006c023c001b009f0006c026c001b00990006c0254001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x982598002601120009820480026080e000983b3800260aa20009825880026059e00098166800260f4a0009816980026096e0009809c80026092e0009800c8002601aa) (ReplayFast.packedGroup 0 0x9809980026012a0009839880026000e000982de8002600020009844a80026095e))))
def a21 : List (Nat × Nat) := [(1,0xe203fc1f20f2078038015c091030810404001f), (3,0x7101f20f205702a0122041), (4,0x38814107f03e41e40f005702440c2041017008003e01c), (6,0xd5c1c407f83e41e40ae0488138082030017808003e01d), (12,0x5fa2e887101f20f2054824812202c), (17,0x1c407c83c81c00ae048810405c021), (30,0x3880fe078038015c09c02080bc04201f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf823f8003e0f2e000f82cc814ba001b00290006c01b405b5000b80048002e0006000b82de8002e0002000b844a8002e095e000b82598002e0112000b82048002e080e000b825a8002e08d6000b849a8002e0962000b80568002e0956000b81d98002e05be000b83c48002e0ac2000b80368002e004e000b826a8002e012a000b804d8002e0a42000b80068002e002a000b808381a5a001300030004c2054001304a90004c1294001304a10004c001c001301fd0004c16f4001300010004c2254001308930004c12bc001304b30004c0224001304090004c101c001304b50004c11ac001307670004c1544001307210004c0e44001300bb0004c02cc0013033b0004c0b2c001303970004c20640013049f0004c15840013091f0004c1b9c001300270004c04d4001304a30004c024c001300950004c02740013009f0004c04cc001306af0004c129c0013059f0004c1fdc001305670004c1e740013001f0004c0fb4001307570004c1904001306bb0004c18d4001303d90004c1e0c0013005d0004c01f40013012b023f4000e0002000380038000e027a000380fe8000e0b7a0003844a8000e095e000382598000e0112000382048000e096a000382358000e0962000382278000e0006000980048002e0016000f80138003e001e001180368004600d2001180918004611aa001181be8004607020011824d80046096e0011809b80046093e00118260800460a0600118251800460b820011804980046012a0011801580046094e001182b2800460e1207048007c12cc001f00030007c0024001f000b0007c009c001f00010007c001c001f013d0007c07f4001f05bd0007c2254001f04af0007c0224001f04090007c101c001f04b50007c11ac001f04b10007c113c001f008f0007c024c001f00950007c0264001f01330007c1594001f07090007c00ac001f07010007c1f0c001f00110007c2444001f01370007c1fac001f06ff0007c1d54001f04b70007c0f84001f001f0007c003c002704c10009c1f5c002705c10009c040c002707050009c2354002704a70009c126c002704a3024f40046095e001182598004601120011820480046080e0011825a8004608d60011804780046012a0011809c800460022001380a981bfa002301390008c12cc002304b10008c113c002304af0008c0224002305bd0008c0004002308950008c001c0023013d0008c1024002304070008c12d40023046b0008c023c0023002b0008c009c002300950008c1c24002300930008c1594002301170008c027c0023009b0008c0264002309350008c12b4002300130008c1f14002300510008c1b9c002305250008c1b840023047f0008c14bc002305310008c00440035002b804a800ae0126002b8106800ae0eb2002b82e3800ae0f36002b80f6800ae03d605ea800dc10c4003704b3000dc009c003704af000dc1c24003704b1000dc1074003700fd000dc2464003700f1000dc048400370689000dc01dc00370643000dc1aec003700d703ab4005e0f12001783828005e024207b08009c12b4002707890009c15ec002704a90009c1294002704a10009c1274002700950009c024c002700070009c07f4002705bd0009c0004002708950009c12bc002704b30009c0224002707670009c048c002708d50009c00640027023d0009c0ce40027049b0009c135c0027049f0009c1254002704a30009c1314002700d902534002e000e000b82de8002e0002000b844a8002e0016001380368004e00d20013809180afa001707670005c16f4001700010005c2254001707a50005c125c0017049b0005c127c001704a30005c129c001708930005c12bc001704b30005c0224001704090005c101c001704b50005c11ac001705510005c12c40017008f0005c02540017009b0005c04cc0017000b0009c0b9c002707e90009c0b8c002701370009c0354002707f70009c1c34002705b50009c1de4002704b70009c123c002708e50009c1304002705990009c1704002704010009c1e040e09000b82578002e0966000b80448002e0812000b82038002e096a000b82358002e011e000b804d8002e0132000b804a8002e0272000b80058004e020a001380a98032a001707670005c16f4001700010005c2254001707a50005c125c0017049b0005c127c001704a30005c129c001705210005c001c001704af0005c12cc001700890005c1024001704070005c12d40017046b0005c12b4001702af0005c0bac001707890005c12ec0017057b0005c12a4001704a50005c12840017049d0005c1264001700190005c1364001700510005c1494001706e10005c1e540017059b0005c15f4001705930005c16dc001703fd02cc400260006000980038002603fa000982de80026095e000982598002601120009820480026080e0009825a8002608d600098005800260012001380158004e0ac2001380388004e00ea0013848f8004e0246001382508004e06da001382528004e042e04a88004c16f4001300010004c2254001304af0004c12cc001300890004c1024001304070004c12d40013046b0004c0b340013000902b04002e0e42000b824f8002e0946000b82538002e0006000b80038002e0b7a000b80008002e112a000b82578002e0966000b80448002e0812000b82038002e096a000b82358002e03d2000b82588002e011e000b80498002e012a000b804c8002e01ba000b80998002e0012000b80138002e0056000b82b28002e0076000b83848002e0272000b803d8002e00160013806a8004e042e001383fb8004e08e2001383a98004e0d0e001382ca8004e0952001383828004e01060013825b8004e098e001384038004e094a001384928004e0a7e001382508004e09c207268005c12bc001704b30005c0224001704090005c101c001704b50005c11ac0017008f0005c1c840017049f0005c128c001704a70005c00ec0017001f0005c0f84001700950005c009c001707090005c0264001700930005c1d9c001707b50005c010c001706e70005c040c0acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf825a8003e08d6000f80478003e013e000f80498003e004e000f80038003e0b7a000f80008003e1126000f83b38003e01f6000f82a78003e00a2000f83578003e026a) (ReplayFast.packedGroup 0 0x3e080e))))
def a22 : List (Nat × Nat) := [(1,0x7101f20f2078038015c091030810404001f), (4,0x7101f20f2078038015c09102080b804001f), (5,0x7101fe0f907903c01c00ae048810404001f), (6,0x7101fc0f007002b813806002080bc03e01c), (7,0x7101fc0f9079038015c091038818008203e01e00ec06e030017808003e01d), (11,0x3b51abc0f606603201580a803b), (21,0x5041f20f205c027013209204401840b603e01d808003e01d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1204 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1204 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1204 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1204 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1204 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1204 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1204 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1204 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1204 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1204 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1204 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1204 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1204 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1204 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1204 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1204 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1204 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1204 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1204 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1204 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1204 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1204 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1204 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1204 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1204 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1204 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1204 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1204 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1204 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1204 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1204 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1204 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1204 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1204 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1204 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1204 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1204 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1204 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1204 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1204 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1204 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1204 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1204 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1204 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1204 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1204 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1204 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1204 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1204 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1204 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1204 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1204 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1204 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1204 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1204 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1204 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1204 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1204 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1204 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1204 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1204 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1204 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1204 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1204 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1204 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1204 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1204 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1204 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1204 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1204 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1204 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1204 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1204 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1204 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1204 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1204 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1204 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1204 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1204 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1204 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1204 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1204 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1204 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1204 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1204 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1204 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1204 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1204 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1204 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1204 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1204 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1204 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1204 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1204 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1204 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1204 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1204 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1204 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1204 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1204 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1204 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1204 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1204 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1204 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1204 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1204 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1204 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1204 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1204 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1204 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1204 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1204 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1204 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1204 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1204 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1204 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1204 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1204 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1204 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1204 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1204 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1204 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1204 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1204 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1204 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1204 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1204 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1204 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1204 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1204 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1204 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 60, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1204 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8444) : outRef i%2≠0 → outRef i/2<1204 ∧ newAt (outRef i/2)=i := by
  by_cases he0_66 : i<4224
  · by_cases he0_33 : i<2112
    · by_cases he0_16 : i<1024
      · by_cases he0_8 : i<512
        · by_cases he0_4 : i<256
          · by_cases he0_2 : i<128
            · by_cases he0_1 : i<64
              · have h := routePg0 ⟨i-0,by omega⟩
                rw [show 0+(i-0)=i by omega] at h
                exact h
              · have h := routePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
            · by_cases he2_3 : i<192
              · have h := routePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
          · by_cases he4_6 : i<384
            · by_cases he4_5 : i<320
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
            · by_cases he6_7 : i<448
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
        · by_cases he8_12 : i<768
          · by_cases he8_10 : i<640
            · by_cases he8_9 : i<576
              · have h := routePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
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
          · by_cases he12_14 : i<896
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
      · by_cases he16_24 : i<1536
        · by_cases he16_20 : i<1280
          · by_cases he16_18 : i<1152
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
          · by_cases he20_22 : i<1408
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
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
        · by_cases he24_28 : i<1792
          · by_cases he24_26 : i<1664
            · by_cases he24_25 : i<1600
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
          · by_cases he28_30 : i<1920
            · by_cases he28_29 : i<1856
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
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
    · by_cases he33_49 : i<3136
      · by_cases he33_41 : i<2624
        · by_cases he33_37 : i<2368
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
          · by_cases he37_39 : i<2496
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
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
        · by_cases he41_45 : i<2880
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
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
      · by_cases he49_57 : i<3648
        · by_cases he49_53 : i<3392
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
          · by_cases he53_55 : i<3520
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
        · by_cases he57_61 : i<3904
          · by_cases he57_59 : i<3776
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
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
          · by_cases he61_63 : i<4032
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · by_cases he64_65 : i<4160
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
  · by_cases he66_99 : i<6336
    · by_cases he66_82 : i<5248
      · by_cases he66_74 : i<4736
        · by_cases he66_70 : i<4480
          · by_cases he66_68 : i<4352
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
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
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_78 : i<4992
          · by_cases he74_76 : i<4864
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
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
      · by_cases he82_90 : i<5760
        · by_cases he82_86 : i<5504
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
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
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
        · by_cases he90_94 : i<6016
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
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
              · by_cases he97_98 : i<6272
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
    · by_cases he99_115 : i<7360
      · by_cases he99_107 : i<6848
        · by_cases he99_103 : i<6592
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases he103_105 : i<6720
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
        · by_cases he107_111 : i<7104
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
      · by_cases he115_123 : i<7872
        · by_cases he115_119 : i<7616
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
        · by_cases he123_127 : i<8128
          · by_cases he123_125 : i<8000
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
          · by_cases he127_129 : i<8256
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8444 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8444 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8444 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8444 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8444 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8444 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8444 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8444 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8444 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8444 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8444 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8444 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8444 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8444 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8444 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8444 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8444 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8444 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 52, newAt (1152+i.val)<8444 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1204) : newAt i<8444 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_14 : i<896
    · by_cases he9_11 : i<704
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
