import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x449872580560037fa1fc57ea8d3d8009fe77ea4e6709c0e667f99fc37ea015834e41547f09fa71c8c37c1c6c71a0de5fc17e982f3099091324482607e947211c8814e05347171c5071305281db0ddc38304e824b0dd436f0db813309142e202ec23c08dc23607e81ee079c1e604b812c else (if page < 2 then 0x818204b8048a58230e04915dc57c15d53fa81060258021fee7f29fb04e683670dac36a0da200f0a0020b4dec2094de137708213724dc53a005713a24e8600e03b40ec4e200e74df137a80d602380620067fadfde7f21fad2e6d171495928645b4b6e3ffcb5f44d8b643fd51fd2da0ffb else 0x6209b825f01af6654594064ed86760993344cd533a824a0468081fb58246045807e00c7ed121f561163a451155c81b605a810e027807600a7fc1fe27f31fb2590500a401d008539d009405d4e8539161d53996373d30f455824f4a58d4e3838dce3d502a07c2dd8b832dccb852dd2076)) else (if page < 5 then (if page < 4 then 0x6f1debf6dcdeff6841eb452ed4b052b9eb9641190379798947a8139670553544d5d35c4d81c037579bf57691bfa755dde56ff5d5b76891d847891de476d1d943f1110440d0ff6c219f36809cdd6245d0c624184172b5cb772adcaa675db4d66ddbb46711b326f959cc621db896211883 else 0xee83b812b03b312a43b20ec03af12084700eb04520ea44310ea03a70fe83e20f283a44c8de524dbd6eb5b096be5a8969d595163b58b95a8564d58555d151c51e93b44a5901c39f4e42353c00124b08d21cd86c919705820e843080a042117d81df67801db17c1df4b73e5f0a7029bc8) else (if page < 6 then 0x10d843410c042f10b442c10ac42a10a04261094420107c41c106c41a1060416104c40d12a840c126440a1238409120c471101840310c840210844010fe43f80fd43f40fcc3f10fbc3ed0fb03ea0f843e00f743db0f643d60f543d40f403c90f203c50f103c30f043bf0ef83bd0ef03cc else 0x2b38ac02abc5d62a78a0427f89ef17389d717349bf172c9a3265098725d8940214084b170084220ec5bd20885bc20387e51f0c7b116e078b17087751d604a8127c4971258492122c4891220481120047e11f447c11bc46e11ac46a11a0451114044d113044b112443f10f843a10e4438))) else (if page < 10 then (if page < 8 then 0x193965b572464956f95b8191d49f526c63f523863d520c63c4fad3e718c93e04f6c6304f4c62f4f2462e473d1cc46fd19743b50df43550b54274fd23f38fbe3ed0fa33e30f5c3c18f023be0ef217f4ee83b745fb3b205f93ab0e9e3a30cba32c8caa192cc952cbcb201778b121770aee else (if page < 9 then 0x1f807de1f707d31f487cf1f307c11f007bd1ee87b91edc7b01ebc7ad1eb07a91e9c7a31e7879a1e607971e5478d214484d1e2483d20c8786208c785203c7831f987c41ec877f1e847731dc876e1db476b1d9c7661d947641d8c7781d587551d4874f1d347435b0c6575a39669193d664 else 0x27549d227449be26f49ba26e49b8268899e26709902618981260097f25f497525d097025b896d25ac95f257095a255495328009f025349e427609c025dc93c24ec93724d893424c893024bc92e250884a210484020b882a20a4821208081e207481c203080b202480820188011f907e3)) else (if page < 12 then (if page < 11 then 0x3760dcc36ecd652cb4b1c2c6cb192c3cb092c0cb022c00afe2bb0aeb2ba4ae72b98acc2b24ac82b1caba2ae4ab42ab8aad2aa8aa92aa0aa62a70a9b2a64a982a5ca962a50a922a40a8a2a18a852a10a7c2cd8b312c84a732c4cb0529c8af02b04a9f29aca8d27f49ec27ac9e9277c9d6 else 0x3664d963620d7b35e4d7635d4d7435c8d603574d5c356cd595b14cb959a8cb15998cb05728ca856fd5b932994a0328949c328548f327d48432793ec32513e9324d3dc32453d432413ca323d0ee4380c734358fb53194f073c0cef93bccc583ba4c573b78c563b24c543ab4e9f37b0de0) else (if page < 13 then 0x3ec4fad3eb0fa13e78f9a3e2cf8a3e1cf863e14f6b3d9cf663d58f543bfcef03bbceed3b94ee33b88edc3b6ced93b60ed73b1cec63b10ec33b08ec13aa0ea73a98ea43a68e993a60e963a50e8a3a24e873a18e853a10e823a00e7e37acdde3774dd53740dca371cdc636e0db536c4db0 else 0x30c0b802e40a183720d35a35663596965956f15b556c549a524d492523548c522948151fd47e4f993df4f793d94f5d3d14f3d3ce4f213c74f153c44f0d1cb46f91bd46cd1b046a11a546911964655192464519043b10dd436d0d143390c743110c342cd0ae42b5098425cfcd3ef0fbb)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x5f097a75e91a71622987d5f357ba5ea954a5834e7939f0e7a58d0d4e35313b1586d6194e2960824ac92724a942524a557e50907351cd073355513874e186440271255293cf3822f4e2d4484d081af917c3408cff0380cf91ad05c516d0277099c265093824008f8235053c13604bc12a else (if page < 16 then 0x475da5a7b1849d5e0cdf41b55a6e6461a0460b99167279e8b5c69c465c7cfe45c08a7b49cd03d71edae66bd16fe78edd18745df5372f9cc17d11c5071d9c757d1db986e5df1b7aa5b127c0da426ac1aaf6f09de17741ae07269e136b69c967655ad87649d8e717dc54714da9f696da4d else 0x90019006001f4454fdd3c3cdf84798a6730f8c3d5789528554d4c1284085b57f1617586160155e553c00bc3a316c967958c563000d804d4fc56855a196e95b660dd83520cd83320cb83260c8831e0c683160c4830e0c283060c000ec55e47e00d9149cffe6d757996915a342cc192f)) else (if page < 19 then (if page < 18 then 0x1558bd0b2c31b21a008a018c0500cb82b00ce570d012008b1654f29403c34e48f51353910c225380dce1618c6c4910b6b0d7900d62e435814f4f2a0c560cf01b0e73307cb7840316df05ec8dd3c6800f00402860a0c8e0014571001a97b45378e333cf1798615401530d8c3130c0013 else 0x6ae02b183603ff393485712dd5f43fc8a0a2d0d67357c91ef3f651516858f2c6ae405a577100e0cc444511195dd6ced6e2690d5d801a032f3f61a405c588ae336c24252e03260dc1c4868cc18e5c656fc494830f650ceec57e20d168f4a122174a690b2978e756193319b4e4900dd977) else (if page < 20 then 0xd5818105ac28b06408250a7c2a805cdc246af57847525af07b8019862dd97d601dca56365dcc771ddc55619b7d6c797ef08881c064adca06f6c2d3707d7e35f7589f77117f3786de1d64899275bed80171f1cca74957fd74559a7616926749a01c470181b30600328739006100f4cc1 else 0x61e8c5e485d8a46019932670019b66f992564c473c087c10b46389e71241d995e59f155e4572d651029701f00f02e68b661304b4b642da26218c4f719e450a198903868141ef1a1c0f42c1c464073d247270834f06e4cca33702c806ec1b70b3526f49c03290cd034b40f104340fd040))) else (if page < 24 then (if page < 22 then 0x580c85c3c40df93f793f25308f1137e94c354f91e8445cfdf4fccd6856b81fb71959e171e952454acb7e019c2af3e99a6645d10053ee11d5576c3552b881d301ad3ef59c831843e177e05f86cf2e3886d06782b23820cc7219428904684b12da92023c7dda609257fa70895f10508998 else (if page < 23 then 0x147831269ac4db0a45a3501d4255213c0cb014c1c54fa825405140c65a520d9132526a529910d14f171d548510c57b87c657bd5253c8cb4065ed28553a9c7053518b60c650b12b914eb4d1d20105c99b905d016750e12726b0134d00d59b00941044016161054994d053455ac7bbcf60 else 0x4f053c2216524625054df1ef07c22034856140883c59c40f968709ed56dda212c789ee20e8fbd3c05200013c10519cc5c44401264599d3e83314de101c0877835818f166416d68dcffd5ff01d90194fd30a70fcf00b15f6688084c2824cd012f8674538c05c0d74033018951f689c522)) else (if page < 26 then (if page < 25 then 0x47e41d262b44b439e0a2a12e850b521875915f5cd21eecc211ddc77d2994a642784dd7308cb1120c49ff57807763a2caed2a3103549884e6498c5650a5502a0cfc4fa0c705130a61c4115a9cc75c8902b15914a9067c4e440bc07f090436001bd5ff40b850306a41d73d20ae36add245 else 0xc59bf26fe01a4280852114984cc14e549e01d050e143d27a49e55fb57f4f0524f90126c715c82cb96775b18d002c54f821ff166b57dc96f1ead5d748b4cd32e060d23c50cde5850e172cd018705d818b15586bf05486df62b1c800ab998d661da245754a0e499449a54c43fb0fa43cb) else (if page < 27 then 0x2ea532a137c4e02ea9c4c1a204bc06744bd137866a132c2920a1c44711108670f484cd13e050d13540711448ba857597202bec81b68e5a387000b4a2eac4d6135ca623c917e2643cb923a8877b29857233c8916e2f20f2d2eb8bac4410ba02e41c6c14dd36414418ba66b102c00fc4e1 else 0x20e0)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x5464056849005f8491765078cb786ccc04e849212484921240198ba0849081a22191c81e2a12469fd7645940a768490bcd849212484921248492124849037646ad370025cb9223050408490001442834a103409d14f44f501d409c02688bf2f505a4026c098228c5600d18bdc2f748a4 else (if page < 2 then 0x84904092cb4f5c8492124289a12484921242de61245d56124849033184921244aee124016e12401de12484909588492124019e1240d3a1242c32124028a1245854b7a09ae12484921248492124849212484921248492124849089f849053f849212484921242256124118e1248490eef else 0x8492124849033001f61243b0a12467f2124849212484921243d4212484921248490e3b2f16124849212484921248492124849212484900708492124849212412161248492124849212484921248492124849212484911c62b321248492124020c0525848afa849212444561241a1a124)) else (if page < 5 then (if page < 4 then 0x2055258492124849212484921248492124849212401ea124849212484901dc849212484921244dc61248492124849212484921248492124537805c849212403e8f5b84904762b1a12413b21241038f5e2bee1248490b2f65aa12484921248492124682a12484908db07761248492124 else 0x849009e849212484921248492124849212413ae12484921248492124849212484921248492124849212484921248492124849212484921248492124849212484908dc849212484921248492124849212484921248492124849212484921243d74add1f961240d21c03849007e8492124) else (if page < 6 then 0x849112584921248492124849212484921248492124849212484921248492124067a12484921248492124849212484921241eb21248492124849212484921248490f4384921248492124849212484921248492124849212484921248492124849009f1a9612484921248492124849084e else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124))) else (if page < 10 then (if page < 8 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else (if page < 9 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124)) else (if page < 12 then (if page < 11 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124) else (if page < 13 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else (if page < 16 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124)) else (if page < 19 then (if page < 18 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124) else (if page < 20 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124))) else (if page < 24 then (if page < 22 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else (if page < 23 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124)) else (if page < 26 then (if page < 25 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484904f38492124 else 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124) else (if page < 27 then 0x84921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124849212484921248492124 else 0x2124)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x10407e03b01bfe037013805e5e12d9784a65e11f9784665e111fc05e02b013cb42532d08fcb4223ac05e02d015de02d015802fb01780b40572908fca423329088e7017809c00f9c05e029013de029013801e3e1198f8446f80fc03e017fc03e017007df00f806c02ff807c036017f806c02e00f8e84663a111ba01d00d8036d807c03600bb601f00e806fb00f8074037f00e806c01719088fe03700f805eb80dc03e017ae01f00b801f700f805c00f5c06e01900bd700f806402fb807c032017f806402e0078803c01a009a204f008803e780bc03e00f9e01f007801e7807c01e00b9e02f008803e7807c02200fbc03e011007fc02200f003fc02200f005da01d0088036d008803400b6807401a00bb402200d005f402200d005c9014806401324052011004c900c80440134806402200992029004801e48064012007,0x9e109b309860970095a0944092e091808eb08d508bf08a9087b084e0821080b07f507df07b1078307560740072a06fc06cf06a1067406480632061c05ee05c0059205650539052304f604c8049a046d043f041103e403b8038c035e0330030202d402a60278024b021f01f301c60199016c013f011300e500b70089005c002e0000) else (if page < 2 then (0x2ba14bae8516ba12bfa05d02a8076c815c092019a8851788144092011e205102780468813c092011e205102781269e141a784be9e129a7847e9e119a784469c0ce03701780a004f025011a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9c0ce037017809e04a023003a9612bd605b025802f4812408a009d205902481168812408a009d20510248116c81440920459204702280274812408e045b204902381168813c0920479e049023801f3813c092047ae04f024811e8a12bc5032811400b8a0550228017140ca055022e2812408a005c5032812408b8a05502481168213ba084be8212da084a68211fa0847682119a084468008002080f807803801800830410204101ce0820408203dc1040810407f8204101f80e7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f,0xaee0ad80ac20aac0a7e0a500a3a0a0c09de09b00982096c09560940092a091408fe089a083607d2076e070a06f406c60698066a063c060e05e005b205840556052804fa04cc049e04880459042a03fb03cc039d036e03580342032c0316030002ea02d402be025a022b01fc01cd019e01700142011400e600b8008a005c002e0000) else (0x1b609d04d822f6c13e09d04ddb827c12e087b704f826412fbe0cf04f823f3c15e091047d7827c12208fcd0488234117520990488226040fa071020c081fc0e20418103f81f40837f0b8dfc2837f096dfc2237d0b8df42837d096df42537d088ff03e81ec077fc0fa07b02dff03e81ec0d7fc0ee06701bff03b819c0af710a7dc4293710a0dc425f71096dc42537108fdc423b7108cdc42230207103781b7f81bc09e02fde06702780bf781ac09e02ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813ff81c40de06bfa07103680b7881b40ca02dfa0710368197881b40d602dfa07103681af881a4092029d206702480a7881a40ce029e20690338126be15dfe05f027807ff817c0ae01fbe057027807ff817c0b601fbe05b027807eba159,0x99509660937090808d908aa087b084c081d07ee07bf07900761074b0735071f070906f306dd06c706b1069b066d063f061105e305b5059f05890573055d05470531051b050504ef04d904aa047c044e042003f203c403960368033a030c02de02b002820254022601f801ca019c016e0140011200fc00ce00a00072004400160000))) else (if page < 5 then (if page < 4 then (0xdd06d833413bc20dd06d8337e41c20d904cfc83841b20d7e10688334123c20d10678337b81bc0d0067832818c04eee06f034019e0ca047013bb81bc0d0067831811c04ee106e834419bba0cd06282374419a0c5046e883341960c5cf066832c117b60cf066832f5419a0c5022c001820be05e02e01600a0c10588284083820bf05081070417e0b1020e082fc17a041ff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05f02f01760aa04d00ebe81780bb05902a813403abe05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c036f705b829c12f820b10548247041620af048e082c415e0a9eb05782ac117d60bb05782aeec15e0ab045f482c4152089e905882a414fce0b7057829f9c15e0a9053db82bc1520a7e10608284123c20c1050826704142099048f0830414209dc10508274123820a104e8267841820a104fe0828413e091db05d826c117b60bb04f826f6c13e09b045dd827c13608b,0xdbc0d8d0d5e0d2f0d000cd10ca20c4c0bf60ba00b710b420b130ae40ab50a860a570a0009d109a209730944091508e608b708880859082a07fb07cc079d076e071806c2066c061605c0056a051404be04680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x9e04c024003c0180084e026012001c00c0043f812609003f0043f812007e0098043f012609003e0043f012007c0098043c01200700098043801200600098043381260900270043201260900240043201200480098042e812609001d0042b812002e0098042b01260900160042b012002c0098042a012002800980427812609000f00427012609000e00426012609000c00426012001800980433c18a0c10278114083c5062714089fe07ffb03dfc81e7dc0efea075ef037f581afa40d3be05fdd02eed816f640b3a2051cd026e3811efc07f5e02fab015d480a69c04f3e01f9b00dcc80665c02f2a01593009c880463c01f1a00d8b005c48027fc1f60f7077ff83ec1b60bbff07d83ac177fe0f907b82dffc1f20f706bff83e41ee0e7f9074839c153c20df06e8367841be0cf04ff0837419a09d,0x9a00957090e08d20896085a081e07e207a6076a072e06f206b6067a063e060205c6058a054e051204d6048d04770461044c04370422040d03f803e303ce03b903a4038f037a03650350033b0326031102fc02e702d202bd02a80293027e02690254023f022a0215020001eb01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x6402b81200480170042e815c09001d00b8021fc0ac04801f8058010fc05602400f802c0085602400e602c0087802b012007001600438015809003000b00219c0ac0480138058010c8056024009002c0085d02b012003a0160042b815809001700b0021fc0a804801f8050010fc05402400f80280087802a012007001400438015009003000a00219c0a80480138050010c805402400900280085d02a012003a0140042b015009001600a0021fc09003f008c021f80a304801f0021f809003e008c021e00a304801c0021e0090038008c021c00a30480180021c0090030008c0219c0a30480138021900a3048012002190090024008c0215c090017008c021580a304800b002158090016008c021500a304800a002150090014008c021fc09e04801f803c010fc04f02400f801e00878027812007000f00438013c09003000780219c09e048013803c010c804f024009001e0085d027812003a00f0042b813c09001700780215809e04800b003c010a804f024005001e0087f027012007e00e0043f013809003e0070021e009c04801c0038010ce04e024009c01c00864027012004800e0042b813809001700700215809c04800b0038010a804e024005001c0084f027012001e00e0043f813009003f0060021f809804801f0030010f004c02400e001800870026012006000c0043381300900270060021900980480120030010ba04c024007401800857026012002e00c0042b013009001600600215009804800a0030010a304c0240030010,0x1163111a10d11088103f10030fba0f710f280edf0e960e4d0e040dbb0d720d290ce00c970c4e0c050bc90b8d0b510b150ad90a9d0a610a2509e909ad0971093508f908bd0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000) else (0x2e813c09301d007ad813c09301b007ab813c093017007ab813c02e00f004eb013c093016007bf813809303f0073f013809303e0073c013809303800738013806000e004f3813809302700733813804e00e004f2013809302400732013804800e004ee813809301d0072d813809301b0072b81380930170072b013809301600727813809300f0073f813009303f0063f013009303e0063f013007c00c004e6012607300c78026012607000c7002600c0018009e7026012604e00c67026009c018009e4026012604800c5d026012603a00c57026012602e00c56026012602c00c560260058018009cc024c046018a304c00600273c0980498078031380980498070031fc0fc04801f80f8010fc04801f00e6010fe07802400fc0700087e03c012007c0380043c01200730380043f01c009003e0180021c00900398180021e00e004801c00c0010fe06702400fc04e0087e033812007c0270043381200730270043c019c0900380138021c00ce048018009c010fe06402400fc0480087e032012007c0240043c01900900380120021c00c80480180090010ce064024009c0480087f02e812007e01d0043f017409003e00e8021e00ba04801c0074010e005d02400c003a0086702e812004e01d00432017409002400e8021fc0ae04801f805c010fc05702400f802e0087802b812007001700438015c09003000b80219c0ae048013805c010,0x101e0fe20fa60f6a0f2e0ef20eb60e7a0e3e0e020dc60d8a0d4e0d120cd60c9a0c5e0c220be60baa0b6e0b320b030ac70a8b0a4f0a1309d7099b095f092308e708b80889084d081107c8078c074306fa06be0675063905f005a7055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 10 then (if page < 8 then (0x7e03c00f8070009f8024c0e6070fc070024c0f8060fc07001f00c0013e004981cc0c1e00e004981c00c1e00e00380180027fc0ce04981f809df80ce04981f009df80ce03e0138027e00ce04981c009de00ce0380138027c00ce049818009dc00ce0300138027fc0c804981f8091f80c804981f0091f80c803e0120027900930398123c01900930380123c0190070024004f80190093030012380190060024004f3819009302701233819004e024004ff817409303f00ebf017409303e00ebc017409303800eb2017409302400ebf016c09303e00dbc016c09303800db8016c09303000db2016c09302400dae816c09301d00dbf815c09303f00bbf015c09303e00bbc015c09303800bb8015c09303000bb3815c09302700bb2015c09302400bad815c09301b00bbf815809303f00b3f015809303e00b2b01260730167802b01260700167802b00e002c009f002b01260600166702b012604e0166702b009c02c009e402b01260480166402b009002c009dd02b012603a0165b02b01260360165702b012602e0167e024c0f8023f004981c0047c0093030008f80146060009e4024c090023fc04f024c0f801ef004f024c0e001ef004f01c003c013e004f024c0c001ece04f013803c013c804f024c09001e,0xe8b0e4f0e200de40da80d790d3d0d010cc50c890c4d0c110bd50b990b5d0b210ae50aa90a7a0a3e0a0209c6098a094e091208d6089a085e082207e607aa076e073206f606ba067e0642060605ca058e0552051604da04ab046f043303f703bb037f0343030702cb028f0253022401f501c601970168012c00f000b40078003c0000) else (if page < 9 then (0xf005d02600e003a00c6702e813004e01d00632017409802400e8031fc0b604c01f806c018fc05b02600f803600c7002d813006001b00632016c09802400d8031fc0ae04c01f805c018fc05702600f802e00c7802b813007001700638015c09803000b80319c0ae04c013805c018c8057026009002e00c7f02b013007e0160063f015809803e00b00315809803980b0031e00ac04c01c0058018ce056026009c02c00c6402b01300480160062b815809801700b0031f80a804c01f0050018f005402600e002800c7002a013006001400633815009802700a0031900a804c0120050018ac054026005802800c7f028c13007e00c7e028c13007c00c7e02600f802300c78028c13007000c70028c13006000c7002600c002300c67028c13004e00c67026009c02300c64028c13004800c64026009002300c5d028c13003a00c57028c13002e00c56028c13002c00c56026005802300c54028c13002800c7f027813007e00f0063f013c09803e0078031c009e04c018003c018ce04f026009c01e00c64027813004800f0062e813c09801d00780316c09e04c00d803c018ae04f026005c01e00c56027813002c00f0062a013c09801400780314609e04c0078031fc09c04c01f8038018fc04e02600f801c00c78027013007000e00633813809802700700319009c04c0120038018ac04e026005801c00c7f03f012607e03e7f03f00fc07c009fe024c0f8073fe078024c0fc070fe07801f80e0013fc078024c0f8070,0x110810bf1076102d0fe40f9b0f520f090ec00e770e2e0de50d9c0d530d0a0cc10c850c3c0bf30baa0b610b180acf0a860a3d09f409ab096f093308f708bb087f0843080707cb078f0753071706db069f0663062705de0595054c050304ba0471042803df0396034d031102c8027f023601ed01a4015b011f00e300b40078003c0000) else (0x7e033813807c0270073c019c09c0380138039c00ce04e018009c01cfe06402700fc04800e7e032013807c0240073c019009c0380120039c00c804e018009001cce064027009c04800e7f02e813807e01d0073c017409c03800e80399c0ba04e013807401cf005b02700e003600e7f02b813807e0170073c015c09c03800b8039c00ae04e018005c01cce057027009c02e00e6402b81380480170073f815809c03f00b0039f80ac04e01f005801cf005602700e002c00e7002b013806001600733815809c02700b0039900ac04e012005801cfc05402700f802800e7802a013807001400733815009c02700a00396c0a804e00d805001cac054027005802800e7e028c13807c00e78028c13807000e7802700e002300e70028c13806000e67028c13804e00e64028c13804800e56028c13802c00e7f027813807e00f0073f013c09c03e0078039c009e04e018003c01cce04f027009c01e00e64027813804800f0072e813c09c01d00780395c09e04e00b803c01cac04f027005801e00e54027813802800f00728c13c09c00f0073f81f809803f01f0031fc09803f01cc031f809803e01cc031f80e004c01f00c0018e004c01cc0c0018f007002600e006000c7f033813007e0270063f019c09803e01380319c0980398138031e00ce04c01c009c018e006702600c004e00c7f032013007e0240063f019009803e0120031900980398120031e00c804c01c0090018e006402600c004800c67032013004e0240063f817409803f00e8031f80ba04c01f0074018,0x1197114e110510bc1073102a0fe10f980f4f0f060ebd0e740e2b0de20d990d500d070cbe0c750c2c0be30b9a0b510b080abf0a760a2d09e4099b095f092308e708ab086f083307f707ae0765071c06d3068a064105f805af0566052a04e104a50469042003e4039b0352030902cd0284023b01f201a9016d012400db009200490000))) else (if page < 12 then (if page < 11 then (0x7002a01460600146702a014604e0146402a01460480145602a014602c0147f03f013c07e03e007bf81e009e03f01c003df80f004f01f00e001ef004f01cc0e001efc07002780f806000f78038013c070030007bf819c09e03f013803df80ce04f01f009c01ece04f01cc09c01ee006702780c004e00f7f032013c07e024007bf019009e03e012003d9009e039812003dc00c804f018009001ece064027809c04800f7e02e813c07c01d007bc017409e03800e803dc00ba04f018007401ece05d027809c03a00f7802d813c07001b007b8016c09e03000d803d740b604f00e806c01efe05702780fc02e00f7e02b813c07c017007bc015c09e03800b803dc00ae04f018005c01ece057027809c02e00f6402b813c048017007bf815809e03f00b003df80ac04f01f005801eac04f01cc05801ef005602780e002c00f7002b013c060016007b3815809e02700b003d900ac04f012005801eba056027807402c00f5702b013c02e016007bf015009e03e00a003de00a804f01c005001ee005402780c002800f6702a013c04e014007ab815009e01700a003dfc0a304f01f803df80a304f01f003de00a304f01c003de009e038008c03dc00a304f018003d9c0a304f013803d9c09e027008c03d900a304f012003d6c0a304f00d803d580a304f00b003d5809e016008c03d500a304f00a003dfc0fc04e01f80f801cfe07802700fc07000e7e03c013807c0380073c01380730380073f01c009c03e0180039fc0ce04e01f809c01c,0x112f10f310b7107b103f0ff60fad0f640f280edf0e960e4d0e040dc80d7f0d360ced0cb10c680c1f0bd60b8d0b440afb0ab20a690a2009d7098e094508fc08b3086a082107d8079c0753070a06c10678062f05e6059d0554050b04c20479043d040103c50389034d031102d50299025d022101e501a90160011700ce009200490000) else (0xe005d02a00c003a0146402e815004801d00a38016c0a803000d8051fc0ae05401f805c028fc05702a00f802e0147802b815007001700a38015c0a803000b80519c0ae054013805c028c805702a009002e0147e02b015007c01600a3c01580a803800b0051c00ac0540180058028ce05602a009c02c0146402b015004801600a3f81f80a303f01f3f81f807e03e008ff81e00a303f01c3f81e007e038008ff01e00a303e01c3f01e007c038008ff01c00a303e0183f01c007c030008f801460730307803801460700307803800e0060011ff033814607e0277f03380fc04e011fe033814607c0277e03380f804e011f803381460700277803380e004e011f003381460600277003380c004e011ff032014607e0247f03200fc048011fe032014607c0247e03200f8048011f803201460700247803200e0048011f003201460600247003200c0048011e7032014604e02467032009c048011fe02d814607c01b7802d814607001b7802d80e0036011f002d814606001b7002b81460600177002b80c002e011ff02b014607e0167e02b014607c01656028c0e602cf0056028c0e002cf005601c0058023e0056028c0c002ce00560180058023ce056028c09c02cce0560138058023c8056028c09002cc80560120058023ba056028c07402cb6056028c06c02cfc054028c0f8028f0054028c0e0028,0xf9c0f530f0a0ec10e780e2f0de60d9d0d540d0b0cc20c790c300be70b9e0b620b260aea0aae0a720a3609fa09be098f0953091708db089f0863082707eb07af0773073706fb06bf06830647060b05cf05930557051b04df04a30467042b03ef03b30377033b02ff02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 13 then (0x3f01c00ae03e018005dc00ae039818005de00e005701c00c002efc06702b80f804e01778033815c07002700bb8019c0ae030013805dfc0c805701f809002efc06402b80f804801778032015c07002400bb801900ae030012005d9c0c8057013809002efe05d02b80fc03a0177802e815c07001d00bb801740ae03000e805de00b605701c006c02ece05b02b809c0360177f03f015807e03e00b3f81e00ac03f01c0059f80f005601f00e002cf005601cc0e002cfc07002b00f80600167002b00e606001678038015807003000b3f819c0ac03f0138059f80ce05601f009c02cce05601cc09c02cf006702b00e004e01670033815806002700b3f81900ac03f0120059f80c805601f009002cc805601cc09002cf006402b00e004801670032015806002400b3381900ac0270120059e00ba05601c007402ce005d02b00c003a0166702e815804e01d00b3201740ac02400e8059e00b605601c006c02ce005b02b00c00360166702d815804e01b00b32016c0ac02400d8059740b605600e806c02cfe05702b00fc02e0167e02b815807c01700b2b815807301700b3c015c0ac03800b8059c00ae056018005c02cce05702b009c02e0166402b815804801700b2e815c0ac01d00b80596c0ae05600d805c02cfe07e02a00fc07c0147f03c015007e03800a3f01e00a803e01c0051f80e005401f00c0028f007002a00e00600147e033815007c02700a3c019c0a80380138051c00ce054018009c028fc06402a00f804801478032015007002400a3801900a803001200519c0c80540138090028,0x11f211a9116d112410db1092104910000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c580c0f0bd30b8a0b410af80abc0a730a2a09e10998095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x22803400b14012005b002f002f40396eec36cff03f00fc07c039ff03f01e007e03e01c3f81e007e03981c3f01e007c03981c3f01c007c0398183f01e00e003e01c00c1e00e003981c00c1fc0fc06701f80f804efe06701f80e604efc06701f00e604efe07803380fc0700277e03c019c07c038013bc019c073038013bf01c00ce03e018009dc00ce039818009de00e006701c00c004efe07e03200fc07c0247f03200fc0730247e03200f80730247e03c019007c0380123c01900730380123f01c00c803e0180091c00c80398180091e00e006401c00c0048fe06703200fc04e0247e033819007c0270123381900730270123c019c0c80380138091c00ce064018009c048fe07e02e80fc07c01d7f03c017407e03800ebf01e00ba03e01c0075f80e005d01f00c003af007002e80e006001d7e033817407c02700ebc019c0ba0380138075c00ce05d018009c03afe06402e80fc04801d7e032017407c02400ebc01900ba0380120075c00c805d018009003ace06402e809c04801d7f03f016c07e03e00dbf01e00b603e01c006de00b603981c006df80e005b01f00c0036f007002d80e006001b7e033816c07c02700dbc019c0b6038013806dc00ce05b018009c036fc06402d80f804801b70032016c06002400db381900b6027012006de00ba05b01c0074036e005d02d80c003a01b7f03f015c07e03e00bbf81e00ae03f01c005df80f005701f00e002e,0x105a1039101810070ff70fdf0fc70f8b0f420f060eca0e8e0e450e090dc00d840d480cff0cb60c7a0c310bf50bac0b630b270aeb0aa20a660a1d09e10998094f090608ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103b5036c032302da0291024801ff01b6016d012400db009200490000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x14e097043d3822410f2e089043d1824e8c1172608ba3043c9821e2c10ff40ea055fa075032eb02580afd81ac057b40d602bde06d035f7033809f4819c04fa40ce047ee069033ef034819f4819408bac0cbec0b601bb604b00ddf02d806ef816c097740b601bf605d02ddd02d812fb815c02f7c0ae017b205700bdf02c815ee815408b640aa045ae013a201900a804c0240114009f408203d8203d00ec101e80b6080e4033040720298203901bf5012ca015ea039e404b9405a025b404a005b4052025e806402bb009dc0272c05600b9601b005d601b005cb007802e5803401758034017e00d005ce017003dc01e0078e009003dc012007,0x7b507930771074f073a0725071006fb06e606d106b0068f066e064d062c060b05ea05c905a80587056605450531051004ef04ce04ad048c046b044a0429040803e703c603a503840370031902f802d702b6029502740253023f022c0218020501e401c401a40185017301610140011f00ff00de00bd009d007f005f0040001f0000) else (if page < 16 then (0x3f81f80be05e02ec12603af90708304132093e2839419bfc0fc049824010207100867027812008f045021aa01260288f013c07c02000f806802dfe0e1060827c127bc0a004f824c11d00070830417c0bc05c02bc123900a804c024c1137c0a004f824c11dea0e805802a414dc50668326bc144092048823c109e40ef072033c15e0a2cf057828812408f0425c0100071034013c092030017dd828813e09b04302130416209e03800b805001ebf02000fe07a03b017807d7004001c40d806802800c3a01c5c147bc0be050027c134096d605b028c130097a2049022810c084e106f03701b00d0060fd83ac157de0eb055f783b41d7ce0c7053fb839c14fde0e9073f903a81cc0e405175828f9c147d60e7fb06d826f7c1b609bfb06f836f7c1b60cbdf06b825fdc1be0d7f206d03581a8092db049eb824f0417a09dc105e82efe41820b9f504afa8297d417b7a095bd052fa82cecc12b7a0b3bb05b82ceac1474e0a3a5051d9824e6c1272e093,0xb620b0c0ad00aad0a570a0e09ec09950959091d08b9087d0841080507e207990750070706a3065a060405ad0556053104e804ac04700427040503e303c1039f037d035b031f030a02f502e002be029c027a02580236021401d801c301ae018c016a01480133011e010900f400df00ca00b500a0007e00690054003f002a00150000) else (0x15d011004801400600245c04401200500180090f011004801400600251404401200500180098d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d5d22d3828813c02200f5d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb8e060e607201980c9cf8e2a0e603372c38b83980cdc58dda0e403270236c83680b5b60d5e0d402a580049022810c084009002800c004b005550490240024010afc555049004bab1d041e0070e8071707501ab9f1c541d406aafc08a04302100140060025540450210014004d1065d0640123b51d041e4072eae0f203976b07f01fbb583f00f9d58e5fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698aff55010c0840030013f010007d03d01d00e206e02800f005a011bf02000fe07d037017807c03b8e011407802000e806800b4004001c408203e01e00e0040011bf01fc0fa07a038817807c02f8003841820be05e02c0133cc0d6064031c10df20f207083681b2092ff079037c1a809f0497e033c17c0a004981f003ddc0be05802bc14c08e,0xdd50d8b0d410cf70cad0c7b0c490c170be50bb30b670b350b030ad10a850a530a2109ef09bd0971093f090d08db08a90877080407b807860754072206f006970658062605f405cf05aa0585056d0555053d0525050d04f504dd04c504ad0495047d0465044d0435041d03de035402f00299022801c4016d013100e8009f00490000))) else (if page < 19 then (if page < 18 then (0x12e05701c80dc06401f00dc06002f016808802400e0026e02f014009d04d0233c015808003881b80d805001e00c005a0240064b815c06e02080f805e02a008803a7813005e02480f8076037010007c03a019aa80ce04202000e206e02f013c09204702280f806002000f8012aa021009e0110078012aa0440120084028012406002000e804401c0048f02780bc04101b808003e0190075e01d80dc03e01d00c80323c09e02f00f807602000f807401da00c805802a014009804882301094e09703380e406e02f01500a004f02480f805e01b00b8038014004aa814e08f033811408403701780a004f01f008003e004bf03f810007f03e81c80dc06402f015007c037011004af812c04001f40e206f03580f006002deac70303881bc0c802fae04001c40dc06c02800f806002f013003af808003e81d00d805c01e5f810007f03d01c40ce03e01bcb00e206501e00c005a02afc07203781a80cc06402700b8045d58e06071037819009fc80e005402480d40660320180051c80c005d02d01580a804c00e004a5c06e01f00c005e023be02000fa07a03881940797e04001fc0fa06e02f00ec03f5c08003f81c40ce05e02800f806002f00775638183900e206f03200bf0413a09a04c8232b810007d03881b80a003e01d80c005e02d0075402000e206e02480c0052026008f5638185c01c808003881b80a004901800b6b812006e02800f807603001780b404001d008803b761abeaa021009e02f0078012000fe07103701ac0bc05001f00c0057e00e406a03481980c8048014008b761b0c0be04f00ff4038b81bc09e02fff07c83c81dc0e406f03501820be05102480fd5009001c00c005a029013008003a0110070022b813c07f02780f806002f015008003e01abe04b010007d03d01c407803b01780b6580ac03901c40d406601e00c005a02a01100480140060027203881b40cc02d011004801400600256024009203c01800b4054024010004401c00c9002800f006002000e806802801100700323c09e03f813c07c02f010007c0355502200900420140092030016808002200e00277034019a0be05802bc1440a0049024411c084aa8084027807c01e004b805802a414808f043f5638183900e206f032013ee00f004001c40dc05002481040537007802000fa071034014008202de6067032018e086da05d027813608ae406a033019004401200500180095d03901a80cc0640115140e406a03301900452b03901a80cc0640117202d01580a8022009002800c004,0x1c891bd71b8e1af71a8619fc192e18e2184817d71782171116a115c81514146213e41398130e12b7125311fc118d114110d1106210180fc10f5d0ed30e7a0e3e0da70d370caa0c060bee0ba20b250ab60a770a3809a1090a08800802074306c7063005a60535049b040403b8036f031602a5023401f801bc014d010300b9006f0000) else (0x358824e3803b00f807403200ce80703ba00c1050824c03c0109702b80e206701f00dc06002f0155d004c024c0317401260900086af04981a80cc064bf02000fe07d03380f8076037017dd004e024c03974013c09300f741078024c0e1fc09303f01a80cc064be03f010007f03e81d00d803c01de34057024c05dc505b80dfc81be0d405c028013609904a024ae007103581a00a004f01800b7601700a004c825812955025c0ae03700f806002f01680a401c0048003e41c20de066831418209903074037681c40de064017dd008f028813c05702780f804402000c803ad812003600870830416c09001b0042000e106f036019a0c50500182000c105f02c013a0998003fc1f60f907903ac1bc0d405f02480fdfe0f2070837c1a80928003e41e40e106f034019a0a00490182aa00bc03e00f00247813c05702780f804001f00c803bb81ce0be05d82c015e0a2049023810802ef2070837c1a80cf0497903b81c80be05802bc1520a2049023810928054019c09203801800a4048019ac03881b80d806802800f006002d0150092b812006e02800f806002f016808002200e005f141620a10275702780dc05e01f00c005e026010007c02c00eaa8110048014009e045018008002200fff07903bc1c80af0517903841be0d404f824aaa0440120084028013c08a03001000440114409f049024411e084c805402601120860427e032013804802080f6a012006802800e006002901200800320110076702b813c093047f1415809303280b3a01bb40d4066032702358ff83e81f20f207082f816e092b4c09c00e5a604c0062e8028813c02200f4b015806c02080f005e02d01200335813c09804b821b3817e0b7057f702f81600af055023a3009802c00e006e02000f80640297c09602000fa07a038810407802d0155540050018009bc0ce05f02dc1620ab050027c134090,0x1552153a14f014d8148c141b13e913b71378130712d512a31271122811b71185116210f2108e10450fb80f470efb0e6e0e3f0df60d920d480cbd0c740bf60bb70b460abc0a7309e9097808ee085708270790071006c7067e05f105a8055f0516047f0443040603c703af034c0327030202c30252021601e7019e012d00af007d0000)) else (if page < 20 then (0x9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c00e004001900b00500115803c01800b205602a00623803c01000740340140064700b803c010007402800c88014006002000880300110007d83841b60d80506e02f014009d04d02533815c090047822810de00ef075039819c0aef606f03601ae0c604b4001c20de06e03601a11802c00800320160046e02f014009d04a0233c01620ae05602a0121d00b805802a4148088f607703a01ce0c60537603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e2000f907b03a01b00b8be02000fa07a0360173e81bc0dc06d8328135c00d906b0350190098b8050026412c0940445280d405a026012c0152803400c00520260045f02c015e0aa053023bb817c0b005782a814dfc0df06d035819c09e9601b006002d0150032000e106e03601a00a0d0058028012208e04468028012208e0460223401600a004882381190007c83d01d00d805c6c02e014009904a0222000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811dbc0be050027c13408ec805402401120860425c02c01520a60520223a01700b00548298149e00e907303901900a8fc07803b41d40e40566c030413a0990447903bc1d20e4055f0833c13e093048f502e81580ab04575638185f81fc08003f81f40d206402f013c07d7e07f02000fe07d035817809e03ef005402000fa07103701a007003001680a4011fe0e106e036018209f8c01d40b002000c80222009002800b404001100700223c09e02f00ec04001f00b003b8a0ff074039c17c0b805b82c015355003e0110078012aa071422008402800b40400110060020009c0c1e4023,0x13d4137d132612cf1278122111ca1173111c10c5107b10320fe90fa00f570f0d0ec30e7a0e310de80d9f0d560d0c0cc20c780c2e0be50b9c0b530b090abf0a760a2d09e4099a0950090708be0875082b07e20798074e070506bc0673062a05e10598054f051304d7049b045f03c5035402bd0274022a01c6016200f100b200250000) else (0x3401600a004d82441172c03600f006002d011df00fe07d0388194077a00c1054826412208ce705c02c01520a40447702f815e0aa054823b7019a0c104e82681231802c010403a01900470833417809d04d0247781820b704f826411d820b705782a815208ec1050818003c01c00c4a80d403a01700ac0151602b00d80300170035d024c09804801d5d007002700c001cba00e00480180021fc0f7073035816dcc0b6057029c10dfc0fc07d83a81b5ac0b604f025c10da809c04c0254109be09804b823f88124070030014809004001100650417409e03f81c80bc05401e00ec06e022010007c0340120024700fa07202b008804001d00d004801800a0034001fc0f406e02f010407c03c01c00c00410007f03e81d00e206c02780f007601f8002080f80780380168074034014008d0010007102080f006e02d010007f4019a0b00548288140092048823a000f2070835019e0cd06082641251e02f00f806e02000f80680331e03f813c07c02000f806802318034812408a03801000640292c02080b405402400e80463004901c008003201600a5c010007103601a009e030ff07083041780b80578247841900b804980a40220098e01ec0b603c01000740290e02700b803c00f005001abc07e030017c0b405600f5400c00510270130090010a401a00b005002481180117c04001f40f407403600f2b806002e81680a804c00e4b80dc03e01800bc04c00e9401a007002901300900112803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb801c40dc06c03401400617004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a0030,0x15c6157d153314e914a01457140e13c5137b133212e912a01257120d11c311871148110910cd1091105510190fdd0fae0f3f0e730ddb0d510cd40c570be60b760b050aa10a3d09d90982092b08d4087e082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 24 then (if page < 22 then (0x1c501c8064b0209800c5d305600b2e982a00517ec15c02ecbe0c8024689067013afc02b00597e0150028d5c0ce0276c206a01532e02e80758d016c036c680ae0176860640122fd02b015002c01471607203800c8060c80518240052019004ff03c017c0b0057828fa01700a9051824781828f811abc0b405602a702357835c0b4054e046af06a01fc0be05400fd80049022810c084027807c02400f00247007802000e806803200cd600ce057013805dc20cd06082741276c09804981040737004001fc0e206c034010405fc506402b812606a03300bbe81820bb055024c075abc1c00930304b80fe06b01f00c005e02a0077f027812604100f57e049811401e00a004c9824009e01f0078012d38320126048b4e0f004981c2200900278124082029010004401d7c0b705782a4126036e2833410bc40a004f01f00bc05402000880380111804c016008201d00c805a8007d038810407c02901046013005801b807c03a0198c016006e02000f80640111c02e00f003e01d00c80325807d03880ec05e02d014ca009203801800a404c0248f013c08203700f80680331002480c004001100700323e046013005801c008003f0833416009d048821c0217e03f81f40e204f01d807efc07f03e81d80bc04101ddc00fe07d038814005e02dff07d03e41dc0c105bc7004a02000e803c017b00c1050026412c088f907083781b80d00507e024c0f806a03301923005800f8064022007ba457f05b027006c01c,0x10e110bc10971072104d102810030fde0fb90f940f6f0f4a0f250f000edb0eb60e770e380def0da60d6a0d520d130cd40c7b0bfb0ba40b650b290aed0a890a3209e909b70953091708cb08820850081e07ad0764074106c5066e061705c00569051204bb0464040d03b6035f030902b2025b020401bb0171012800df0096004c0000) else (if page < 23 then (0x554088014009e03001680a404001188013c092030010006402200ee106782bc14009f049cf01780b004f02480f806e01f00c8046c013c06002901000640280110064001f20f207403841be0d806803341700a004957e088022810c084027812406002d01000440092c01e00c005e02d01200440175541fc0a204c02480fc01888013c08a0300168080022005aa812e05701b808203e01b80c005e02d0088038009da8d5e12803501a007003001780a40115541fc0c805102480fc04888014009e030016808002200b88013c092030010004400f1002800c00400110070017811abc0e7da8e071e02f013c07c02000f80580237e04001fc0e604f01f7703781a00cf065021c09d0007c83a81d00e405f02dc15e0a201b4a00d004901800a404c011af051027c12408f0426af06a024c0b405602a7c835c17c0bb05b827c06dc0c1c807203501980c974015c0980170063b51abc0e406a03301935881680ac054be04b010007d03580f0076030016dd0051027812401efe07e03e4146090ba057028c0fe04101fff028c0e206f027ff03f01820be05d828f811abc0fe05f02a013f6c19a0a004f827412808ca082000e206e028012408a030010004401dfe0c805f028c0f004801b51827809804800f75638b828c0e206f027fe03c01c00a30408106fc08003f81f40dc05e02080ee2004f018008002200c0045c02c01520a304c8247e81c40d003c01c00c005a0290060023c018008003a01a00a004401c00c0046ae070834409c04cbf02000fe07302f00fb841b60bb0500274129fc0fc078028c102041fc05181f001400600270833c17c09f04b02463803c0100074034014008802f5705c019c0c805702000e20680186b12aa04781a809e02f015007c02000f807401c004d5c1c5032eec02d01580a9abc12607f02f815009fac41a807f02f815009fd001c006a03301900c1bb01b40d606a63605b02b806c02e,0x15db1568150414bb143e13cf1337129d123911e0117c10d510550ffc0f980f410eea0ec50ead0e490dff0da90d2b0cd40c8b0c3f0be90b9d0b5e0b120ae00a6f0a3009f409ab096f092608da088407f907a30767071b06d2066e061705ce055204d70498044e040503bc0373032a02c6025301ac01870155010900bd0071003f0000) else (0xd6065d0e28130091ab838a04c0245d005102600317c04001f40e606c01e5d2051027813801e00e76a35781c40de064027df907902b813006a033019005c018aaa0ae051026012402e00c55506402881300920240062e8028813009200c554088031410804f024811406002000e8046e803c014409803800635783c01a80930387400e283200e405a02b015002400a0037c838419a0bc05c028813a09904955507903c014409c04901c00395541e40f007002881240700307c83c81c20bb05b828813e09904955507903c014409e04901c003d748aaa0f0051027012407000e5d22aa83c014409804901c00318d8aaa0f0057028812407001755507e02b014409203e00b3a01abc2fc07f03e81900a804f02080eeaa04780fe05e02780f804001f00c804401a0048c045809203801b008003c01900a004400d1104001c40dc050024811407003001000640291802c00e0040019009fc82f81760b705782a412c036bf02000fe07d037016c09e03ee7e0fc07903c00f8070b4e0fc06402880f8048e806ed011f4107903c015007001455408f02780bc04101b808003e01900880123807d02d80ec04001d00cf3e376c6007002000c804c011e00e406002d01640ac054024004b6014007802d014804401c00c0044001f20f207083701a00cf050024afc08003f81f40dc05e01d80bfe41c20b804e82641115500920110050026aa013c02200f00255507f02b814407e017554088014009e045018008002200caaa0fc05702880f802ed403a01700ac02400a0030013b51abc0d40660327903841b00be05c02dc14409f04c824ae803f014409803e0062e8028813809200e4a009203801b80c005e0290124600b004901c0080032014008eb108c03e41c20d902a00e006e02000c8053a01bb40fe06f032013fab1c0caa812e037019007c03001780b401c004e0617e09703f81c808003f81f40c805e02780f806002f0076af07901c80d40660320088014006002554017804401e004d5e0e003001680ac054f907903681b2099049554088014009e04901800b4040011,0x17ac176d173b170916bf1673162715b4155b150214c3143613ea13ab132b12bb125511ef117f111910b3104d0fe70f8e0f0e0e740de90d510d070ca40c400bf40ba80b830b370aaa0a530a3b09f10982091308a2083e07f507b60777072b06b8066c060a05cb054e050204c3045f03fb036e0322028801c70147010800bc00730000))) else (if page < 26 then (if page < 25 then (0x38185f82f80f204001fc0fa07102f00f807755004e00d0050027c81be0dc06b02f014009d0490232e8028812409000863405702b007602bc6813a05702b00fe07d01f00ec03e01dafc0900084b00d803c01800b404801d008f903c019c07003501980c804eba40a204e0260038018e006703200e206002880473c1820be05b82bc1540a9f2057028813006a033019005c018aaa0e00560288124060016008ae9028813c09800f0062aa82a014409804900a0044018aaa0ac051027812402c011007aaa82a014409e04900a004401eb50555070027012406000e55507002a014409203000a2aa838015c0a2049018005c022aaa0e0051027812406000f555070028813006000c57f07e028813807c00e6b10700182aa828813c09800f0062aa82b81580a204900b80595541900a204f024809001eb4e0a8051027805001eeac7170b803a81cc08003e81c40d005002780c38185f81fc0e404001fc0fa06402f015c09e03ed5c5540e284400a004f0180080032011bf02000fe06702b813c07d7004001c40dc06702480c0023fc0a004f01d80c004001f00e8044019d58e0611107f01fc0fa07102f014009e03e01844410007f03701780ae03e010007c01dfc0fa07102780ec04001f00e8047a0071423c0c803f81c80bc05401b808003e01d009003aaa04400a004901800b404001f008f102480dc06002d014808002200c8003e41e40e706c02dc1520a2b802000fe071036013c0600118003e41e80f007203601900b80547c839c1900b0054829013009004276a35785c010007d038814009e04901875638185c010007d03881b80c80490180047c81cc0e406f034019e0cd057828811c04edb46af08c03e41c20d906a015004001f00c8023ab1c0caa80c503f81f40e204f024811406002000c8047ab1c0c2e007f03e81c40c805002480c3901900b405602a01300900450090012800f006002000f8074028011007002fb51abc2e014e04001c40dc06402f014009e04902280c001dc08d5e55408e04600fa05402480dc04001d00c8044009d58e0607f03881bc0c9d58e0617004001f40e206e0320140092030aa8110027812406002000e80463005702480dc04001900455400c8044014009e806ed03e81b40cc02de283c013c070026012003dc08d5e093be02000fe07d03a01c40d603c,0x1a6e19e119a2193218f318b41834180f17ab174816fc16a6165015e0157a152e14c8146213fc13a3134a12e4128b123f11f311ce1182112910d010840fea0f500ed00e790e150d990cff0c810c120b5e0aeb0a7c0a1809b4094308d3085307c6073c06a205ee056e04f2047603b5030102b5022801c2016b012c00e0008900640000) else (0x8f04401b80bc05002740bc04901f00c004001f008803a000e106082f01700b0057827e000ff07083041780b8058027ea0130080034016008203e01e00c005202000c8022aa83f814409c04901f8039550220090042014009203001780b4040011aa811007f03381900ac04f01f80a004e01800800231007f03201580a204f026012407e02800c0040018008ca00e204901c00c0052024008eb02aa83f819c0a204901f809d550220090042014009203001780b40400110024401e00ce056028813c092038014009203001000780231007003381900ac051027812406002800c004001e008f5734385f81e40ce04001fc07d7e078033810007f03981c007dcb8e060f907482a40cc064fe06702b80fc07103781a80c95541fc0ac05102480fc02caaa0a204f027012401e00e74037681fc0de064017c001f20f607a03801be0d405c0262aa83f01c00a204901f00c15541f80a204f02480f801ed620f003873f07f03f01e407e03e5c010007f038819408202f012f903c014409e04901c00d4066032007bf81f80f005702040f80410177f03f01e009804081f0082018e7e0fe07903c00fc070d6206a0330193c81580a204e02480d406603200b0039e40ac05102600d406603200b00310007c83c81c20dd068033c19a0a00490182000fe07d03981b80d803e01e4001c40dc06c03400dc05e0290126b103f817c0a801feae6b1eac7030be04b010007d038819807603001780b65807d03880ec05e02d01275638181f40e206d0335c0100071033814006002f014d5507f028813c09203f007a800dc06002f010007c0320140088022800e006002000c80580280110070022aa04400a0030017808003a0110045702000fa071028013c07c03b01800bc05a011fe056027013007e01600565003801b80c005202400c801f5704781f20f2070833417809d049024407c02000f805bc81c20d605d828013a0920467c839c16e0b00548293600f006002d012008003a01a00c8032000f9079038419a0bb04e82481230007c83c81c20cd05c02641240918003e41e40e106803341700a004c824a000f9079038419a09f04902440c174014409c00e5f810007f03e81c40b604f01f74107903c012007000870234383380fe05f02a5d2051027812001e0085602a014409e048009403c010ba40a204c0240030010,0x1a9019de197a191618721819178c16e5163315cf156914cf141d136b130512a1124811e5118c113310e71076101d0fc40f9f0f530eef0e720e0f0dac0d600d2e0cb10c410bb60b530ae30aa40a8c09f2099b094f08eb08920816079a07270690063a05d6052204bf047603fa03890318029a022901f70193014700fb00af004c0000)) else (if page < 27 then (0x38a10007f83f01f20f007083341820ac054827012407103001040600208003e41c20de066832018a0c1054828c1280900420180083c508003fc1f80f907783781b80db06682f816c0a9051027813809204801f00a004f02080f807803801800b4040019008f141fe0fc07c83841bc0db05f02e815c0a2050027c13809203e01c40b005002781240820300168080032011e284001fe0fc07c83c01c20cd06082b015209204001800820300104001fe0f907903901bc0db066832c17c0a2e284001fe0f907803841b80db06703341820be05e02e81580a90500278136098049024011807002c014009e04101800b4040014f0067032016c0ac051027813009203801600a004f02080c004001a00c8050023c507903c014409e04e024812007002c013c098041018008003c0190045702b01440920480210100071037014009e04902280e006002c0100064028011e283f01e40ae056028813809204001c40dc058028013c09204101800b0040019008cc016009e04101b808003e01a00c8053f019009c04c0248100071037014009e0300168080038018008f141f80ae051026012408003881b80a004f02480c005a02000c0044019abc38a0fc04001c40dc05002480c005a0200088038019740ae048010407e0370084001fe0f907903901c20db06082f81520a2049024006c0109804001c40b004101b80b404001f00e8067f015c09c04802000e206e0280104070030016808003e01c0087e03c015808003e81c40dc058028013c08203f01800b404001d00c8047f01900ba0570270100071028013c09004101800b4038011fc064028813c09c04902000e206e028013c09004501800b404001e008d041f80c804e02000e206e028013c06002d010007c032011ff07e03e41e40e407083701b60d4065030417c0a2050027012409004001c40b0054028013c09204502080c005a02000c804400900071037014009e049022810406e030016808003e011e284001fe0fc07c83c01c20cd06082b015206002701040600208003e41e40e106f03341820920488182000ff07c83c81e00ef070836c19c0c805f02e016e0b005702a413009204802133819009e04801c40a204e00f670320130090038814409c0188003fc1f20f207083781b40d405f02a41440928003fc1f20f607903781b00d405f02a4144092ff06f03701b60ca05d827f2e05001f20be04b02000e204101e00e006002d014008003fc508003fc1f80f9078038419a0c105f82b00c00410180082200f006402700e005002780c005a02000f80640231007e032013807c028013c06002d010007c032011e284401e40f004f0270124090038013c098030010007af817008003fc1f20f606f02e010007d038814009e03c01800b78419a0b0050024411c088f9070837819a0c5058028012208ee283f01e40f0070837019c0cd06082f01740b605702b01440a004f026c13009204802300dc06a03401600a004f02080f806002d0105b02b013004101c80b2200f0064028813809804902400e004f0180080031c508803c81e00a204f0270124090038013c098030010007a000f907b03a01900b805802a41300900427e03841820ba05b02b813009004001c40a004f02080f8072030016e702d813004e02080e7f01900ba05b027813809804981f00bc03e0105c010007d03881a009e030016c401f80c8057026012609003e013c060020e284001fe0fc07c83c019e0cd06082b00c004101800831a03d817c0b8059025806d4007f83801820bf04982000c004101e00c00417408003d010407803b01b80c005e02d0107f83e41820b7051f5638185f02e012c07801f80fa072038819009c049022810406002d01100478a0f90798106200500278124060029010007c023b80bc050027413208ce106682f013a094048dc00e206e03601a009e04901855405701b80d003e01c00c005e02d014803801000488013c0920300178080032011,0x2c7e2b982ad9295727fc2723269824fc23fd23172218210b208e1fc31edd1e291dd31d141c8a1bbf1ada1a1c1937187816dd162c156014e213e2137f131c128411ec119610d510160f710ecc0e1a0d4e0cf80c880adf0a9609f1093208a707cf078606ef068b0600054e04f5045d03d3039702a20272020101b8016f010b00640000) else (0xe283c81e00ce06402b81580a204e024812007003701680b0050027811408203e01e00e006002d010007c032011,0x1680000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1729 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8416 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000005000000004100000050041005000000014000050180225101200182020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8417 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8417 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8417 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8417 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8417 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8417 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8417 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8417 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8417 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8417 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8417 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8417 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8417 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8417 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8417 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8417 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8417 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8417 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8417 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8417 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8417 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8417 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8417 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8417 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8417 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8417 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8417 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 1, refAt (1728+i.val)<8417 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1729) : refAt i<8417 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := seedPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8417, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1729) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8417, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1729
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14300fec057c03fb0b6300fec2d9403fb0a7d00fec2fe4114901dd80788077603ba01fd80fe80cc606fe0331803f80df2042702130198c049c066309710198c20bc0663082b0198c209c06630ae90198c208c06630ae70198c207c0663007f0198c2de412d5021383978084e01e2021380ee8084e03fa021381c58084e1ab2035c80fec03c403fb0d4f00fec020c077d01dd839880776013601dd868f80776028e01dd808f828020377072f00ddc03c4037707e500ddc094c037701bb00eec0e5c03bb035f00eec0e7c03bb03ad00eec04b403bb0d0100eec1c6c03bb016d05e5406ee0e5e01bb8078806ee043a01bb83f2806ee04aa01bb8129806ee0e6201bb80c3806ee012a01bb80b6806ee077601bb81b9806ee07c201bb8203806ee1a3601bb8096806ee003e01bb849a806ee002a01bb838d806ee016201bb8056806ee000e01bb8039806ee01c201bb844f806ee11ce0ca680c3c1cc4030f00f100c3c1f94030f025500c3c094c030f01dd00c3c02c4030f00af00c3c06ec030f018700fec033c03fb013900fec280c03fb095d00fec2c4403fb012704b8407760e6201dd83978077601e201dd84bf807760f0201dd83f280776046e01dd81c080776076601dd85ff80776025a01dd86a9834f20377072f00ddc09540377025300ddc02c40377000700ddc061c0377009d00ddc00ec0377009b00ddc29c40377035d00ddc023406c10187810e8061e16fa018786808061e156e037a8013c3534004f0d3b0013c3464004f079f0013c0954004f02530013c0784004f07e50013c3434004f09470013c352c004f09570013c35dc004f002700c3c0644030f020100c3c1e8c030f094d00c3c2514030f01df00c3c08ec030f01f900c3c201c030f023900c3c07a4030f01a900c3c326c030f08fd00c3c277c030f022700c3c1ed4030f017d00c3c0884030f09af00c3c26b4030f091700c3c0824030f09e700c3c1eec030f018700ddc35cc037702f500ddc35c408bd0187812a8061e04a6018780f08061e1a1a018784a38061e0f6a018784d78061e0f3e018780ef8061e0352018784d68061e0412018784f38061e048a018783dd8061e048e0187848b8061e044e0187804a8061e0132018783fd8061e02da0187841b8061e16ba0187848c8061e1062018784168061e1052018784128061e1042018780c3806ee1abe01bb8640806ee1ad20c8480c3c089c030f07e500c3c094c030f018700ddc118c0377048d00ddc11bc0377048100ddc34b4037700d100ddc007c0377006505554061e030e01bb85c9806ee012e01bb801d806ee1a02062680c3c1584030f0d6903474025e17260097801d8025e16fa009785c08025e003a0cd28013c35dc004f00950013c0264004f02550013c094c004f01e10013c3434004f09470013c255c004f0d4b0013c3534004f0d3b0013c0944004f0aad0013c1fec004f07e50013c2954004f0d7d0013c22b4004f0d430013c091c004f092d0013c08f4004f0d7f0013c3344004f08310013c20b4004f08290013c2094004f08210013c009c012f0291004bc09cc012f02f5004bc0c6c012f02a3004bc0c14012f02d1004bc3224012f0331004bc31e4012f0d5f004bc02c4012f00ad004bc02bc012f071b004bc21ac012f097b004bc207c012f081b004bc208c012f084d004bc209c012f08b7004bc20ac012f08ff004bc20bc012f0075004bc2b54012f0031051b4009e1afe002786688009e1a1a0027812a8009e04a6002780f08009e1a76002784a38009e0fca002785568009e1a96002784ab8009e14aa002786be8009e1a86002780fe8009e0ff6002781288009e115a002784968009e048e002786bb8009e012a0027804b8009e0132002786a68009e1a32002783cf8009e046e002780c38009e047200278013806ee01de01bb84a2806ee0f9601bb8337806ee091201bb8320806ee09ea01bb81ec806ee0b6601bb85ff806ee031601bb80ee806ee047601bb8413806ee180a01bb86a4806ee104601bb8573806ee103e01bb8552806ee10d201bb801d806ee00ea01bb840c806ee16da01bb842582daa030f0cd100c3c20c4030f082d00c3c20a4030f082500c3c2084030f0d0d00c3c1fec030f025500c3c094c030f01e100c3c251c030f025100c3c22b4030f092d00c3c091c030f0d4300c3c2ab4030f07e500c3c084c030f0bd700c3c117c030f046d00c3c1224030f0d2900c3c104c030f001f00c3c24d4030f00b100c3c01cc030f08bb00c3c2104030f09ff00c3c11fc030f022f00c3c1e84030f021100c3c061c0375021386868084e0ff60213812a8084e04a6021380f08084e128e021386a18084e1aea021380fe8084e04a2021384568084e125a021381238084e0fca021382768084e0476021386a08084e131e021381068084e042605a58320816960c4605a5826c816960a7205a5831981696000e05a5838d832a204270d0d0109c1fec04270d750109c0954042702530109c07840427023b0109c35040427021302d2c27340b4b022702d2c08340b4b092d02d2c091c0b4b07e502d2c35ec0b4b05a5034dc19bc0d3704f5034dc007c0d370015034dc1c6c113d05a583f281696046e05a5812a8169604a605a5805881696015e05a580038169601ee05a582d281a6e17b6069b82b881a6e0a3a069b81c381a6e1a6a069b82a381a6e0aa2069b85d381a6e00e608fe82d2c34e40b4b001d02d2c011c0b4b003b02d2c01540b4b0bb502d2c2a6c0b4b07f302d2c198c0b4b069b02d2c16940d4b04e90352c00ac0d4b09350352c0054149904ed83f2813b609da06a5832081a960c4606a5826c81a96000e06a5868081a9600760a708276c08f409db07e50276c08dc09db0d810276c301409db0d3f0276c13b40d4b066f0352c13d40d4b06a506b7c007c117504ed812a813b604a604ed8058813b6000e04ed8276835be002a0d6f8538835be007609ee8276c2f8409db04e50276c13b41adf0b8106b7c2e9c1adf006506b7c01cc13fd0c058602835be000e0d6e86c0c360404a5) (ReplayFast.packedGroup 3 0xaf00ddc00540377082300ddc2a640377082700ddc04e40377082b00ddc28040377082f00ddc234c180501a583b8806960eea01a5810e806960fee01a583bc80696045a01a583fd806960fca01a5868680696037601a5849680696035201a5853a80696100201a5811780696033601a580cc806960f7a01a5812280696034a01dd80fe8077603ba0213804a8084e02da0d1e80fec0ddc03fb035f00fec0e7c03fb039900fec0e6c03fb0083047b4077603ba01fd81b4807f6070201fd81e0807f6079201fd800a823b203bb073100eec1cbc03bb00f100eec087c03bb025500eec094c03bb00b100eec02bc03bb021300eec033c03bb01dd00fec049c03fb0a8500fec047c03fb0d1d00fec04e403fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7e500c3c094c030f018700eec0e5c03bb035f00eec0e7c03bb012d00eec340403bb071b05e54066e125a019b80d48066e14ea019b84008066e135e019b80cd807760f9207bc80ddc03c40377025500ddc094c0377034500ddc0d640377033d00ddc25d40377035500ddc0d2c0377033b00ddc05b40377011f00ddc00740377081f00ddc20ec0377) (ReplayFast.packedGroup 0 0x30f072f00c3c03c4030f))))
def a0 : List (Nat × Nat) := [(19,0xe284001fe0fc07c83c01c20cd06082b01520920300104060020), (75,0x7e028813c09203e01600a004f02480e006002d0100064028011), (195,0xe283f01f20ce06682f815c0ac04f0270126080038813c0820300140080032011), (205,0x4001fe0f207203781820be05782a414408e), (210,0x7141fe0fc07c83c019c0cd06082f81580a904f0270130093038817809e0410180080032011), (221,0xe283f01e40c8056027813809804981c409e0410180080030011), (1538,0x38a0f2078028813c09c04902400e005802781300820300100078032011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250028c208400a307f50028c1ff400a30ac90028c1dd400a307710028c1de400a30aad0028c1f9400a302550028c094c00a300510029c0d1400a703590029c0d0400a7034b0029c0cec00a707310029c1c7400a7011f0029c05b400a7086b0029c02c400a700ed0029c045400a7085d0029c061c00a70d1d0029c000c00a701430029c210c00a700110509401460fea00518396801460ffa005183f2801460fd6005183f8801461592005184bf801460f3e00518556801460ff60051811b8014600a2005381b48014e07c2005381cf8014e0702005384918014e17fe005380b68014e0e3a0053808f8014e104e005384118014e103e0053803f8014e12e6005380fb8014e032e0053802980776123e01dd857280776136e01dd804680776043201dd804d80776014e0a12803fc03c400ff0a31003fc007400ff001505d84014e0fea0053838e8014e0fe2005381c08014e1592005381b48014e03ee005380cb8014e0356005385198014e11d2005383d08014e0432005381e48014e007e0c968028c1cb400a30d0d0028c095400a302530028c02bc00a300ed0028c002c00a301150028c01fc00a3016d0028c061c00a303770028c2bc400a3035f0028c0eac00a308230028c1c6c00a3083b0028c209c00a3082b0028c20bc00a30c030028c224c00a308910028c051c00a3013b0028c052c00a30aa70028c28dc00a30a710028c014c00a3005100eec030c01b1018780b68061e0e5a0187838e8061e111e018780a08285a00ff000b003fc1e1400ff0781003fc20dc00ff0373003fc0e2c00ff03ad003fc2d7400ff071b003fc1c7400ff0c03003fc285c00ff082f003fc018400ff082b003fc28dc00ff0827003fc00b400ff0ae7003fc08341a2d0027869d8009e1a32002783cf8009e04aa002781298009e03c2002785568009e0fca002786a68009e004e007f83bc801fe0ee2007f83ba801fe0f4a007f83d3801fe1592007f83fe801fe0fe2007f803f8061e12d2018785f38061e0726018785598061e07b6018781a98061e0712018781b88061e12f6018784178061e1032018780588061e015a018783978061e0e36018784158061e15d6018784138061e10460187840f8061e020e018780168061e02060187851b8061e00820187801e8061e00ae018784298061e1086018784318061e0046018780448254a020f07850083c1e04020f03c50083c08341a2d010383978040e1536010380168040e00ae0a36803fc1fc400ff07fd003fc2b2400ff0785003fc1e0400ff079f003fc1fec00ff07e5003fc343400ff0255003fc094c00ff0187003fc01fc020703450081c0d640207033d0081c25d4020703550081c0d2c0207025b0081c1cc40207016d0081c207c0207083b0081c02bc020701ad0081c065c020708230081c077c020708270081c1e840207082b0081c0d240207082f0081c020c02070c030081c224c020702130081c051c0207009b0081c291402070ac70081c08340365007f83f8801fe0ffa007f8564801fe0f4e007f83d2801fe0f3e007f812a801fe04a6007f80f0801fe0fca007f803f8040e012a010380b68040e04ee0103841b8040e06e6010381f08040e0716010380d68040e032e010385ae8040e015a010380ef8040e15d6010383d08040e079a0103801f8040e03ba010381328040e020e0103808180cc610a608628132c0f3404cb038b0132c0f8404cb03730132c23dc04cb0aaf068f40776106e01dd85ae80776180601dd841780776105601dd841380776071601dd83f28077604aa01dd848f8077603fa01dd81dd8077618ee01dd869780776004a01dd84ff80776048201dd803b8282a00ff072f003fc25fc00ff0831003fc20b400ff07f1003fc2b2400ff079f003fc1fec00ff07e5003fc343400ff01dd003fc01fc04cb03770132c2bc404cb035f0132c0eac04cb039f0132c0eb404cb091d0132c0994066308230198c1ccc0663083b0198c03b406630a330198c209c066307a10198c20ac0663086f0198c20bc066300830198c300c0663009b0198c224c066301470607401fe0352007f8397801fe0f3e007f803f80cc6013e033180a380cc604be033181b480cc607c20331813680cc61a3a0331851980cc60486033183ca80cc60f32033184ed80cc613660331810a80cc604760a70812fc095404bf0253012fc02bc04bf0213012fc049c04bf0123012fc25c404bf0a85012fc20bc04bf0d1d012fc20ac04bf0a3b012fc209c04bf071b012fc208c04bf081f04b6401fe0e62007f84bf801fe1062007f8416801fe0fe2007f804d801fe0662007f812f801fe12d6007f8519801fe103e007f83d0801fe1046007f8437801fe00fe035d855780df2066307310198c2914066300830198c2abc066303bf0198c2544066307a10519407760e5e01dd83f880776159201dd83f28077604a601dd80ee80cc606ee033181cb80cc606be033181cf80cc6011a0331839980cc60e360331804d80cc6013e033180a380cc6147607dc80eec1f9403bb01fd00eec1fc403bb07fb00eec08dc03bb025300eec0774066300a90198c051c066302130198c0f74066303e10198c0e04066303b30198c2ff406630d1d0198c0234066300250198c27fc06630a210198c300c066307570198c01a40663075f05a54084e04aa021381298084e015e021380768069203fb012d00fec049c03fb01230561407760e6201dd83f8807760f3e01dd804d8077603ba01fd812f807f606f601fd80d6807f6032e01fd8040807f603be01fd83d080dfa03bb073100eec1e1403bb078100eec291403bb008d00eec0ec403bb020d00d940696140201a5850180696023e01a5808c80696021e0a8480c3c1e9c030f07a500c3c1dd4030f077100c3c1de4030f022d00c3c0954030f025300c3c0784030f07fb00c3c1f94030f0d0d00c3c0874030f07f700c3c06ec030f01a500c3c0904030f019b00c3c061c03bb016d00eec20dc03bb03e100eec0e2c03bb0b5d00eec02b403bb010700eec040c03bb085300eec218c15d5) (ReplayFast.packedGroup 3 0x1506174014e04a200538496822b200a3079f0028c095400a302530028c078400a30aad0028c1f9400a307710028c1dd400a30ac90028c1ff400a307f10028c1fd400a3072d0028c014400a70be70029c2acc00a703db0029c0d4c00a703890029c0dc400a703a90029c0fac00a7082f0029c206400a700b10029c1c6c00a7071d0029c20ac00a708270029c041c00a7002d0029c040c00a70a370029c00f400a700610029c327c1085005183fa801460e5a005183fe801461592005183f28014604a6005180288014e06da005381a78014e07de005381d18014e07a60053838e8014e00160053808a8014e030e0053850b8014e019200538030829c200a3097f0028c20c400a3082d0028c20a400a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d0027c0054009f0ca70027c2c84009f0d370027c025c009f004f0198c0384066300c3006c40776106e01dd85ae80776123201dd841880776105a01dd841480776104a01dd84108077605ce01dd813a8077605aa01dd818380776001601dd808a8077610d601dd801280776103601dd84268340a00ff0d11003fc160c00ff02d7003fc16a400ff) (ReplayFast.packedGroup 1 0x27c03b4009f02510027c1c6c009f007f0027c22b4009f00530027c091c009f01dd0027c001c009f))))
def a1 : List (Nat × Nat) := [(19,0x7142000ff07e03e41e00e106683041580a90300104060020), (39,0x3fc1f80f907903901bc0d406703201820be054027813809204801f00e204f024811407c03c01c00c005a02000f8074032004), (40,0xe283fc1f80f9078038419c0cd06082f81580a80498104060020), (41,0x3fc1f20f207203781a80c105f02bc144092), (63,0x1fe0fc07c83041500a304801f00e204901800b404001d), (129,0x4f024810406e02000f8068032014), (131,0x63407f83e41e00be05c024c0e0036), (195,0x1e007d03881a00a004101800b4052008), (210,0x5c01f809304001c40dc064028012406002d), (254,0x7141900ae04981c40de04f), (265,0x7142e00fc04982000e206e027812406002d), (303,0x7142e011807e0270126080038813c09203801800b4040019), (306,0x3f01900be05d02bc15209e04e026012607c02f00f8040019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd803e80776012e01dd807880776023e01dd80b68077604a201dd83cf80776115a01dd802980776048e01dd84ee80776140201dd80a380776027201dd804d8077603ba026b86aa809ae0316026b867d809ae129a026b83d0809ae0476026b86ac8355a03bb001d00eec023403bb09fd00eec00140bdd0097808f8025e02da0097857a8025e1052009784128025e1042009784a38025e1a96009781288025e0f3e0097816f8025e04d6009781648025e058e009784568025e00a6009784358025e048e009784ee8025e05fe0097840d8025e109a0097803f8025e0562009780c58025e19f6009784a28025e0f420097811c8025e0616009785008025e02860a9e803fc1c7400ff011f003fc009400ff008d003fc2a9c00ff00a7003fc02a400ff090f003fc1bfc12b1007d812a801f604a6007d80f0801f60ff6007d83f2801f6106e007d8303801f609ee007d818e801f60b72007d81ef801f60d9e007d841e801f60e3a007d8002801f60e36007d800a801f600a6007d85bb801f6164e007d8338801f60e76007d8023801f60076007d802f801f600d6007d8566801f613e2007d84fb801f6142a007d85b8801f60e96007d83a0801f600b20be48027c1cbc009f0d0d0027c0954009f02530027c0784009f0d190027c34ec009f00270027c0144009f09470027c352c009f079f0027c1fec009f07e50027c03b4009f004f003ec064400fb0201003ec1e8c00fb0945003ec253400fb01df003ec07a400fb023b003ec201c00fb09dd003ec23f400fb09df003ec014c00fb07b5003ec05f400fb0221003ec26bc00fb0247003ec01f400ff016d003fc2f2c00ff007f004bc15e4012f02c3004bc342c0a21007f80b6801fe0e5e007f808f801fe057e007f8500801fe02760b92803ec160c00fb02d7003ec148400fb02fd003ec2b7405b5004f80768013e04a6004f812a8013e015e004f80588013e0e5e004f86868013e03c2004f868c8013e1a76004f80138013e00a2004f84a38013e1a96004f85568013e0ff6004f8027801f615e2007d8411801f6104e007d8415801f6105e007d845c801f610aa007d803f801f60e6a007d80b6801f6012e007d80ee801f60f72007d83dd801f61a22007d82bc801f60976007d82cc801f60b0a007d808a801f60e36007d841d801f6165a007d8622801f6117e007d80a3801f60276007d804d801f600fa0a36816dc007405b7002d06534077604a601dd8686807760ff601dd85568077604aa01dd80f080776016201dd80578077600fe01dd80b68077601da01dd83978077604a201dd84568077600a601dd8123807761ad601dd86b680776019e01dd8393807760e3601dd850180776099201dd80a0833ba012f072f004bc251c012f0d4b004bc0944012f02db004bc0b0c012f029b004bc002c012f0115004bc22b4012f0053004bc091c012f02eb004bc280c012f0147004bc04ec012f0141004bc026c012f0a71004bc285c012f008d004bc08ec012f0c83004bc062c1299007f8578801fe1046007f8413801fe1056007f8417801fe01da007f8397801fe106e007f82f6801fe09b6007f817c801fe0b36007f85fa801fe0016007f808a801fe0e36007f8029801fe17a6007f86b6801fe0c4e007f8606801fe174e007f804a801fe1556007f802f801fe0272007f85b4801fe0eca0d048027c03b4009f02530027c0954009f00ad0027c02c4009f01e10027c3434009f0d190027c34ec009f00270027c0144009f09470027c255c009f0d4b0027c1fec009f07e50027c013c00ff018b003fc251400ff094d003fc07b400ff01e7003fc08ec00ff01f9003fc201c00ff0d3f003fc01fc012f016d004bc047c012f009700eec354403bb0d1100eec1f3c03bb09ab00eec1f4403bb021b00eec1ed403bb0b7d00eec26bc03bb013900eec091c14010097808f8025e02da009783988025e0e5e009784a38025e04a2009783cf8025e057e009784568025e00a6009781238025e13ba009785008025e19f6009780a38025e0f320097804d8025e1ac2009784a78025e041a009784ea8025e0f7e09a0803fc062c00ff00ed003fc095400ff0253003fc078400ff0d0d003fc251c00ff07fb003fc025c00ff007f00eec014c1af1007f803f8131a012f072f004bc0b9c012f02a5004bc002c012f0115004bc1c74012f0a71004bc0184142d004f80768013e128e004f81288013e0f3e004f804b8013e03ba004f80038013e009e0331808f80cc60662033b819d80cf6115a033d812380cf61402033d809c80cf61702033d84f780cf6002a0cda819dc3444067704a7019dc144c0677050d019dc0054185d0331800380cc60e620331807680cc6003a033185be80cc6013a0331801d80cc60272033180ab80cc6148a0331868e80cc61a660331806780cc6022a0331810680cc614e204ca8027c03b4009f072f0027c013c0663052d0198c148406630cd30198c04540663071d0198c2e9c1241004f804b8013e0e62004f80768013e0e5e004f81288013e009e0331869b80cc6011a0331804480cc602720331817e80cc6115a0331802980cc6048e03318448817da05fb0d1102d440776128e01dd804b8077601da01dd81288077618e601dd840c8077603ba02fd808f80bf6057e02fd845680bf600a602fd812380bf6140202fd80a380bf6027602fd817e80cc6188e0331800580cc6022a0186817ec1cc405fb072f017ec026c05fb079f017ec356c05fb071b017ec291405fb0a37017ec023405fb0083017ec253c05fb0223017ec0bf40663020d0198c1e34036502bf815f80cc615ba0331808a8061a03bb073100eec1cbc03bb02d700eec0ae403bb005300eec013c03bb008d01834025e0e62009780768025e0e5e0097804a8025e02da0097841b8025e16ba0097848c8025e1062009784168025e1052009784128025e1042009780278025e0a5a009782908025e190a009786698025e022a0097838e8025e174e09208027c03b4009f004f004bc1344012f02a5004bc0454012f071d004bc00741241) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9783218025e0b12009781ce8025e1046009780028025e02da009780788025e10d2009784568025e00a60097841d8025e104e0097840c8025e048e0097830e8025e17fe009784258025e194a0097848c8025e0272009785008025e195a0cae803ec1f9400fb004f003ec248c00fb072f003ec343400fb0255003ec094c00fb01e1003ec346400fb0d3b003ec009c00fb0051003ec251c00fb0d4b003ec1fec00fb007d004bc047c012f009700eec077404d7057b0135c12f404d70add0135c1c7404d700150135c31c404d7006b05934077604a601dd8686807760fca01dd83fd8077604aa01dd80f0807761a7601dd8013807761a3201dd802880776009e01dd849180776128e01dd86a5807760e5e) (ReplayFast.packedGroup 2 0x7d83f2801f6009e007d857a801f61052007d8412801f61a1a007d812a801f604a6007d80f0801f61a32007d869d801f6004e007d8028801f6128e007d86a5801f604a2007d83fd801f6046e007d803e8025e15e2009782f28025e0c8a009782698025e05de009784398025e0b16))))
def a2 : List (Nat × Nat) := [(39,0x38a10007f83f01f20f007083341820ac038818009e04902080c0040019), (62,0x38a10007f83f01f20f007083341820ac04e01c40c004f02080c0040019), (63,0x2aa02b815807d03881b809e04502080f006002f01680a404001f), (365,0x14009e03801b80c004001f00c8050022008), (382,0x3fc1f80f9060828c0f8036)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b003dc009c00f70051003dc251c00f70d4b003dc094400f7079f003dc1cc400f7007d003dc01ec022705c50089c0fa4022705c30089c0c8c0227060b0089c2184022708ad0089c014c022700070089c1c740227082b0089c091c022709dd0089c19dc022708270089c0824022708230089c13f40227081f0089c1c6c022700150089c21a4022708190089c212c02270b870089c22ac022700970089c01c41141007b8397801ee04a6007b812a801ee015e007b8056801ee0162007b8686801ee03c2007b84a3801ee1a96007b8556801ee0ff6007b803d8044e0226027d8688809f60b02027d82d3809f604d6027d8262809f60322027d8100809f60f46027d84a2809f6129a027d80f4809f6100e027d847e809f613be027d8113809f602fa027d8110809f60206051e8089c001c022700ef0089c1cc40227072f0089c3344022708310089c20b4022708290089c2094022708210089c251c0227079f0089c014c022709dd0089c082402270113013ec1c7404fb026b013ec2f6404fb04e5013ec2dfc04fb005f013ec01ac04fb0a15013ec2dc404fb00590481409ae0e3a026b8003809ae0e36026b800a809ae16ee026b8593809ae019e026b802f8285a022700ef0089c2bbc02270bbd0089c17d4022704cf0089c208c0227097b0089c34040227001f0089c209c022700470089c00ec0227082b0089c044c105d020980c8808260f4601de8089c001c022707310089c1c6c022700150089c29c40227089f0089c27c4022700f70089c1d2c15a9007b8398801ee0e5e007b8668801ee1062007b8416801ee1052007b8412801ee1042007b84a3801ee04a2007b83cf801ee05a6007b8172801ee04e6007b8168801ee1912007b8456801ee00a6007b863c801ee0016007b838e801ee10d6007b8123801ee13ba007b8182801ee103e007b840d801ee1046007b8426801ee104e007b845b801ee1056007b8417801ee1172007b8104801ee12b2007b8681801ee00f6011380748044e0196011380628044e0226026b806e809ae180e026b848d809ae0ed20a1a8104c0234041300810104c0adc041303110104c1e8419f5009780058025e12b2009786818025e00ea0a3a803ec1e7c00fb05db003ec2f0c00fb0333003ec184c00fb06dd003ec014c00fb00ef003ec001c00fb071d003ec1a0400fb0d01003ec007c00fb003b003ec017c00fb0921003ec24e400fb0b95003ec285400fb00cf003ec216400fb069d003ec08ac00fb09e1003ec082400fb022300d84013e04aa004f81298013e03c2004f86868013e1a32004f869d8013e004e004f80288013e128e004f84ab8013e1a96004f81288013e0ff6004f83f28013e009e007d803e8025e0876009781458025e090a009782278025e17de0097822d8025e091a009784568025e01e2009785bf8025e02da0097808f8025e048e0097809c8280200fb0051003ec1f9400fb007d004bc1174012f028d004bc125c012f0451004bc3514012f000900ee401f604aa007d8129801f603c2007d8686801f6128e007d83cf801f60ff6007d8076801f600fa009780c88025e0f46009780ef8025e13ba009780298025e0892009782178025e0502009782198025e001201dc803ec03b400fb0251003ec095400fb0253003ec078400fb07fb003ec343400fb007d004bc2bec012f044d004bc1034012f0463004bc10c4012f0343004bc10cc012f0285004bc21ac012f0009004bc05b4012f08ad004bc014c012f085d004bc091c012f0459004bc212c012f0891004bc04e41949007d8076801f604a6007d812a801f60162007d80f0801f60ff6007d8686801f600fa009780b68025e012e026b8135809f6085e027d80048077204d700ed0135c094404d702550135c094c04d701e10135c1fec04d707e50135c22b404d700530135c091c04d70d650135c00541acd0097808f8025e02da009783988025e15fa009781288025e0506009781408025e04fa0097812c8025e109a0097838e8025e03ba009784568025e0006009781238025e120600978008823ea00fb0457003ec105400fb0293003ec1cb400fb071d003ec005414a1004f86868013e04aa004f81298013e03c2004f868c8013e1a76004f80138013e00a2004f84a38013e1a96004f81288013e0f3e004f83fd8013e0fca004f83978013e009e007d803e8025e15c60097831e8025e0d82009783008025e0d7e0097818b8025e0b5a009784308025e0e62009780b68025e023e0097838e8025e000a0097841d8025e115a009780298025e12320097841a8025e048e009783358025e1322009781218025e0eae009780888025e19860097842d8025e00d2009781048025e1436009784d68025e13aa009780ad8025e049e009781248289200fb0947003ec352c00fb079f003ec01f4012f0191004bc1e8c012f0945004bc077c012f0239004bc2774012f0053004bc1724012f058f004bc15f4012f0add004bc0454030d007d8579801f6105a007d8414801f6104a007d8397801f604a2007d803e8025e0c9e009782c68025e0b1e009781d08025e05e2009784398025e09aa009780b68025e115a009780298025e01e6009780038025e10d20097838d8025e048e0097830f8025e1032009785e58025e10960ca4803ec1cbc00fb0251003ec01f4012f016d004bc025c04d700f30135c001c04d701dd0135c15f404d704cd0135c22b404d7071b0135c005404d702470135c2f2c13dd01dd808a8061a012f0251004bc0b84012f02cb004bc002c012f0115004bc22b4012f024704c8401f60c1a007d8193801f609fe007d838e801f6002a0a508027c0954009f02530027c0784009f0d0d0027c3464009f0d3b0027c009c009f00510027c251c009f09570027c352c009f079f0027c1fec009f07e50027c0934009f004f003ec01f4012f0191004bc0804012f07a3004bc2514012f094d004bc077c012f01e9004bc08ec012f0807004bc2774012f08fd004bc277c012f0053004bc089c012f017d004bc0884012f0b31004bc35a40a29) (ReplayFast.packedGroup 4 0xf7004f003dc334400f70831003dc20b400f70829003dc209400f70821003dc095400f70253003dc078400f70d0d003dc346400f70d3b003dc009c00f70051003dc251c00f70957003dc352c00f70251003dc1e7c00f707fb003dc02c400f7007b003ec111400fb0455003ec2fa400fb0bd7003ec117c00fb0493003ec0a4400fb08ad003ec014c00fb072d003ec1c7400fb0009003ec207c00fb0ba7003ec091c00fb09dd003ec21d400fb0ab1003ec082400fb005f003ec01ac00fb0073003ec104c00fb0a15003ec28e400fb007104ac401ee04a6007b812a801ee015a007b8058801ee009e007b8668801ee1062007b8416801ee1052007b8412801ee1a1a007b80f0801ee1a32007b869d801ee004e007b8028801ee128e007b86a5801ee0f3e007b83fd801ee0e5e007b803d801f60bd6007d8578801f60c96007d82cb801f605ea007d832d801f60cb2007d82ca801f6074e007d8439801f61046007d8029801f61076007d8434801f6104e007d84ee801f60c46007d8424801f61032007d8415801f60412007d8680801f612f6007d8425801f6105e007d826c801f6008e007d801d801f600be007d838d801f61826007d851b801f61476007d8319801f60446007d85a9801f6041a007d8115806c200f7072f003dc1fec00f70253003dc095400f700af003dc2bfc00f700b1003dc013c00f70cd1003dc343400f701e1003dc346400f7))
def a3 : List (Nat × Nat) := [(39,0x7142000ff07e03e41e00e106683041580710300104060020), (61,0x7142000ff07e03e41e00e106683041580600248104060020), (75,0x2aa02b80dc04902280f807003001780b405202000c805001c004), (238,0x1e007d038814009204101800b4052008), (260,0x4001c20c105f02e016009d), (309,0x13c09204501c00c005a0290100074032011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x869015bc2064056f084b015bc1b5c056f083b015bc2bb4056f08b9015bc219c056f01ad015bc0144056f0acb015bc237c056f072f015bc1c6c056f027d015bc1594056f0805015bc249c056f0189015bc26ac056f0a43015bc088c056f0239015bc28dc056f013b045e409f60e62027d8046809f61286027d804d809f601520b8c8105c06b4041702530105c0954041700af0105c02b4041700b10105c09440417079f0105c078404170aad0105c1fec04170d0d0105c03b40417020b013ec0a0404fb0051013ec09f4056f08ad015bc081c056f0247015bc05bc056f0c53015bc11d4056f049f015bc0d44056f0441015bc1274056f046b015bc22dc056f0087015bc05b4056f011f015bc23fc056f01450500405be035a016f80b780ade032602b780ef80ade0f2a02b783cb80ade14ee02b784d280ade139202b783bf8296a04fb01ad013ec0a0404fb0241013ec201404f9028185928110a04fb00ed013ec06b404fb0731013ec014404fb027d0140c05b40503011f0140c0a04056f012d015bc2804056f013f015bc0514056f014b015bc057c056f0bf9015bc0a44056f0429015bc3154056f016f015bc064c056f08b7015bc077c056f00d9015bc1e54056f0797015bc02fc056f09a5015bc2724056f077f040b40a46011a0291801280a4614160291850680a4601b6029183898239a050301ad0140c167c0503046b0140c315c050305450140c05bc050301930140c225c050301df0140c1e54050307970140c1e84050309db0140c2724050306650140c090c050302230140c34740503013f04c4409f6035a027d824f809f619aa027d833f809f60ade027d80b7809f60326027d845b809f6025a027d8046809f603be027d83ca809f60f2e027d84d2809f61392027d8115809f6044609308105c03b40417079f0105c06b40417018f0105c1fec041702530105c0954041700af0105c2b7c041701e10105c02b404170aeb0105c02c404170aad0105c1f9404170d0d0105c1cbc0417027d0105c0a04041707730105c1e1c041707890105c1ee404170ad70105c174c041705d70105c2cac04170d110105c168c041704c10105c2234041709a50105c219c0417083b0105c047c0417071b0105c0854041706f50105c2cb404170a010105c04ec04170a370105c29c404170c0b0105c088c0417023b0105c218c0417020b04f240a060e5e0281807680a060f3e028180d680a06031e0281812980a0604aa0281805780a0601620281839880a0604a2028180f080a06155a028183fd80a061a1a0281845680a0600a20281812380a06040e0281814080a4602da0291808f80a461402029180a380a4602760291804d80a46052202b7804680ade010e02b7804080ade0a9e02b7834380ade031202b783d08077a0523072f0148c1cc405230c4f0148c20c40523082d0148c20a4052304e30148c2c040523071b0148c291405230a370148c1514052302230148c249c0523018904d540a060e5e0281841b80a060dd6028182ea80a0607f20281866a80a060a060281833f80a0616ba0281845b80a060e360281843380a0611720281841780a0610560281841380a0615ce0281804380a0611fe0281803a80a06146e0281811180a06005a028182b780a06124e028180c4826aa040f02510103c0954040f02530103c0784040f07fb0103c0834040f09ad0103c2524040f07bd0103c081c130d027d83cf809f6035a027d80c7809f60e62027d8402809f604fa028182eb80a0616560281868880a060b460281856c80a060a360281812180a06148a028180a38347204fb0805013ec090404fb0051013ec044c04fb016d013ec047c04f9018f83d18063e031e01de813ec1cbc04fb00ed013ec1cc404fb027d0140c04b405030a010140c051c0503013b0140c026c0503008d0140c021c050300810140c12d40503054f0140c15540503071b0140c08340503078d0140c28dc0503022300d9409f601da027d833e809f60b3e027d82a2809f609c6027d8572809f61076027d862b809f6112e027d8413809f61056027d8417809f61172027d8433809f61126027d845e809f60276027d80a5809f601b2027d8063809f601860a708089c0904022702250089c20dc022706eb0089c1754022703f90089c15bc02270cd50089c2d74022708970089c219c022708b90089c20bc0227082b0089c209c02270ae50089c04b40227007d0089c1a640227020d0089c335c022707930089c345c022701b50089c1eb40227077f0486401f6011a007d8477801f600ee08fe803dc20dc00f70b5d003dc219c00f708b9003dc20bc00f7082b003dc209c00f7079f003dc1a6400f7020d003dc2a3400f70cd7003dc1ec400f70793003dc1ea400f707ad068b401460fc600518496824ea009f079f0027c0954009f02530027c0784009f0aad0027c1fec009f07e50027c3434009f07790027c1dc4009f07750027c1e94009f07a70027c0fdc009f03910027c0fec009f03f50027c2afc009f03d70027c0e94009f03e70027c2c0c009f083b0027c1cd4009f016d0027c20bc009f0b0d0027c02c4009f00ed0027c219c009f082b0027c224c009f08bd0027c209c009f01470027c04e4009f08230027c3454009f081f0027c21a4009f08190027c2dcc009f0a5f0027c009c009f072b0027c2914009f009b0027c0e14009f09790027c021c009f07e90027c05cc076d0027855f8009e105e002784158009e104e002783c28009e0f02002781e18009e041a0d168002c3464000b079f0002c0954000b02530002c0784000b07fb0002c1f94000b02370002c3434000b0d3b0002c009c000b00510002c251c000b0d4b0002c255c000b004f0002c01ec000b05b50002c0c6c000b06cd0002c1b2c000b04890002c1814000b06410002c2ff4000b06bd0002c014c000b07350002c20ec000b072f0002c1c74000b0005003ec22e400fb09dd003ec19bc00fb0849003ec082400fb001f003ec13d400fb0015003ec22ac00fb0b27003ec016c00fb006b003ec301c18e1) (ReplayFast.packedGroup 4 0x2b7852f80ade103e02b7841180ade104e02b7841580ade105e02b7845c80ade10ce02b7813880ade059e02b7862780ade106202b7841680ade105202b7841280ade104202b7816680ade10d602b7840d80ade109a02b7819680ade107602b7839880ade044a02b7839780ade013602b7815b80afe00a602bf818180afe04fa02bf804380afe010202bf815a80afe12a202bf818780afe041a02bf85a680afe13960d40815bc0b3c056f0731015bc313c056f0831015bc20b4056f0829015bc2094056f0821015bc2014056f0c85015bc0234056f0a45015bc020c056f0303015bc2544056f030f015bc06a4056f092d015bc24ec056f0a5305e34082e04a6020b812a8082e015e020b80588082e189e020b83cf8082e03c2020b85568082e0ff6020b86868082e035a020b80c78082e041602b7827d80ade0b8202b7857680ade0db202b7836b80ade0b7e02b781f280ade10c202b7802880ade117202b780b680ade107602b7841580ade159602b7843380ade104e02b7846f80ade104602b7840f80ade10d202b7840c80ade109602b7815b80afe092202bf80c980afe02de02bf80ef80afe12c202bf810680afe040e02bf83c780afe0f4202bf868b80afe036a02bf812080afe100a02bf835580afe044602bf811580afe0aca02bf804080afe12860930815bc0f94056f05bf015bc1704056f0c4f015bc2184056f082b015bc209c056f0823015bc207c056f))
def a4 : List (Nat × Nat) := [(2,0x38a10007f83f01f20f007083341820ac0300104060020), (19,0x7f83e41c00be05c024c0c0036), (39,0x7141fe0fc07c83c01c00ce06683041580930300104060020), (40,0x3fc1e40e405f02c015e0a90510248122084), (61,0x8003fc1f80f907903b81c00df06a030417c09804901f00c0036), (62,0x15c09e03901b80c805e02080dc06002f016808804001f00c804801c004), (137,0x10007f83f01f20e006f835017c0b8057028813c09204201f00e2064030013c0820300168080032004), (183,0x10006082f81700b605702a4132091), (199,0x4001820be05c02c013a091), (259,0x38a10007f83e41e40de06682f81700b705802a4144092), (261,0x1c508003fc1f80f9078038019c0cd06082f815209204881c40c004902080c005a020), (318,0xeac7032aa02000dc06402080e006002f016808003e004), (320,0x7002e01600a905182440c0018), (328,0xa704b823c0ce03901b80bc054028013c092041017808003e004), (347,0x5002000ff07c83c81c80e006a03201820be054824812008404001c40dc064030010406002d0100064020004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b7839880ade189e02b7841880ade105a02b7841480ade0e5e02b7811a80ade013602b7857780ade011a02b7804380ade010202b7843b80ade0a5202b782ff80ade041a02b785a680ade135a02b7810881ea200b700ed002dc1cc400b70837002dc1bac00b70cd5002dc184400b7067f002dc20f400b7072d002dc045400b7071d002dc22dc00b7007b002dc000c00b70903002dc019c00b70937002dc046400b70b05002dc016c056f0a09015bc01e41439007b838e801ee022a007b8396801ee142e007b8681801ee0282007b804a8224200730731001cc201400730039003dc175c00f70b2b003dc344400f705a3003dc170400f7051b003dc044c00f701470522400e6100a00398120800e60e6200398627800e60072007b803d80ade15da02b7836c80ade0dae02b782df80ade07ca02b7843080ade0c1202b782b280ade117202b780b680ade023e02b7841d80ade105602b7839680ade022a02b7843380ade104e02b7841180ade103e02b7843480ade103202b7842580ade02b202b7856580ade11be027c80acc1c7402b307e300acc06ac02b3092d00acc242402b3080100acc08bc02b3022b00acc286c02b3006f050e401ee0e62007b83cf801ee01da007b803d8056602da0159808f805660226015980a380566027e015980a0805660286015980a2805660296015980af8056617f2015980ac80ade056a02b7809680ade052202b7829480ade18aa02b780ee80ade116e02b7806380362056b011f015ac1cc4056b0a7d015ac17cc056b0c57015ac1cb4056b071d015ac0774056b0a9d015ac286c056b0a13015ac1c2c18f90159808f8056602da01598398805660fc6015980d580566125a0159848480566045e0159848280566143601598127805660e460159838e80566151a0159804d805660a5201598044817ea00f700ed003dc20dc00f7049f003dc335400f70611003dc15bc00f70b5d003dc064c00f7072d003dc045400f7071d003dc225c00f70867003dc22e400f7082f003dc20ac00f70827003dc01ec02b30ae500acc04b402b3008d00acc256402b30d0300acc03a402b300c7006c401ee0e5a007b82b7801ee0fc6007b80d5801ee125a007b8400801ee031e007b80ef801ee0456007b8281801ee0f42007b850e801ee0d66007b8031801ee010608ea801cc201400730731001cc08940073072f001cc00e400f70aed003dc1b6400f706d7003dc0f9400f70609003dc159400f708b9003dc05b400f7011f003dc20ec00f7000b003dc045400f7071d003dc08d400f70867003dc2c8c00f70991003dc285c00f700c9003dc231400f70061003dc01bc00f70159003dc33e400f709e1003dc286c00f708e1003dc020c00f7002b003dc1c2c173d00398397800e6100a00398398800e601da0039803d800e602da00398089800e6028e0039804d800e6007202b5811a80ad60a5202b58046817ca046b000b00ee400e60fc6003980d5800e6125a00398484800e6045e00388089c047c022700ed0089c280402270d1d0089c049c022701230089c045411a10039808f800e602da00398397800e60e62003980a3800e60276003980a1800e602be0039804d800e6143600398482800e60e4e0039838e800e6049e0039851b800e60a5200398546800e6007205fa803dc1cbc00f70225003dc201400f70241003dc1e7c00f70cd5003dc184400f70113003dc15bc00f7000b003dc045400f7071d003dc24b400f70897003dc285c00f7007b011ac018c11dd01798398805e6189e017983cf805e6155a017983fd805e60fca0179811b805e61a1a01798129805e602f20235818c808d60d92023582d8808d60d76023585ff808d6035a023580b6808d6023e02358413808d6031e02358028808d6104602358572808d609e60235840f808d6025a0235811a80ad6040e02b580b780ad615ce02b585fd80ad60e5602b5804380ad60e3602b5804d80ad6028e02b5850080ad6047202b5814780ad6124e02b580c48290a051f00870147c1cac051f009b0147c028c051f009f0147c16c4051f0bfb0147c16bc051f03d50147c1b1c051f024d0147c2444051f00250147c241c051f0a9b0147c2504051f020b0147c1cec051f074f05d9408d6046e02358627808d617fe02358413808d610460235840f808d61a1a023583fd808d6155a023583f2808d60b62023580d6808d600a202358572808d60b5e023583cf808d604aa02358129808d603c202358120808d6100a02358488808d6011a02358012808d6041602358243808d60326023580b7808d603be023584b0808d6041a023583c7808d61a2e023580da808d6044602358115824c20417008d0105c1cbc0417009b0105c028c041700a90105c2834041708ef0105c2884041702230105c1a340417022b0105c0834036101798627805e6106201798416805e6105201798412805e61042017983cf805e604aa01798129805e603c201798556805e60ff6017983f2805e61a1a01798058805e6015a01798057805e604160179852f805e6059e01798196805e6065e01798166805e604e201798190805e6103e0179841d805e602da01798435805e601da01798411805e6103601798413805e6109a01798415805e6105e0179845c805e610ce01798449805e6117a017980a3805e6027e017980a2805e602960179815b805e6051e0179811a805e600a601798181805e6116e017985c6805e6011a01798043805e601020179815a805e612a201798187805e602f202bf810680afe0f1a01b2811ac0cb4046b083b011ac0c84046b0a5f011ac207c046b0823011ac209c046b082b011ac20bc046b08b9011ac219c046b0893011ac09c4046b02cf011ac313c046b0831011ac20b4046b0829011ac2094046b0821011ac0b34046b086b011ac206c046b084d011ac20d4046b00ed011ac1cc4046b0241011ac2014046b0c85011ac225c046b0a45011ac0a44046b00d9011ac2544046b0303011ac08d4057f00bd015fc0834057f0199015fc24b4057f085b015fc338413b1) (ReplayFast.packedGroup 3 0x53002dc091c00b7005b0038c1b6400e306090038c2b2c00e3016d0038c047c00e3072d0038c045400e3071d0038c281400e301470038c050400e301430038c2a9c00e30a1d0038c01c41435005b81288016e115a005b81238016e00a6005b83988016e01da005b802d80ade02da02b7808f80ade022602b780a380ade028202b780a180ade02be02b7815a80ade056e02bf816180afe013602bf815f80b26010e02c9849380b26058e02c9808a80b260e3a02c9849b80b2600e20a1c8163c114c058f0a6d02fd40b0e0e4a02c3839580b0e0e5a02c3851280b0e0bf602c3812780b0e041a09ac815fc1cc4057f009b015fc0234057f0529015fc0454057f071d015fc24dc057f0071054e40ade02da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398056800e6015e0039856f800e60072005b802d801c60f12007183c5801c60ba6007182eb801c60afe00718595801c61a22007182d1801c60b820071841d801c6023e0071808a801c60e3a00718089801c6165a0071865c801c6028e007182d0801c6148a007180d5801c60a36007180b98270a00b70731002dc313c00b70251002dc22b400b7) (ReplayFast.packedGroup 1 0xe60e620039868c800e6000a00398027800e604aa00398129800e603c200398556800e60ff600398686800e60162))))
def a5 : List (Nat × Nat) := [(28,0x7142000ff07e03e41e00cd06082f81580a804881c40c004902080c005a020), (61,0x2aa03c01820ae03881b80a004902080c005e02d0148038010004), (137,0x2e00e407002a012408003e81c40c8060027812406002d), (172,0xff07903901820be057828812409104201b00d003c01c00c005a029), (188,0xe284001fe0fc07c83c01c00ce066830417c0a904901c40c004101800b4040010), (261,0x7f83e41c00c805f02e013c08003701800bc04802080f006002f010007c03200e), (282,0x1e007d038814009204101800b4052019), (327,0xba00ff07c83801900be05c0278130080037018009e048022810407803701800bc040014), (346,0x12c09403c01c00ae054028812407d03881800a004902080c005c02d), (355,0x1c00de06082a013e08e03000d8050018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb0009c1754002703f90009c1b640027067f0009c15bc002706990009c2d740027083d0009c03b40027012d0009c0094002708670009c23fc002708b10009c0514002700e9001c4000e1a32000380028000e009e0003812a8000e04a6000380f08000e0ff6000383f28000e1a1a000380018004e18d6001380098044e0162011380578044e031a0113809b8044e02da011380048044e0afe0113862c8044e0c12011385c08044e027201128004c002403b9001383988004e189e0013812a8004e04a6001380f08004e155a001383fd8004e0fca0013811b8004e1a1a001383648004e17fa0013835d8004e17fe0013808f8004e1172001384138004e10ce001384118004e103e001381388004e0e3e0013800980ade16da02b780358284a04e303d50138c16bc04e305b10138c21a404e308190138c212c04e3011f0138c05b404e306bb0138c31ac04e3021d0138c094404e30271015bc22b4056f0247015bc2804056f0139015bc24a4056f0ba3015bc2d94056f0215015bc3024056f0219015bc0054056f0841015bc121c056f0a61015bc230c056f099d015bc05fc170502718363809c610760271808f809c602da0271835d809c618d602718398809c6048202718402809c60aba027180ff809c6048e02718469809c60eae0271868e809c6028e027180af809c6148a02718465809c60d1a0271812782a3203ff0ba700ffc087403ff0a0100ffc04e403ff014b00ffc24a403ff0b6500ffc036403ff07030481406361a32018d8002806360fca018d80018063618d6018d810e80636009e018d86278063604a2018d812a8063604a6018d80f080636155a018d83fd806361a1a018d805880636015e018d809b80636031a01ff82e0807fe15da01ff836b807fe0b7e01ff81f2807fe10c201ff845c807fe107601ff8415807fe10ce01ff8413807fe104601ff840f807fe10d201ff840c807fe109601ff80ff809c619d60271844d809c60cea0271810d809c6035202718496824ea03ff006b00ffc04e403ff0157068740636023e018d80b68063615be018d8635806360e62018d813880636031a01ff83b9807fe0eee01ff856b807fe071e01ff82e9807fe10ce01ff841d807fe117201ff8596807fe105e01ff8500807fe105601ff809c807fe104e01ff85b2807fe16c601ff8411807fe109e01ff840f807fe103a081a80c6c0874031b0c4f00c6c20c4031b082d00c6c20a4031b082500c6c2084031b025100c6c22b4031b005300c6c091c031b0a0100c6c04e4031b014300c6c2e04031b0a7d00c6c315c031b086b00c6c3404031b001f00c6c314c031b098b00c6c27e4031b021500c6c0864031b001500c6c316c031b07a300c6c063403ff099d00ffc342403ff01ff05c1409c602da0271856f809c618d602718120809c6100a0271813880ade0ba602b7868880ade0b4602b7828d80ade107602b785968353a04e3011f0138c05b404e30c6b0138c09c4056f02b7015fc04b4057f0127015fc048c057f067d015fc2b94057f0b4b015fc209c057f0867015fc20ac057f08b9041740ade18d602b7850080ade02f202b7809c80ade003a0ce68138c047c04e3016d0138c1cc404e3079f0138c06a404e3092d0138c24ec04e3021b0138c05e404e301270138c048c04e30271015bc3474056f0139015bc050c056f015f015bc2e04056f0b65015bc2d8c056f0b7d015bc27e4056f0a7d015bc2fe4056f0c53015bc2224056f0015015bc252c06dd0271808f809c602da02718398809c6048602718068809c613fa0271804e809c600d6027180ab809c614fa027185fc809c6169602718433809c6117202718417809c6105602718413809c610460271840f809c6122202718522809c615ce02718106809c60332027183f38275202f3021d00bcc280402f3013900bcc052c02f3098b00bcc031c01b1013782eb804de106e01378375804de19aa0137836c804de16ba0137841e804de174e013785c0804de10ce01378039804de01c20137809c804de117201378417804de105601378413804de00fe0137801c804de048201378029804de15ca01378088804de012a0137861e804de14020137808c82c120223021d0088c24d402230a210088c23e4022309030088c0174022300690582400e600fe0039806c800e600b600398062800e600720a02803fc049c00ff012305824016e140e005b80628036200730137001cc0464007300d9001cc02f41609000383988000e1a32000380028000e009e000386278000e1062000384168000e1052000384128000e1042000383f28000e04aa000381298000e02f20003801c8000e05c6000381678000e0632000381978000e059a000381388000e06420003808a8000e0e3a000380588000e02da0003808f8000e10d6000380768000e1a3a000380c38000e1036000380a18000e0006005b84268016e1436005b85098016e0e160902801cc1cc400730d19001cc00140073004f001cc313c00730255001cc094c007301e1001cc2ab4007307fb001cc1f9400730237001cc343400730039002dc1b2400b703d5002dc16bc00b70603002dc2ff400b705b1002dc1aec00b70bff002dc047c00b7071d002dc22e400b70827002dc219c00b70823002dc207c00b70869002dc206400b7084b002dc016c00ff055d003fc201400ff0927003fc062400ff0053003fc26ac00ff09a9003fc19b400ff0111003fc2a9c00ff00a7003fc284c00ff06ff003f404460b620111804380446010201118346804460d46011180bd81f6a00ff071d003fc047c00ff0a9f003fc286c00ff06a3003fc019c00ff018104204016e07aa005b82d78016e0b62005b84118016e103e005b84348016e1032005b84258016e0d8e005b841d8016e106a005b808f8016e02da005b83988016e00b6007f8336801c6025a007e802dc1c7400b7072d002dc1cc400b707e3002dc06ac00b7092d002dc056400b70801002dc242400b70757002dc044400b7022f002dc216c00b70a1b002dc067400b700a7002dc291415cd) (ReplayFast.packedGroup 4 0x1385788004e1046001384138004e1056001384178004e04a60013812a8004e0fca0013831f8004e015a001380588004e0b26001382c88004e18ca001386278004e1062001384168004e1052001384128004e10e6001383248004e0f3e001385568004e0ff6001386868004e035a001380288004e031e001383108004e09ae0013845b8004e01b20013806e8004e0482001383a68004e040e001385c28004e02de0013839f8004e0e860013855482fea000700050001c3464000707e50001c3434000707310001c000c002702330009c074c002701c90009c0754002701cf0009c004c022706c90089c1aec0227066d0089c1a8c0227055d0089c1a340227016d0089c04b4022700250089c019402270a450089c02a413fd001383988004e189e0013812a8004e04a6001380f08004e0ff6001380588004e015a001380578004e15d6001380098044e02da0113808f8044e02260137809b8063615da018d836b806361596018d8355806360aca018d8348806361172018d841d8063600ca018d85228063610ce018d8053806360152018d80ae8063612ee0cb2809bc047c026f00ed009bc3474026f0a01009bc043c026f012d009bc048c026f067d009bc2b94026f0b4b009bc209c026f0867009bc20ac026f08b904174044e0e62011386278044e1062011384168044e1052011380a38044e02860113804d8044e0e46011383958044e1436011385808044e00ca06868009c20dc0027))
def a6 : List (Nat × Nat) := [(1,0x7142000ff07e03e41e00cd06082b00e206002080c005a020), (4,0x1e007d038814009204101800b4052011), (9,0x1c50a704602000ff07c838019c0cd06082f81580a904902440dc060028011808202c), (28,0x3a005c029c0e006701c40c806002f014009e04902280c005a00e), (45,0x1700a703380e206e03601780a004f024811406000e), (56,0x155015c0ac03e81c409e04502080f006002f01680a404001f), (63,0x1d001c007103781900c004f), (136,0xe80554097038015c06e03201800a004101f00c005e02d010004401c004), (188,0x33810007103701b00bc050027812408a030016808002200e), (255,0x2aa033810808003881b80d805e028013c08a0300168080022004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378505800de044600378019800de0d2e00378106800de00e6003780d8800de0c1e00378115800de0e3a0a9c8019c00cc006f0037003ac240c00eb00430585401ce12c200738106801ce033201b08037c091c00df06e70037c20ec00df08490037c25ec00df08670037c22e400df082f0037c20ac00df08270037c208c00df081f0037c174400df0bdf0037c1f8c00df01ab0037c200400df09090037c014400df018f0037c08ac00df022f0037c183c00df0b970037c1cb400df071d0037c2a7400df006f0039c286400e70a1b0039c004400e707630039c210400e701a704234004e1a1a001383738004e1076001384248004e12f6001384338004e1172001384178004e1056001384138004e10460013840f8004e04a60013812a8004e0fca001383628004e015e001380568004e0162001382e88004e17be0013836a8004e0b9e001380f08004e155a001383fd8004e00ea0013833d8004e116e0013803c8004e00260073852f801ce1702007380398039e022200e780468039e010e00e780408039e0ada00e7834b8039e0d6200e781068039e169a00e784d68039e042207a88009c3434002702550009c094c002701e10009c1744002705cf0009c1f94002706c50009c1b5400270bdf0009c02c4002700ad0009c02bc002706e70009c20ec002708490009c1fec00270aad0009c01d40027067b0009c22dc002700790009c034c002700130073c023401cf00870073c020401cf056d0073c1a5c01cf06b10073c249c01cf01890073c26ac01cf09a90073c05ec0fb500d386868034e0dce00d3841d8034e109200d384bd8034e10ce00d3845c8034e105e00d384158034e104e00d384118034e0ba200d383cf8034e0e5600d383968034e0d2e00d385778034e035a0206803cc25ec00f30867003cc22e400f3082f003cc20ac00f30827003cc208c00f3081f003cc201400f300d3003cc0234122100758373801d6107600758424801d612f600758433801d6117200758417801d6105600758413801d610460075840f801d60ba2007585ef801d60daa007582e7801d600a600758496801d6048200758402801d612220075844b801d600c600758070801d601ce007585c0801d60656007583f1801d6035600758400801d600a200758115801d60c1e00758396801d60e3a0a9c8009c1b9c0027083b0009c21240027097b0009c219c002708b90009c20bc0027082b0009c209c002708230009c207c002702550009c094c002701e10009c1f94002706c50009c02b400270aeb0009c02bc002700b10009c174400270bdf0009c1b54002705cf0009c2ab4002707fb0009c004c00eb067b003ac22dc00eb00d3003ac016400eb0911003ac22c400eb0063003ac039400eb00e9003ac282c00eb0a0d003ac288400eb09ff003ac1c1c00eb07110481401660cf6005981298016604aa005983f2801660d8a00598058801660ba2005985ef80166155a00598493801660312005984d58016604460059803a801660c1e0059838e8016612b20059803c80166153a005985ca8016600b20137834b804de02f60816803ac19ec00eb06e7003ac20ec00eb0849003ac25ec00eb0867003ac22e400eb082f003ac20ac00eb0827003ac208c00eb081f003ac094c00eb0255003ac1f9400eb06c5003ac02bc00eb00b1003ac173c00eb03f3003ac174400eb079f003ac06b400eb018f003ac081c00eb0b97003ac1a5c00eb016f003ac23fc00eb0bfb003ac01d4026f071b051b4034e12f600d384338034e117200d384178034e105600d384138034e104600d3840f8034e048200d384028034e122200d380318034e01ca00d380748034e141600d385068034e144200d384ff8034e0e0e00d383888240a00c7097b0031c219c00c700d90031c036c00c700bd0031c02fc00c700bb0031c2c1400c709030031c034c1615001383738004e1076001384248004e12f6001384338004e1172001384178004e1056001384138004e10460013840f8004e0ba2001385ef8004e0daa001382e78004e0f3e001383f18004e0356001380298004e125a001384008004e00a2001380c78004e0482001384028004e1212001381158004e0c1e001385cb8004e12220013838e8004e112e0013854e8004e00c6001380738004e11d6001384728004e034606b08001c3464000700050001c013c000707fb0001c1f9400070d0d0001c0954000702530001c000c002706550009c1924002706570009c2bc4002705910009c164c0027063f0009c20ec002700ed0009c1cd40027016d0009c208c00270c650009c02c4002700af0009c209c0027082b0009c20bc002708b90009c219c002708930009c303c002701470009c04e40027014b0009c044c002702f30009c004c026f0233009bc073c026f009b009bc1cac0c61011385d38044e13fa011385d18044e1752011380638044e0e1a00dc8009c05b4002702530009c0954002707e50009c18fc002700af0009c1924002700ed0009c3434002706550009c20ec00270af10009c208c002708270009c20ac0027082f0009c22e4002708670009c1fec002708930009c303c0027014b0009c0514002701410009c04fc0027013b0009c051c002700ad0009c02c4002705930009c078400270aad0009c044c002706210009c04dc0027001300c6c17a4031b0aa700c6c0234031b008700c6c0204031b053700c6c18c4031b063900c6c249c031b018900c6c26ac031b09a900c6c05ec0fb5001386278004e1062001384168004e1052001384128004e10e6001383f28004e0c7e001382c98004e0f3e001386868004e04a6001380d68004e0026018d80c780636040e018d8063806360186018d826b8063602de018d853882fea026f0649009bc1954026f0241009bc2014026f0291029b4044e0b26011383f18044e0356011380298044e125a011384008044e00a201138089804de0456013782f4804de018e0137806282712022705930089c164402270c650089c1924022702410089c2014022700d90089c225c0a6d) (ReplayFast.packedGroup 3 0x1381288004e0f3e001380f08004e155a00138009800de048e00378457800de115a0037833d800de048200378402800de12220037844b800de00de0037852f800de17020037804e800de00aa0037802f800de006e00738039801d6011200758041801d60d2e00758358801d6041a00758546801d60f1a00758107801d6036a007580ce81ef200e70d0d0039c1b9c00e7083b0039c212400e7097b0039c219c00e708b90039c20bc00e7082b0039c209c00e708230039c026c00e70a0d0039c1cac00e7072d0039c088c00e706970039c01cc15dd00378686800de0dce0037841d800de1092003784bd800de10ce00378129800de04aa00378056800de0162003783cf800de01320037804a800de141a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1384158004e104e001384118004e103e001383fd8004e04a60013812a8004e0fca001383628004e015e0013856f8004e0162001382e88004e17be0013836a8004e0b9e) (ReplayFast.packedGroup 0 0x1386868004e0dce0013841d8004e1092001384bd8004e10ce0013845c8004e105e))))
def a7 : List (Nat × Nat) := [(1,0x38a10007f83f01f20f006683041580710300104060020), (9,0x7142000ff07c83c01c00ce066830417c09203801800a004101e00c005a020), (25,0x37615500a803700f806c02e004), (44,0xe284001fe0f907903c01c00de066830417c0ae04f8248122070037018007c03801800b404000e), (49,0x1d00aa814e07003380dc06403001780a8050027812401c004), (60,0x3a015501fe0f2070037c1a80ce05102480dc06403001500a004f024810406002f011008001c004), (105,0xe284001fe0f907803801bc0cd06082f81240910380180082039), (137,0x5540a7044019c06e028013c0920450180080022004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5100b8c286c02e3022f04e1404de02d6013780b680ce2009f0b3f0027c31e4009f081f0027c208c009f08270027c20ac009f082f0027c1cc4009f00ed0027c094c009f02550027c02bc009f00ad0027c02c4009f02570027c2ab4009f07fb0027c1f94009f0d0d0027c013c026f00c1009bc051c026f013f009bc052c026f009b009bc2914026f072d009bc1cbc026f094f009bc034c026f01fb009bc255c026f0241009bc035c026f021b009bc225c026f00e7009bc2be4026f02bd009bc0984026f086b009bc206c109900e780d48039e185a00e785358039e127600e783e381ef201af0a0d006bc282c01af00d9006bc036c01af0717006bc1d4401af0713006bc02fc01af00bb006bc2b5401af0a65006bc260410f900d380768034e052a00d3857e8034e04b200d380858034e109a00d3847a8034e112e00d88060c280401830a030060c047c018301190060c043c018308370060c0cdc168d007583cf801d603ee007580cb801d61926007583f6801d60356007583d0801d615b6007583f1801d6136a00758698801d6113200758521801d602e200758492801d60efa007584e1801d60f8e09968027c1e7c009f0b190027c05ac009f016d0027c0ce4009f01f70027c065c009f0c930027c1fb4009f07e30027c06ac009f04a50027c1e64009f07a10027c1e8c009f09b50027c34c4009f0a430027c30a4009f06b90027c142c009f02190027c0854009f023b0027c25f4009f004905384004e04a60013812a8004e015e001380098013e0252004f80938013e024609668009c00d4002707fd0009c2b24002707810009c1e0c002707310009c03b4002702550009c094c002702570009c1e7c002707e50009c3434002702130009c051c0027013b0009c04e4002701430009c052c0027004f0009c004c00eb0059003ac026c00eb0061003ac2aec00eb018b003ac1fa400eb07d1003ac086c00eb0241003ac036400eb00c7003ac030c00eb0073003ac023c00eb0375003ac29c406b5007381a3801ce14e203608030c023400c3009101de401660e4600598396801660e5e005983fa8016606b20059812d80166068e005980d6801661962005980cb8016603be005983d080d22009f07810027c1e0c009f00ed0027c0954009f02530027c095c009f004f002cc2aec00b3018b002cc1fa400b307d1002cc086c00b30241002cc27f400b300c7006c4013e043a004f81298013e04aa004f80588013e0452004f855b8013e16fa01ba801bc1cac006f072d001bc2b1c006f0aaf03fa400d602d6003580b68102a002707fd0009c1e04002707830009c1cc4002700ed0009c004c006b0abb001ac062c006b07e9001ac1f44006b0173001ac0904006b027b001ac1fe4006b0277001ac096c006b0213001ac1cbc006b0235001ac051c006b0167001ac1fd4006b009b001ac2ca4006b008b001ac09a4006b0bc704a74004e0f3e00138009800d6010600358048800d604f6003581e7800d60f4207ec8009c1ff4002707310009c004c006b07f9001ac096c006b0213001ac1cbc006b0147004d4004e0f4e0013812a8004e04a60013812b8004e0f4a001381148004e137e001380f08004e1606001385db8004e0ffa001385648004e0f3e001385568004e0fca001386868004e03ee001380cb8004e0fda001380d58004e150e001383d08004e047e001380f58004e11d2001380028004e199e001381ac8004e021602648002c1cc4000b016d0002c047c000b02130002c051c000b015f0002c026c000b0725046d4000e04aa000381298000e03c2000385568000e0ff6000383f28000e1a1a0003868c8000e000a000380278000e0006001383748004e0ba2001383738004e07e6001382e78004e0d8a001383298004e0daa0013839a8004e17be0013841d8004e0162001380568004e015e001384248004e15d60013856f8004e12f6001384338004e1172001384178004e1056001384138004e10460013840f8004e002600358119800d603a6003580ea800d6039e0035833d800d612220035834b800d6116e00358457800d611620035847f800d600ee00358506800d600660a0a8009c1fec002702530009c0954002707e50009c1b14002700af0009c2b7c00270d0d0009c1b9c0027083b0009c2124002706d50009c1e7c00270aad0009c004c006b0239001ac03bc006b00c1001ac032c006b00c9001ac0334006b032b001ac00dc006b067b001ac22bc006b06d5001ac2ab4006b0253001ac0954006b07e5001ac1b14006b00b1001ac3434006b05d1001ac2f7c006b07fb001ac1e7c006b0037001ac19ec006b08b7001ac1b9c006b083b001ac2124006b097b001ac219c006b01e1001ac02b4006b0aeb001ac0184006b00d3001ac00d400b3056d002cc249c00b30189002cc016400e709ab0039c26a400e700870039c020400e706970039c1ac400e7017b03ed400d60daa0035833d800d6116e00358046800d611620035801a801ce1a06060e8030c1b5400c305d10030c2f7c00c3067b0030c22dc00c306e70030c20ec00c308490030c25ec00c308670030c22e400c3082f0030c20ac00c308270030c208c00c3081f0030c173c00c302410030c201400c309110030c023400c300350030c183c00c3072d0681400d6011a0035836a800d6116e0035845c800d6105e00358415800d6104e00358411800d6103e003582e8800d6035a003580c7800d6172e00358030800d6141a00358505800d6007a00358020800d612060035801a82c2a00df09610037c083400df078d00d9401860daa0061845b8018600ae0061803b8018601ca006185388018613fe0061806b8018609360061838a8018614f2006180b882102006f06e7001bc20ec006f0849001bc25ec006f0867001bc22e4006f082f001bc20ac006f0827001bc208c006f081f001bc1744006f092d001bc1f8c006f01ab001bc2004006f0899001bc0144006f018f001bc08ac006f0193001bc183c006f0b97001bc2fec006f072d001bc1c74006f0a1f001bc018414e1) (ReplayFast.packedGroup 3 0x18981208062603520189806c8062610e2018980638077202e3094f00b8c1e7c02e3023500b8c0ba402e301a900b8c2f1c02e3020900b8c088c02e302a700b8c1c6c146d004f81298013e04aa004f80578013e01da004f859f8013e18f2004f840f8013e1046004f84138013e1056004f84178013e026e004f80608013e0286004f80b38013e028e004f86398013e1032004f83988013e0f3e004f85568013e1a1a004f8027805c6013601718391805c60e5601718396805c60e5e017184a7805c602e2018980fd8062612ae018985cd8062604820189815d80626188e0189815c806261652018980d480626055e018983d08202a02e3029300b8c0a0c02e3027f00b8c047c02e301a900b8c066402e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1718417805c6026e01718060805c602960171809d805c601620171812b805c6155a01718044805c6010601718048805c6062a0171841c805c604f20171819c805c605b2017183d0805c616ba0171848c805c6106201718416805c6105201718412805c6104201718435805c6103601718426805c6112e017180b880626052a018984ab806261016) (ReplayFast.packedGroup 1 0x1718027805c6012601718129805c604aa01718057805c601da0171859f805c618f20171840f805c6104601718413805c61056))))
def a8 : List (Nat × Nat) := [(1,0x1c508003fc1f80f907803341820ac0300104060020), (2,0x38a0fc04981f40e206e02e013c09204101f00c005a020), (9,0x7142000fe07e03e41e00e1066830417c0ac04981c409e04902080c005a020), (26,0x1fc0fc04982040e2041), (27,0x17c0af04c024c082039), (39,0xe284001fc0fc07c83c01c20cd06082f815e09204801c40dc060027812408203e01800b4040010), (44,0x4b02000fc070830417c0b8057026012607102080e405a010), (48,0x1fc0ae049810407e01f), (55,0xe283fc1f20be05d82e016e096), (57,0x118057027013009302c010405c008), (58,0x4001fc0f907903c01c20cd064030417c0af0560248122084), (96,0x6af0b803f012008003881b80c805002480c005a010), (105,0xa703f819c098049024010808003881b809e04902280f806002000f8060020004), (107,0xd5e14e08f03c819c06e02f01500a004f02480f806c02000f806001c004), (115,0x2000f907903901b00c105f02dc15e0a9051024811c084), (155,0x3f81f809004081c4082010), (184,0xe284001fc0fc07c83c01c20cd06082f815e09204801c40dc0600278124082030016808003e010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1847580006017e000180008013e0056004f802e82a5a009300030024c004c009307310024c03b4009302530024c0954009300af0024c095c0093079f0024c078400930aad0024c1fec009307e50024c3434009300750024c2cfc0093004f0024c0124018f00950063c024c018f00c7006dc036c021b01930086c04f4021b01390086c050c021b0b810086c04340283011f00a0c002402830a7d00a0c0504033b095700cec3134033b0c6100cec062c033b0b5100cec26a4033b01a900cec089c033b020900cec359c033b001500cec31c4033b072704f940506012a01418076805060482014184958050602f2014186558050618ba014186268050604360141804580506010a014180d48050603f6014184058050601ce014183d081532021b019d0086c334c021b008b0086c24ac021b095705b74036e01da00db81298036e04aa00db80578036e03c200db85568036e000e00db806d804360276010d809c804360282010d85da804361702010d85be8043613de010d80c4804361096010d810d80436002a010d840c80436021a01a384958068e031601a384d58068e129a01a381118068e047609e08086c336c021b0c470086c06a4041100db80038036e01da00db85008036e112200db85018036e187a00db808f8036e023200db80678036e106e00db85ce8036e105e00db84158036e104e00db84118036e103e00db85778036e168200db80d48036e125600db80c58036e16a200db84d58036e041200db81118036e172e00db84f08036e002a00db801d82c9a018f00490063c024c018f00950063c2cfc018f00ed0063c0954018f02530063c095c018f079f0063c1f94018f02290063c0074018f00910063c0434018f00db0063c04e4018f014b0063c33c4018f098b0063c255c018f00c700d1c090401b1010d80768043616fa010d802f804360272010d85e5804360312010d8500804360e36010d808f804360a16010d830b80436035202088024c2cfc009302310024c1cc4009300ed0024c094c009302550024c02bc009300ad0024c02c4009302570024c078400930aad0024c08dc00930d0d0024c05c4009300490086c0634021b01930086c051c021b01390086c050c021b014b0086c057c021b009b0086c2e04021b0b650086c2d8c021b07230086c1c94021b072b0086c0674021b011f0086c2054021b08db0086c29f4021b0bf90086c31c4021b0a1b0086c1d9c021b07490086c288c021b00fb0086c03fc021b010d00d1c21fc0347088700d1c299c034709c700d1c1ce4034700bd00d1c055403470a2b006f4067619a6019d8495806760316019d85a8806761356019d84d48067612ae019d84a68067608ee019d84038067602f6019d80c181f3203270a0100c9c30f40327011f00c9c04640327083700c9c2e740327082f00c9c20ac0327082700c9c208c0327081f00c9c2e6403270b4100c9c24ac12ad018d83988063601da018d839780636000e018d804d80636013a018d804f80636028e018d85c08063613de018d85da806361402018d8501806361096018d810c80636002a018d808f806361476018d8628806360442018d80c8806360402018d83d18277a009307310024c05ac0093016d0024c15dc0093092b0024c062c00930b510024c26ac009309a90024c255c0093094d0024c088c009302270024c12940093023b0024c201c009300070024c05f4009309e10024c142c0093004900c6c005415990171859f805c60e620171812a805c604a6017180f0805c6015a01718575805c601da01718058805c604ae01718556805c60fca01718686805c604520171800e805c600b601718599805c6101e01718397805c601b60171809c805c60296017184fe805c6018e0171806c805c6048201718085805c612ae0cf0806dc007401b700ed006dc095401b70253006dc280401b70a03006dc047c01b700c5006dc034401b7098b006dc038401b700d9006dc090401b7010b006dc255c0949005b800e8016e01da005b80b58016e02da005b86678016e0de6005b82f08016e0812005b85db8016e1172005b84588016e105e005b84158016e104e005b84118016e103e005b84348016e1032005b84258016e1862005b802a8016e01c2005b809c8016e11ca005b806c8016e00b600db810b8036e017a00db805f8228a009f0b3f0027c03b4009f02530027c0954009f00af0027c02b4009f02570027c1e7c009f01e10027c2ab4009f07fb0027c1f94009f02370027c3434009f0c790027c207c009f08230027c209c009f082b0027c20bc009f01370027c0304009f013b0027c0504009f014b0027c057c009f004f006dc05c401b700db00c6c0634032701fb00c9c06540327095700c9c24ac032702bb00c9c3214032702b900c9c0214032702af00c9c1e84032701df00c9c06a403270af900c9c30a4032701dd00c9c1e740327021504d84063604fe018d814a806361256018d80c58063616a2018d84d5806361352018d804580636010a018d84a7806360512018d80bd81f6a01b70093006dc2cfc01b700db00c6c0624031b02a900c6c0ba4031b092b00c6c062c031b0b5100c6c26ac031b09a900c6c022c031b008500c6c253c031b02dd00c6c05ec0fb50189808a806260e3a018980058285a01b70093006dc04dc01b70b3f006dc31e401b7081f006dc208c01b70827006dc20ac01b7082f006dc22e401b70bb7006dc1cc401b700ed006dc1e7c01b701a9006dc062401b7011f006dc036c031b021b00c6c2d44031b00c300c6c0aec031b0c8500c6c2c1c031b082100c6c20c4031b082500c6c20b4105100db83cf8036e035200db81048036e012600db849d8036e01b6018d804580636129e018d8535806360f8e018d84cd82d5201b702bb006dc0a9c01b7092b006dc062c01b709ab006dc1c6c01b70223051b4030e17f200c3806c8030e01b600c380638030e0186018d805d80636176a018d853880636131a018d846d806360e8e08ce80c4c333c031302b900c4c021403130cfd00c4c1e840625) (ReplayFast.packedGroup 3 0x5d80a3801761402005d850180176023e005d806780176018a005d80688017613c2005d806f8017601b2005d8382801760e1e005d801280176112e005d858b82e82009f00ed0027c2c64009f016b0027c05b4009f0ccf0027c1bcc009f05e10027c1024009f06850027c2edc009f00250027c01f4009f08b90027c1a7c009f082f0027c20ac009f08270027c208c009f081f0027c21a4009f08190027c212c009f00010027c185c009f000b003d40006176e0001845c80006105e0001841580006104e0001841180006103e0001801280006032e000180fb800060f3e000180d6800060412000180ef800061486000185cb800060f2a000183d080006112a0001864c8000615d20001840b8000610b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa01005fc051c017f013f005fc0514017f014b005fc057c017f0a45005fc2fe4017f00d7005fc0a44017f0bf1044b401ee106e007b8237801ee094a007b8250801ee004a007b841e801ee118e007b848d801ee116a007b808c801ee13fe007b80a28280200bb016d06634013e0e62004f80768013e0e5e004f8027801760136005d804f8017601d6) (ReplayFast.packedGroup 1 0x3dc1cc400f700ed003dc2fec00f7081f003dc208c00f70827003dc20ac00f7082f003dc22e400f7007b005fc047c017f))))
def a9 : List (Nat × Nat) := [(0,0x73e38a95502000f907083341820be05b82a414409e049024410805e027812407c02f010007c032004), (36,0xe284001f80f9078038419a0c105f02bc158071037018009e04902080c005a020), (39,0x38a84001fc0fc07c83c81e00e106703341820be057027812409104201c40dc06402f013c09204502080f806002d010007c032004), (45,0xd860fe07e03c819c0a20490210102071037013c09204502080f806002d010007c022004), (46,0x7f03f01e009804081c4082018), (61,0xfe07e03c819c0ae051026012408404001c40dc06402f015009e04902080f806002d010007c030004), (97,0x2f814e08c033810007d03701b00c005e02a014009e04c024811408203c01c008003200e), (184,0x7142000fe07e03e41c20cd06082b012409003881b80c004f024810407c030016808003e011), (196,0x9401c409203801800b4052019), (198,0x3f01c20cd060828812408003881b809e049022810407c0300168080032011), (201,0xb804001f80f907903841a80cd062830414409204001c40dc06403001400920300168078030011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8180938020602460081859d8020610720081866f80206173a0081803a80206105e0081841580206104e0081841180206103e0081863c80206009e008186678020602da0081808f8020600120081857780206035200818104802061276008185cb802060436008185a880206002a008185a08020615320081804e8020600d60081852280206137a0081857380206045e008180cc82702009f08450027c1edc10b10049800180126002600498398801260ff6004981298012604aa004980578012615fe0049807680126015a004980588012604ae004980f080126155a00498686801260092004f802780206167e0081806d8020600520081804a8020601fe00818040802ee023e00bb8500802ee027600bb809c802ee028600bb85c0802ee14fa00bb805d80406020201498047805261956014985b780526125609568080c2bdc02030bf10080c2084020309570080c24ac0203086d0080c0de4020308190425402ee16c600bb85b2802ee170200bb8049802ee000e00bb8680802ee176a00bb84f7802ee15ee00bb85d2802ee109600bb843e802ee043200bb800a802ee104200bb8045802ee103200bb85e6802ee10d600bb8436802ee044200bb842f802ee031600bb8100802ee0f4609de8040c04340103092b0040c062c010309570040c25140103094d0040c07a40103023b0040c07e4010300bb0040c20ac010308270040c2b94010300810080c023c094900bb841b802ee16ba00bb8419802ee105e00bb845c802ee10ca00bb85db802ee01760101866780406011e01018643804061742010185d38040617020101807080362010300070040c208c01030ae50040c207c0103008f0040c020402030d010080c1784020306b90080c00ec020308690080c326c02030a71048a403fe011a00ff8048803fe0d0a00ff85d2803fe023e00ff8618803fe02720a008014c000c00530b3f0014c1cc4005302550014c094c005301e10014c02b400530aeb0014c03b4005300af0014c02c4005302570014c08dc00530d0d0014c0934005301710014c07240053018d0014c064c005301470014c04e4005301430014c0514005301490014c052c0053015f0014c203c00530b810014c2d9400530b630014c1c8c005307250014c073c0053011f0014c205400530a7d0014c2fe400530c710014c23ec00530a1b0014c236c005307670014c1d2400530a230014c03fc005301010014c21fc005308870014c271c005307390014c043c005300bd0014c27d400530a270014c00a401b901cf86698073e174201cf84958073e031601cf800f8073e11f201cf84ab8073e128a01cf84a68073e13f201cf80328073e03d201cf80fc8073e002a01cf82408073e1936041480e4c03b40393016b00e4c05b4039300bf00e4c332403930ccf00e4c24ac0393018b00e4c007c03930bb700e4c255c0393094d00e4c1bd40393005d00e4c08ec039301f900e4c218c0393000700e4c3404039300bb00e4c00ec039300e100e4c03640393074304f04036e167e00db83988036e01da00db81298036e04aa00db80578036e015a00db812b8036e0f3e00db80f08036e155a00db811b8036e1a1a00db863c8036e026e00db840f8036e104600db84138036e105600db84178036e018200db80a38036e027600db809f8036e02ce00db80a18036e029600db80af8036e01b601c980ce80726012601c980d380726125601c980c580726129a01c9840380726036201c9808f80726039201cf810d8073e010e01cf84ab8073e039e01d3806180a1a010f018b0043c023c010f008700e9c020403a7094f00e9c0c5403a707a100e9c1e3403a7018500e9c077c03a7090100e04073e061201cf843a8073e160e01cf84148073e1062082c80e4c062c039309ab00e4c26a40393018300e4c0614039307cd00e4c35840393017b04a7406c6067201b1804780c1a034f02bb00d3c023c0559019d809b806760e62019d804d806760e46019d8392806760e56019d839780676129e019d80ce8069e12ae01a7813f8069e050e01a781498069e031601a786588069e023e01a784a28069e129a01a781448069e144a01a780f68069e03ce01a784038069e049e01a780c282732033b024100cec24ac033b02bb00cec0ab4033b02b900cec2034033b081300cec047c033b024f00cec0abc033b0a1b00cec1e84033b078d00cec08bc037d00db863c8036e103e00db84118036e104e00db84158036e105e00db83988036e04a600db812a8036e016200db85568036e148a00db80638036e01b6019d80468067601220308806dc03b401b70253006dc095401b700ad006dc02c401b70257006dc2ab401b70d0d006dc026c01b7072f006dc034c01b700d7006dc090412ad00c780128031e112e00c7857b8031e04ce00c781628031e109a00c784108031e10d6081a8027c03b4009f079f0027c07dc009f01970027c323c009f0c930027c352c009f02410027c013c018f00bf0063c031c01b700db00cec0434033b01a300cec0674034f041f00d3c023c0859019d807680676023e019d85008067602be019d80a5806760276019d8049806760e62019d811b80676046a019d80ce8030a0347052300d1c2ce41679019d810d806760282019d8047806760a4a019d80d68290a0283054b00a0c32ac116d010d82a480436011e0576806dc1cc401b7009b006dc1cb401b7072f006dc106c01b70419006dc107c01b7042b006dc06b401b70c4d006dc077c01b708b7006dc1e8401b708c102114031e01da00c780758031e028e00c785008031e140600c7808f8031e018a00c782908031e0a9200c786698031e116e00d8805fc05ac017f016d02bb4013e0f3e004f86498013e032e004f80768013e009e00bf8046802fe010600bf8048802fe0cd200bf8342802fe08e200bf83d0802fe046a00bf80ef802fe035a05f88027c1e7c009f0c930027c03b4009f004f005fc2bf4017f005d005fc01ec017f0773005fc1ddc017f0b39005fc1124017f033f005fc10d4017f0437005fc2b3c1181) (ReplayFast.packedGroup 3 0x91006dc225c01b708f5006dc231c01b700d9006dc2e7401b700e9006dc22d4157900bb841b802ee15e200bb8411802ee104e00bb8415802ee105e00bb8076802ee05f200bb85d3802ee012a00bb8089802ee02720c14804ac03b4012b00e1004ac052c012b0929004ac03441405008180b58020602da065e8024c2bc4009308230024c209c0093082b0024c20bc009300ed0024c0ebc009300350024c0eac009303ad0024c300c00930b090024c20ec00930c1b0024c059c00930b290024c0e6c009307a103ff4004e0ff6001381298004e04aa001380578004e15fe001380768004e04ae001380018004e0f3e001385568004e0fca001386868004e0e620013800980126009200818123802060252))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff8417803fe01da00ff841c803fe05f600ff866e803fe184a00ff804a803fe02720112806dc012401b70081006dc2bc401b70823006dc209c01b7082b006dc20bc01b700ed006dc20dc01b7065f006dc166c01b70bd3006dc2d7401b70b37006dc246401b70831006dc20b401b70829006dc02ec01b70c8f006dc01d401b7053d006dc21d401b7) (ReplayFast.packedGroup 0 0xff8578803fe104600ff8413803fe1056))))
def a10 : List (Nat × Nat) := [(9,0x38a10007e03e41e00e1066830417c0ac038818009e04902080c005a020), (20,0x7142000fc07c83c01c20cd06082b815809204801c40dc060027812408203e01800b4040011), (36,0x7f03f01e40c105f02b012607103701900a804f024810406002c), (39,0x39f1c540d4066), (64,0x3f81f80ac04081c408202c), (67,0x4001fc0e106f036c19c0c105f02e013e09002080fc05e010), (74,0x5540a7824010808003881b809e04902280c0040011), (93,0x15501f80ce056024010808003e01c40dc06402f013c09204501800b0040004), (95,0x3f81f809e04081c408201e), (99,0x15c0a2049024010804f00f804001e004), (109,0x8003f81f80f907903c01c20ce06683201820be05602100f807103701900c0054027812408a04101800b0040004), (127,0x3f819c0ac051024812008404001f80fa071037013c09204501800b0040004), (134,0x7f03f015c09e03e010407e01e), (160,0x3f815c0a204f024810807e027807801e004), (206,0xbf05f028012c08003f81f80f907903841a80cd062830417c0ae04902400e206e030010407c030016808003c010), (209,0x1fc0fc06082f815c0a304f010407e01e), (211,0x7f02b813c09002080fc03c010), (216,0x7f03f015c09003e010407e010), (228,0xd8610007f03f01f20f207803841a80ce06683141820ae04902040e206e030013c092041018008003c011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f84428083e118e0ae48106c0074041b010b0106c094c041b06f90106c1bec041b0b6d0106c0154041b01610106c30dc041b0a3d0106c283c041b075305f24081e0216020782dc8081e17820207840c8081e18e6020784138081e10460207840f8081e07be020781f08081e1096020783988081e03ce020785fd8081e032a020781028081e0136020783968081e15de020780d48081e0412020780ef8081e09ee020783d08081e002a0207861d82ba2040b001d0102c0274040b00a30102c2d94040b098b0102c2d6c040b070104814079e021601e783978079e013601e7804e8079e014601e785e782e8a03ab082300eac207c03ab06cf00eac16e403ab03e100eac1b4c03ab083700eac1cc403ab079f00eac323c03ab0c9300eac352c03ab007500eac158403ab0b9900eac090403ab0ae500eac024403ab072f00eac009403ab009b00eac02a403ab016500eac27fc03ab0a2100eac284403ab006900eac1d84168d01d380b58074e02da0cce80c1c1cc403070ac900c1c0f8c030707fd00c1c00d403070c0300c1c0da4030703dd00c1c0f840307034b00c1c2ad40307083b00c1c047c0307072f00c1c20640307018300e9c09b403a700f100e9c005403a70c2b00e9c04e403a70b6500e9c27e403a70ab905934060e07c6018383c08060e0f06018380cb8060e01b6018380248060e0482018380858060e0fa20aba806dc0f8c01b70091006dc023c01b70abb006dc0ecc01b7017303f4401260136004980a38012602ca004984ca828d2002700030009c0954002702530009c02bc002700130024c2bc4009308230024c209c0093082b0024c20bc00930049006dc04a401b7083905fa40126000600498009801260102004985788012604a60049812a80126015e004980568012601620049812b80126155a004983f2801261a1a004980248036e01b6018380c18074e03a601d5859f8075601fe01d5808080756022e01d5804780756011601d5804280756189601d581758075610ea01d583128075615ee01d58297807560c3201d5830d80756105201d5841d8075610e601d585ee80756105a01d585a480756106201d5860e82462022f0253008bc3434022f0aad008bc0954022f0257008bc02c4022f00ad008bc02bc022f00ff008bc0404022f0735008bc2bc4022f0afb008bc03b4022f01e1008bc1fec022f0149008bc007c022f0147008bc04e4022f0145008bc052c022f009b008bc044c022f072f008bc06bc022f0c4b008bc24ac022f08cd008bc255c022f086b008bc0d0c022f085d04254007e1046001f84138007e1056001f80768007e1402001f85018007e187a001f808b8007e01a2001f86618007e1062001f84168007e1052001f843a8007e003e01d580708075613fa01d586438075602c201d586728306a03a7073500e9c012403a7008100e9c1e7c03a70c8f00e9c324c03a70d4b00e9c090403a701d300eac167403ab0b3900eac10cc03ab051100eac024403ab058700eac1cbc03ab015505254074e0f3e01d386498074e0e6a01d3857d8074e01da01d380cc8074e0a5e01d3829f8074e18c601d380478074e0e5e01d380e78074e028e009a80ccc066403a7009100e9c02340c5101998120806660f3e01998649806660e6a0199807680666033201d380e78074e028e01d3809f8074e02ce01d380a28074e029601d3804d8074e16b201d381488074e0e5e045880e7c1e7c039f0c9300e7c065c039f01f700e7c1cd4039f0a0100e7c280c039f011700e7c090c039f00cf00e7c043c039f00d100e7c2dd4039f0cbf00e7c201c039f020500e7c1cbc039f07b300e7c026c039f0a7300e7c027c039f0a7106604066615e20199841180666104e0199841580666105e019980768066610720199866e80666184a0199844b8066611ea019980a5803620307025300c1c3434030707e500c1c2ab40307000300c1c09540307025700c1c02c4030700ad00c1c02bc0307001300c1c036c0307004900c1c0204030700ed00c1c07840307007500c1c2cfc030700ff00c1c0404030701cf00c1c022c0307008500c1c074c0307019900c1c04e40307014b00c1c044c030701af00c1c24ac0307018b00c1c2d440307094d00c1c26ac030709a900c1c201c0307018300eac061403ab07cd00eac05ec0c5501d3857d8074e190a01d384a78074e05da01d384958074e031601d385a88074e169a01d384d48074e030a07a880e7c094c039f0d0d00e7c2ab4039f025500e7c095c039f00b100e7c02b4039f00af00e7c1f94039f007500e7c03fc039f010100e7c1cd4039f00ed00e7c0784039f07fb00e7c0524039f019900e7c051c039f013900e7c052c039f009b00e7c044c039f01af00e7c24ac039f018b00e7c2d44039f095700e7c2534039f09ab00e7c26a4039f0d2b00e7c201c039f018300e7c05ec0f9901af82878317a0333007500ccc1e7c03330a0100ccc224403330a0300ccc30f40333011700ccc090c03330cc300ccc20c40333082d00ccc20a40333082500ccc21cc03330ae100ccc2d04033301a900ccc24ac0333018b00ccc2d44033301df00ccc255c0333094d00ccc26ac0333079500ccc3494033301f900ccc309c033309a300ccc06bc14b90149839a8052615f60149863c80526190a01498439805261256014980c580526104a014984ab80526129a014984148052619020149840380526105a0149839780526047a01498418805260136014985a2805261232014985838052602ca0c428080c1cd402030af10080c208c020308270080c20ac0203082f0080c03b4020300910080c042c0203010100a4c007402930b3300a4c026c0293072b00a4c1cbc029300e100a4c280c0293013f00a4c052c01ad00e180628038601a200e1806c8038601c209fc8080c042c02030afb0080c03b4020302630080c0bdc020302c10080c31e40203083b0080c21ac020308730080c206c020308250080c2134020308290080c225c020308f50080c20b4020300d90080c20c40203014b0080c306c1231) (ReplayFast.packedGroup 3 0x207804e8081e16ca02078604824a2016b07e5005ac16e4016b0bc1005ac2064016b0c73005ac03c4016b0237005ac20dc016b0b5d005ac2464016b0bff005ac209c016b03df005ac0f84016b084b005ac04a4016b06cf005ac2ff4016b0255005ac094c016b0257005ac2ab4016b010b005ac0074016b020d005ac02d4040f01ff0103c081c041f01190107c2b94041f08c705a3408360fca020d82dc808361782020d840c8083618e6020d800e808360216020d807880836046e020d841b8083616ba020d848c8083617fe020d84138083607be020d81f0808361096020d8094808360d9e020d82db8083604aa020d81298083604ae020d855680836041a020f80ff8083e0e6e020f81038083e0232))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb582dc802d6178200b5840c802d618e600b58078802d6046e00b5841b802d616ba00b5848c802d617fe00b58413802d6104600b5840f802d607be00b581f0802d6109600b58686802d60d9e00b5841e802d60e6200b583cf802d604aa00b58129802d603c200b58556802d6016a020785a08081e1256020784ab8081e1732020783978081e0136) (ReplayFast.packedGroup 0 0x2d60fca))))
def a11 : List (Nat × Nat) := [(9,0x1c508003f01f20f007083341820be05601c40c004f0248104060020), (15,0x17e42e00f206702b810007f03e81c40dc06402a013c09204501f00c0040011), (36,0x75638183f810007f03e81c40d806402f013c08203e01e00e0060020), (90,0x38a10007e03e41c20cd06082f812008003f81f00e2064030013c09004101f00c005a020), (109,0xfe06402f8140093048812008203f), (112,0x6701b80d205e028013c092045018008002200e), (128,0x3c819c0ac051024812008404001fc0fa07103701900a804f0248114082030016008003e004), (139,0xe284001fc0f907083341820ae056028812409004001f40e206e030013c09204101f00c0058020), (164,0x8003f81f20f207203841a80cd06283041580a2049024010007f03e81900c0054027810407c030016008003c010), (193,0x35783f81f80f9079038419a0c806082f8126071032013c09004502080c005a020), (204,0x2000fe07c83c81c20df06703341820ae056028812409104202000fa07103701900a804f0248114082030016008003e004), (215,0x15541580a204f024805801e), (231,0x17008003e41e40e106f83341820ac051024812208003e81c40dc064028012408a04101f00c0058020), (233,0x1cfc1fc0fc07902040e2041), (234,0x1abcc6810007f03f01f20f2078038419a0c806082f815809104202000f806e032018009e04802080c005a020), (243,0x155010007f028013c08a04101f00f006002000f8064022004), (258,0x5540a082400bc05002780f806002d010007c022004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f83978318a023b0ac10531402e60e6200b9808f802e6142600b9810c802e604aa00b98129802e603c200b9811b802e617fa00b98428802e6155a00b983f2802e61a1a00b9841c802e607c600b982de802e616ce00b985ae802e6108200b9848c802e615a600b98429802e60ede00b985ff802e60172011d818f8047618e2011d827c804760322011d83d18047602fe08fc805cc16f4017303e3005cc2d9c01730731005cc1e7c01730c8f005cc324c01730075005cc158c0173090d005cc123c01730673005cc01c40173072f069e4024e016a0093808f8024e0e62009386868024e00060093811b8024e0026009385fe8024e1172009385db8024e03a6009383f28024e15ea009384148024e104a009384108024e04aa009381298024e04ae009380f08024e155a009380c18024e023a009380948024e040e0093859f8024e0172009380488024e011e009380458024e010a009381088024e02760093809c8024e02860093853e8024e10d60093807e8024e01e2009385b68024e16ca009380ce8024e0126018184ab8060617de018182338060618c60181823d806061082018185a8806060316018180c0826a2012702530049c3434012707e50049c2ab4012702550049c0784012702570049c000c012702370049c2ff4012708b90049c2edc012701d30049c047c01270b3f0049c2db40127019d0049c03c401270b650049c024c041b0c0904944024e01e200938049808361892020d80c580836128a020d84a68083603da020d80f4808360476020d8403808361ab2020d85e4808361096020d842f808360f46020d80be823f2033b00f100cec0904033b092b00cec312403fd00fd8158803f6129e00fd8185803f605fe00fd8495803f6031600fd85a6803f616a200fd83d4803f6030a09a8805cc2cfc01730129005cc094c01730d0d005cc1f9401730237005cc2ff401730183005cc047c01730731005cc22e401730bb7005cc074c01730255005cc07840173020d005cc084401730147005cc059c01730143005cc057c0173009b005cc322c01730723005cc1c9401730a1b005cc284c017308db005cc300401730965005cc1bfc0173070b005cc1cf401730737005cc02e401fb00fd00cec299c033b0a2300cec08c4033b001500ce40846025202118615808461402021181588084604720211849580846031609448106c3434041b07310106c04a4041b011f0106c32ec041b083b0106c1e7c041b02550106c094c041b01e10106c1f94041b010b0106c08340423020f0108c051c042301670108c050c042301d50108c026c04230aa70108c2a4c04230a110108c07ec042301950108c255c042307230108c092c042309d30108c286c042309d10108c1e640423079d0108c1e4c0423022f0108c077c0423095f0108c26c4042301c10108c06840bf9020f80948083e0f3e020f86158083e1402020f81458083e0472020f80ca83242041b010b0106c047c041b07310106c1f94041b02370106c0894041b072f0106c0754041b00490106c30ac041b09190106c31e4041b0bff0106c207c041b082704114081e023a020785568081e0fca020786868081e191e020786a58081e00ea02078103808360122020d804781502040f02410103c3434040f079f0103c324c040f01290103c047c040f07310103c1f94040f02370103c32ec040f083b0103c081c041b0b2f0106c2d04041b04250106c207c041b072f0106c208c041b00490106c209c041b091905ff4081e0482020786868081e0f3e020786498081e032e020780fb8081e023e020783988081e0fca0207811b8081e03aa0207868e8081e0486020785ba8081e100e020783d88081e0f6602078103808360e4a020d8396808360e5e020d85248083608f6020d8227808360f42020d80d68077a040f0d0d0103c04a4040f0cbb0103c20ec040f079f0103c026c040f0a4b0103c0124040f01650103c0554040f09190103c2844040f0bff0103c092c040f0ae90103c2754040f07a10103c1e4c037901d5809480756023e01d5839880756028e01d580b380756028601d5804d80756148a01d5854980756141e01d58391807560e5e01d5812780756143601d5823d8075608e601d58117807560f4201d583c6806fa023b011f008ec08dc023b0bfd008ec0954023b0253008ec095c023b0aad008ec1f94023b0d0d008ec20e4023b05bd008ec16ec023b0b67008ec2d74023b0bf5008ec2464023b0bff008ec209c023b0823008ec207c023b0869008ec2064023b011d00eac31cc03ab00f100eac280403ab013900eac2db403ab0b6500eac24a403ab01ff00eac302403ab024100eac255c091d011d82de8047616ce011d82dd804760da2011d8398804760f3e011d812680476191e011d86498047600ea011d82b18047617da011d8339804760e5e011d804680476004a011d8038804760136011d805480476028e011d84ff804761442011d868e8047600d2011d83af822ca016b0731005ac3434016b0003005ac08dc016b0013005ac2ff4016b08b9005ac2edc016b01d3005ac1f94016b0ae3005ac0954016b0253005ac095c016b079f005ac0784016b0aad005ac20dc016b06d3005ac0f84016b05b9005ac2f04016b03df005ac2d74016b0129005ac2064016b0919005ac212c016b0bff005ac209c016b0823005ac207c016b0207005ac02d4023b011d00eac1d5c03ab00b300eac02dc03ab0a3500eac321c03ab014700eac026c03ab072f00eac2fec03ab019500eac324c03ab0c9100eac31cc03ab023900ff402d61a1a00b583f2802d6155a00b5812a802d604a600b580f0802d6002600b58001802d60da600b5811b802d6106e00b585ae802d6123200b585ff802d6104e00b58411802d6103e00b58103802d6025200b585fe802d6117200b585db802d603a600b580ea802d2040f05b90103c0f84040f00910103c023c040f008b0103c0214040f0b410103c19c4040f068f0103c1a9c040f092b0103c062c040f0b510103c2d34040f09a90103c06140f51) (ReplayFast.packedGroup 4 0x1270d0d0049c000c012702370049c004c01270bfd0049c22e401270bb70049c074c012702550049c094c012701e10049c2ab4012707fb0049c1f94012707310049c02d40127011f0049c024c016f0755005bc1dac016f0721005bc1d5c016f00b3005bc02dc01730d1d005cc051c01730143005cc057c017308d7005cc284c017308cb005cc236c0173022f005cc08640173070b005cc093c0173023f005cc1d24017300b9007dc29ec01f7011d007dc05fc01f70b3f007dc060401f70091007dc023c01f7008b007dc299c01f700fd007dc03ec033b0c71051140606046e0181808e806060252018180a380606023e018183988060604aa018181298060604ae018180f080606155a018183f2806061a1a0181804d806060e5601818397806060302019d80c18067612ae019d82398067608f6019d83c6806760f4201be80c1c06740307092b0158406060252018180b3806060f3e018180858060603aa018185088060603f6018180ca806060496018184e98060613a2018183cc806060f3a018180ef8060612b6018184d8806060ef6018180d08269a02ff01f700bfc065c02ff09bb00bfc2a1c02ff01fb00bfc090402ff0c8f00bfc01d402ff080700bfc1ebc02ff09d700bfc267c02ff07bb00bfc05fc0303009100c0c023c0a81017f80a3805fe0e62017f857a805fe1052017f8412805fe1042017f804d805fe03aa))
def a12 : List (Nat × Nat) := [(73,0x1c508003f01f20f007083341820be05601c40c004f02080c005a020), (126,0xf907903841a80c806082f8144092048021009003a01b00b803c010), (142,0x3e81820aa049813009003a), (193,0x1e40e106f835019c0c8051024812008404001c40dc06c027812008a030016808003c004), (263,0x2e010007c83c81c20cd064030412409004001fc0e206c0278120060018), (264,0xb804001f20f2070835019a0c8060824812008003f81c40d8060027812006001e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d007dc24ac0ad100eb841b803ae16ba00eb848c803ae106200eb8416803ae105200eb8412803ae104200eb8129803ae04aa00eb8058803ae03c200eb8686803ae016e00eb8075803ee013a00fb805a803ee148200fb8149803ee06ae00fb8223803ee01e600fb8435803ee186200fb842e8212a01d70d0d0075c095401d702530075c078401d700b10075c02dc01d708370075c2d7401d709190075c20c401d7082d0075c20a401d708250075c208401d707310075c02bc01d707fb0075c291401d7009b0075c1c8c01d7072d0075c037401d701f50075c290401d7093d0075c0a4c01d70b990075c115c01d703570075c111c01d704770075c251401d700f30075c207c01d7086b0075c064401d708230075c217401d704150075c209c01d7084b0075c005401d7082b0075c261401d708a10075c20bc01d7022f0075c358c01d70c690075c04ac01d701250075c048417e500dd841b8037615da00dd837080376092e00dd8193803760c1a00dd805a803760d2a00dd845c80376107a00dd80fd80376027200dd842a803760dee00dd86168037610ae00dd8092830f2016f0731005bc1cbc016f009b005bc0284016f009d005bc027c016f00b5005bc07d4016f093d005bc2514016f0191005bc02dc01bb00f3006ec001c01bb0c31006ec2ed401bb09ef006ec212c01bb00150628402de106e00b785ae802de123200b78418802de105a00b78414802de104a00b78410802de04ea00b7816a802de054a00b78435802de0e3600b7840d802de146e00b78426802de005600b78481802de002200b7801e827ca016b0837005ac2d74016b0919005ac0fb4016b05c7005ac2184016b0327005ac20ac016b00f3005ac209c016b0c31005ac208c016b084b005ac207c016b0869040c401360e62004d8564801360ffa004d81b98013606b2004d813b80136009a00b5800a802d60e5e00b58079802d6000e00b580c5802d613de00b5855d802d6013a00b580488026a01330d0d004cc095401330253004cc078401330003004cc004c013300b1004cc024c01330047004cc20dc01330b5d004cc246401330731004cc02b401330aeb004cc1e7c01330aad004cc1f94013301f7004cc065c0133004d004cc323c01330c93004cc352c01330075004cc09040133093d004cc2b2c013303ed004cc172401330569004cc1b8401330861004cc125c0133012b004cc023c0133083d004cc20ac0133072f004cc026c01330827004cc028c013300a5004cc059401330189004cc28440133060d004cc092c013301ad004cc082401330a43004cc077c013304ff004cc086c01330a53004cc1e3c01330c33068b40136106e004d85ae801360f3e004d83c0801360f0a004d83d2801360f4e004d8564801360ffa004d86018013606e6004d81f78013606b2004d840180136105e004d838d801360e5e004d8048801361056004d804d80136104e004d805080136013e004d80b280136146e004d801780136005a004d8431801361a2e004d8429801360496004d808280136145e07d68023c1cc4008f06e50023c102c008f01f50023c2904008f093d0023c2514008f04a50023c352c008f018b0023c0644008f072f0023c0ce4008f05770023c142c008f00f30023c001c008f071b0023c0054008f09ef0023c011c009b009d0026c00ec009b09f30026c026c009b004d051b4024e0e620093804c8024e1632009380b58024e02da0093801a8024e03a6009383728024e0bc2009382048024e14820093849e8024e176e009380fa8024e00ba009386a58024e1172009384a28024e026e009384178024e0316009380c88024e01e6009380038024e10560093805f8024e0a16009384138024e0e360093800a8024e1046009384f78024e103e009380238024e0076009384348024e13e60093851b8024e10320093801e8024e0056009384258240a002700030009c1e7c002702550009c094c002701e10009c2ab4002707fb0009c1f94002702370009c3434002700130049c2bd401270bfd0049c20a4012708b90049c209401270bb70049c074c01270093005ac2bc4016b039f005ac1914016b058b005ac191c016b0873005ac208c016b0735005ac209c016b0bff005ac2464016b00b9005ac02dc016b0c93005ac02d401bb0bed006ec046c01bb0757006ec1cbc01bb0a35006ec051c013500b982c5802e6073e00b98048802e6011e00b98045802e6010a00b98299802e60c3a00b98316802e60c6a00b98495802e6031600b985a8802e6169a00b984d4802e6030a07a8805bc1f94016f02ef005bc03c4016f0237005bc2bc4016f0823005bc209c016f0bff005bc2464016f039d005bc0e7c016f0589005bc162c016f0af5005bc20a4016f0825005bc21cc016f0869005bc2064016f084b005bc191c016f0129005bc3434016f0643005bc20ec016f0735005bc0954016f0253005bc095c016f01e1005bc2ab4016f00b7005cc14cc0173092b005cc255c01730bed005cc1cbc0173009b005cc0274017300eb005cc051c01730ba3005cc24bc01730929005cc30ac01730a03005cc302401730caf005cc1d740173070d006e402de01e200b7811b802de15e200b78411802de104e00b785ff802de123200b783f2802de073a00b781cf802de0b1200b782c5802de15ea00b78414802de104a00b78439802de10d200b7840c802de109600b78686802de0c8600b7841d802de0e6a00b78323802de0f3e00b7812a802de04a600b780f0802de021600b7800e802de187200b784fe802de16c200b7810a802de03ce00b7822d802de03f600b780ca802de12ae00b785d5802de151200b784d8802de09a600b783d6802de0f2e00b783c8802de186a00b783d4802de0c6a00b784f6802de0f6601bc805ac1cd4016b0af5005ac20a4016b0825005ac21cc016b0647005ac162c016b039f005ac1e7c016b0c8f005ac324c016b0d4b005ac01d4016b0533005ac2fb4016b0241005ac1874016b0091005ac1cbc016b0025005ac026c016b00a9005ac05941715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8b00c0c0214030300fb00c0c046c030301f500c0c25140303018b00c0c24cc0303010d00c0c1564030307df00c0c1f840303093f06104046e01f6011b82b48046e0cf2011b834a8046e0d5e011b80c58046e16a2011b85a68046e1352011b80c281ea201d707310075c095401d702530075c078401d70d0d0075c03ac023700fb008dc255c0237011b00c0c1cbc0303009b00c0c02740303017f00c0c03cc0303000700c0c27bc0303098b00c0c00540303021b00c0c0604033b01f500cec2514033b018b00cec0644096d018182b48060609fe018180c5806061352018184a68060602fa080680bfc0c9c02ff02b900bfc07d402ff018b04a24046e092e011b82158046e03ea011b80c58251201f7) (ReplayFast.packedGroup 2 0x8b83978022e0e36008b804f8022e028e008b851d8022e111e008b80648022e019a0a708026c3434009b02550026c094c009b01e10026c000c009b00130026c02c4009b00930026c02b4009b0aeb0026c2ab4009b07fb0026c011c009b00990026c2cfc009b004d0045c03ac011700910045c023c0117))))
def a13 : List (Nat × Nat) := [(9,0xe284001f80f9078038419a0c105f02b00e20600278104060020), (35,0x8003f81f80f907903841a80cd06082000fc07c038818009c04902080c005a020), (38,0x38a10007e03e41e00e1066830417c0ac03e01c40c004902080c005a020), (69,0xa083c010007d038812408a041016808003a019), (73,0x8003f81f80f907903c01c20d40668304102071030013809204101800b4040004), (90,0x2200fc067028812409003e01c409c04901800b404001f), (91,0x10007e03e41e40e106a03341820a2049024010007c038818009c04902080f806002d010007c032004), (92,0x1f20f207083501900c105f02b010807f024010407e02c), (110,0x8003f01f20f2072038419c0a2049024010007f03e01c40c804e02480d806002d014008003e018), (125,0xfc07903841be0d404901f009c01e), (141,0xfc07c83c81c20d4067030417c0a204902100f804e01d00d805c01e), (191,0x4001f80f907903841bc0cd060824812007c030013803c010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ad8398806b60f3e01ad804d806b6013a01ad8053806b6028e01ad80ae806b602ca01ad853e806b617f201ad8435806b6107601ad800b806b6003201ad80fd806b6032a01ad8648806b6047201ad860d806b60faa01ad848c806b6048601ad8430806b613a201ad84d9806b6105601ad8125806b60f3201ad83ce806b60f2601ad8548806b60fae01ad84af806b615d201ad8127806f20033028d000cc35140033034d000cc21740033084b06184005e0e620017808f8005e01220017804d8005e02ba001785fc8005e028e001780b18005e014e0017853e8005e014a001780518005e013a001785768005e0116001780c48005e02ea001780c88005e0402001783d18005e0412001780bb8005e01e60017867f8005e14020017800c8005e002e01ad8092806b602420b8880bbc0c0402ef01a90170405d606d60175842f805d6054201758425805d601e60c3080b9c1e7c02e7019700b9c323c02e70c9300b9c352c02e7007500b9c090402e7093d00b9c05d402e7017300bbc024402ef008f02a1405d615e601758416805d60e5a01758397805d6087e017585fd805d608a201758234805d6103e017580d6805d60256017580b1805d61046017580ef805d602ce017583d0805d6175a086e80b9c1cc402e7009b00b9c051c02e7016300b9c11a402e700a500b9c022c02e7018900b9c138402e705f100b9c06b404110163808f8058e158a0163806582a3a00b3011f002cc1e7c00b30783002cc1dc400b30775002cc1e0400b30ac9002cc1ff400b3005900b1c058c02e70abb00b9c062c02e707e900b9c1f4402e7017700b9c27a402e7034f00b9c09bc02e7036d00b9c00dc0355016383c28058e0f020163808f8058e0e62016380488058e02c60173804d805ce148a01738397805ce158e0173801b805ce036e0173812d805ce068e01738115805ce01e601738095805ce003608dc80b1c25fc02c7083100b1c20b402c7082900b1c209402c7082100b1c1de402c7011f00b1c027402c7014700b1c058c02e7025b00b9c31b402e700f300b9c005402e707d500b9c034413dd016383988058e023e016380ae8058e17f2016380538058e14fa016380a38058e013a0163810f8058e01160163812e8058e01e6016380038058e1402016384c58058e024a016380908058e00320163800b8222200b30781002cc1e0c00b30197002cc03ac00b30abb002cc266400b307e9002cc1f4400b30173002cc090400b303b5002cc023c00b100eb83bc803ae0e6200eb8048803ae00b200eb8082803ae021200eb85a7803ae105e00eb8415803ae104e00eb8411803ae103e00eb84ba803ae191a00eb8397803ae0116009a802cc065c00b3021d002cc1e1400b30781002cc03ac00b3072b002cc1cbc00b30ac7002cc00dc00b301b3002cc016402c7034700b1c092c02c7016300bac04ac142100eb808f803ae0e6200eb804d803ae028e00eb80ae803ae17f200eb841d803ae01d6017584ba805d6103e01758411805d6104e01758415805d6105e01758601805d618220175860d805d601960a048075c1cc401d7009b0075c059401d7015d0075c029401d7008b0075c062401d7096d0075c1fd401d7081f0075c06b401d708230075c077c01d708270075c1e8401d7082b0075c0d9401d7082f0075c31fc18050099802680266023e009986868026604aa009981298026603c200998001802660026009980588026601260099805780266155a009983f2802661072009985ae8026612320099841880266105a0099841480266104a0099841080266013200eb859f803ae01d6017580ba806fe033a01bf84ab806fe034201bf80fa806fe128a01bf80c5806fe032201bf8642806fe085a01bf825c806fe0e5e01aa80d0c095403430d0d00d0c094c034301e100d0c06740343095700d0c0ca40343056b00d0c12640343018b00d0c1cbc034301ab00d0c25140343094d00d0c1404034301ed00d0c07a40343080700d0c1e8c0343017d047e40676127a019d8495815aa02eb025300bac343402eb07e500bac2ab402eb025500bac078402eb00af00bac026402eb00eb00bac047c02eb073100bac02c402eb07fb00bac08a402eb015700bac07d402eb0a4100bac24f402eb094500bac064402eb093300bac05d4033b019d00d0c026c0343008d00d0c020c034301a100dfc06fc03ab01ab00eac11c403ab048300eac1f7c03ab07e100eac24fc184101bf8273806fe09de01bf83ef806fe0fc201bf849f830820357000700d5c03cc0357071b00d5c0054035709ef00d5c00ec0357013900d5c28ec0fa901a1818480686062a01a183ef806860fc201a1849f83082033b022900cec0274033b018100cec022c033b029500cec03cc19e1018181538060619ee01818079830c202eb073100bac1c8c02eb072f00bac2dbc02eb041700bac0a5402eb098500bac31c402eb00f300bac01ac11350157841c8055e16ba0157848c8055e023e015781948055e15da015782e58055e0dc6015786768055e01e60157845c8055e107a015786798055e00d60157809c8055e02ae01758500805d60faa017584aa805d611c2017580878235201d708390075c2d7401d707310075c1e0c01d707810075c2b2401d707fd0075c0fc401d70c030075c0dd401d7035b0075c09ec01d7082f0075c022c01d7072f0075c03cc01d700090075c20ac01d70d3d0075c2aec01d7018b0075c080c0fa10099841c8026616ba0099848c80266023e00998398802660f3e0099804c803ae191e00eb8649803ae1a9600eb803a803ae127a00eb8576803ae093200eb8565803ae0dc600eb82b5803ae117200eb8397803ae011a00eb841e803ae013600eb84aa803ae028e00eb8500803ae01960a04804cc065c013301f7004cc20e401330b5d004cc1cc401330781004cc2b24013307fd004cc0fc401330c03004cc0dd40133035b004cc2c540133082f004cc1cbc01330abb004cc20ac0133008b004cc026c01330d3d004cc01840133022d004cc05d4013301ab004cc1fac1371) (ReplayFast.packedGroup 3 0x12500dbc0484036f024300dbc330c036f09b300dbc2b2c036f079900dbc1e74036f01df00dbc256c036f09b100dbc06a4036f077b04d3406ce18f201b38192806ce05c201b384a7806ce103e01b3841d806ce185a01b38411806ce0f7a01b38413806ce048a01b38415806ce10c201b3848c806ce198601b3860d806ce182201b380b3806ce142201b38507806ce029a01b380a982d1200330af3000cc20b400330829000cc209400330821000cc2fec00330d45000cc12540033043d000cc207c0033083b000cc21ac00330823000cc00640367082700d9c04e40367082b00d9c306c036709190430406b6127a01ad8579806b6105a01ad8414806b6104a01ad8410806b6048201ad8048806b6023e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ad8120806b6127a01ad8579806b6105a01ad8414806b6104a01ad8410806b6035a01b78391806de0e5601b78396806de0e5e01b7800c806de03f601b780ca806de192201b7811c806de036601b780db806fe027201bf80a1806fe14fa01bf8638806fe10d601bf80ba806fe0f460be280dbc047c036f079f00dbc058c036f0a0100dbc1f54036f) (ReplayFast.packedGroup 0 0x1ad8048806b6023e01ad8398806b60f3e))))
def a14 : List (Nat × Nat) := [(11,0x5a808003c81e00e106703341820be05c024812008003f81f40e206402f013809204502080e006002d010007c032004), (12,0x1e40ce064028813009204801fc0fa0710320138092030016808003e018), (44,0x2000fe07e03e41e40f0070835019a0c105f024c10007f03e81c40c8054027012408a04101800b4040004), (76,0x38a10007e03e41e00e1066830417c0ac03f01c40c004902080c005a020), (117,0x2000fc07903c01c20d406082f817009c04c024c12208003f81f40e206402a012408a04101800b404001f), (171,0x7f03c819c0c8056028813c09204802000fc07d038819009c04901e00c005a020), (177,0x2e008003f81f40e2049022810405e02d), (185,0x4001fc0f907903c01c20d406683201820be056024812208404001fc0fa071030013809204502080c005a020), (186,0xb5011006702701240900388138092030016808003e01c), (187,0x67030416209002700b8050010), (192,0x2200fe051027012409003f01c4092030016808003e01c), (206,0xfe07903841be0d404901f809c01e), (208,0x38a10007f03e41c20ce066830412409004001f80e206c030013809204101800b404001e), (213,0x4001c40d804902280e006002d0100074032011), (214,0x4001f20f207803901c20df06a03341900c105f028812409004202000fe07d03881900a804e0248114082030016808003e004), (217,0x2000f907903901c20d8067030414409204802000fe07d03881900bc054028013809203e01b00c0050010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5983978016605f60059829f8016609ba005986508016601e60059800380166130a0059860b80166194e005980158240a009b00810026c197c009b064f0026c0eb4009b059b0026c2f4c009b01f50026c2904009b093d0026c2514009b04630026c352c009b018b0026c0644009b072f0026c0be4009b053d0026c136c009b00f30026c0244009b09850026c1ccc009b009b0026c027411e1001781298005e04aa001780578005e015a001780588005e0026001780018005e0f3e001780f08005e155a001783fd8005e0fca001786868005e0e62001780498005e009a0017808f8005e01320017802c8005e02e60017859f8005e002e013d80d6804f612ae013d809e805de0e4601778392805de0e5a01778397805de17f6017780bb806de03ea01b780ea806de128a01b780c5806de126601b7813f806de01e601e280bbc095402ef095700bbc047c02ef073100bbc094c02ef00af00bbc2ab402ef07fb00bbc1f9402ef0d0d00bbc109c02ef028d00bbc351402ef01b700bbc062c02ef014300bbc057c02ef094500bbc253402ef0c7100bbc259402ef01e900bbc07e402ef041100bbc326c08f9013d812a804f604a6013d8686804f60fca013d8556804f603c2013d83cf804f6015e013d80d6804f612ae013d808f804f60e62013d8058804f60ff6013d80bb804f603da013d80fa804f6128a013d80c5804f61266013d8534804f604fe013d8626804f6002a013d8079804f6037e013d809e807ce027201f380a1807ce11e201f384c1807ce18e201f3854582ea203db017700f6c095403db025300f6c343403db07e500f6c2ab403db01e100f6c1e7c03db00af00f6c06b403db095700f6c1cc403db07fb00f6c109c03db028d00f6c351403db018b00f6c002403db094d00f6c06dc03db080700f6c051c03db009b00f6c023c03db008500f6c11a403db047d00f6c2d4403db018504d4405de04a601778686805de0fca01778556805de04aa017780f0805de0f3e01778057805de035a01778398805de0ff6017780bb807b603ea01ed84a2807b6031601ed80c8807b6126601ed80f9807b601e601ed814b807b6011601ed804d807b6011e01ed8042807b203e70b4100f9c047c03e7073100f9c08d403e701e300f9c051c03e7013900f9c026c03e7008f00f9c021403e701ed00f9c06ac03e7000700f9c262c03e704a900f9c12b403e7021b00f9c1f84127501ed8156807b6055e01ed83ef807b60fc201ed849f8308203c7081f00f1c047c03c7016300f1c280403c7024700f1c049403c7012100f1c330c03c7083100f1c20b403c7082900f1c209403c7087500f1c21c403c707df049d405de04a601778686805de0fca01778556805de04aa017780f0805de0f3e01778057805de035a0177808f805de0e62017783fd805de03c6017784a2805de04720177811a805de036e017780a3805de02760177809c805de02860177804d805de14fa01778047805de010a017680f1c2bcc03c7082d00f1c20a403c7082500f1c208403c7018b00f1c064403c702b300f1c06ac17ed01778129805de04aa01778058805de129a0177811d805de1792017780f1805de02ee01ed8003807b6131601ed84f7807b613c201ed8007807b60e0a01ed843d828b203c7020900f1c077c03c707a100f1c0c3403c701ab0275406de023e01b780b1806de140201b78123806de024a01b78090806de198601b78565806de10c201b78415806de104e01b78411806de103e01b78577806de168201b780d4806de16a2093a80d6c047c035b024100d6c24f4035b092b00d6c2bcc035b0d4700d6c145c035b038300d6c159c035b02b300d6c2d04035b082d00d6c20ec035b000900d6c207c035b082900d6c149c035b082300d6c2094035b082700d6c2084035b082b00d6c21b4035b086100d6c2064035b091900d6c212c035b0c1b00d6c3044035b016700d6c04e4035b0b2900d6c33d4035b055300d6c150c035b07a100d6c06a4035b020900d6c202c035b04b300d6c109c035b072f00d54005e0006001781298005e1a1a001783f28005e155a0017812a8005e03c2001780098005e0162001780498005e009a0017804c8005e015a001780578005e00b2001780b98005e167e0017808f8005e0e62001783fd8005e035a001784ab8005e002e01b78391806de0e4a01b78397806de003201b780fa806de128a01b78499806de03aa01b780b1806de037e01b780db8078e01960a0480eac07d403ab014300eac057c03ab0a1300eac236c03ab021900eac08fc03ab09e300eac07e403ab080700eac078c03ab09d700eac267c03ab07c500eac1edc03ab01f300eac2d5c101101bf808f806fe02c601bf80db82802002f0255000bc094c002f0d0d000bc1f94002f07fb000bc2ab4002f01e1000bc02c4002f00ad000bc02bc002f01ad000bc255c002f0091000bc047c002f0731000bc026c002f0147000bc058c002f001700dfc0064037f01f500dfc2514037f093300dfc06dc037f0a0100dfc032c140901b78123806de024a01b78090806de18ce01b783ef806de184201b78400806de0f8601ee800bc3434002f0731000bc047c002f0091000bc026c002f015d000bc2fe4002f083b000bc094c002f0147000bc058c002f00a5000bc027c002f07e5000bc1fec002f0aad000bc0954002f01e1000bc02c4002f00ad000bc02bc002f01ad000bc022c002f0189000bc005c036f01f500dbc2514036f019100dbc24cc036f0c8d00dbc207c036f082300dbc209c036f082b00dbc20bc036f01b700dfc03cc037f029d00dfc0a64037f07df00dfc1f84127501b783ea806de183601b78067806de01a201b78419806de131a01b7860f806de11b601b7811f8278a002f0091000bc1cc4002f009b000bc022c002f011f000bc0574002f0bf9000bc20ec002f00a7000bc29f4002f0147000bc0274002f079f000bc2bcc002f0aed000bc20b4002f0829000bc2094002f0821000bc21ac002f001700dbc05d4036f0ad100dbc0644036f0c1b00dbc08e41289) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1738430805ce05e201738672805ce1232017386088308a027b0165009ec2bc4027b0823009ec209c027b082b009ec352c027b0075009ec0904027b093d009ec187c027b0861009ec3394027b012b009ec2eb4027b0919009ec18dc027b0099009ec325409a900cd839a8033615e200cd841180336104e00cd841580336105e00cd8564803360ffa00cd81af80336075600cd81a280336074600cd860180336107600cd839780336013200cd804d80336012200cd804780336157600cd81cb8033603160b7a804cc027c01330147004cc306c013300c9004cc033414e100598328801660b3a005981d78016603ea0059852080166127a0059866e80166128a00598232801661a96005980c5801660322) (ReplayFast.packedGroup 2 0x1ad810d806b6003601ad84c2806b6189601ad83f0806b6184201ad80f8806b6121201ad83db806b6127e01ad80f28265a02ef02f700bbc31e402ef029b00bbc20ec02ef087300bbc026402ef082500bbc246402ef082900bbc20c4105901738578805ce104601738413805ce1056))))
def a15 : List (Nat × Nat) := [(11,0x1c508003f01f20f007083341820be05601c40c004902080c005a020), (38,0x10007f03f01f20f2070835019a0c105602100f8071030013809204101800b0040004), (44,0x8003f81f20f2070835019a0c105601f80e2060027012408203c01800b0040004), (76,0x75638185040fe07d038819009204502080c003a019), (102,0x7f03e41e40e1066830415809304001fc0fa071032013809204502080c0058020), (158,0x28210007f03e41e40f0070835019a0c806082f8158092048821010007f03e81c40c8060027012408a04101f00c0058019), (185,0xbf05c01e40ce056024010007f03e81c40c804e02480f806002c), (187,0x2820f2056028813809204801fc0fa071032012408a04101800b0032010), (214,0x1e40e406f034019e0cd05f02c01580a2049021009c02c00f804401e004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250034c208400d30aad0034c1fec00d3024d0034c1cbc00d301770034c024400d3009b0034c028400d3009f0034c029c00d300a90034c051c00d3015d0034c29f400d301b70034c06d400d301f50034c24f400d309450034c352c00d301910034c24cc00d30b3f0034c21ac00d301bf0034c01a401eb0721007ac1d5c01eb0a13007ac2b1401eb02ff007ac005409bd00698398801a6023e006985fc801a601220069807a801a6053e0069842f801a606ce0069826f801a6109600698095801a600360069847c801a6144200698562801a612b200698034807560ebe08b280dfc1f7c037f07e100dfc3084037f080100dfc1f0c03dd00f58398803d6023e00f585fc803d6012200f58397803d60e3600f58026803d60e6e00f5807a806fe037e01d5851480756002a01d5852380756154201d5838c80756007a01d5811f8075610f201d584f18075604760a8280dfc047c037f088f00dfc2804037f075900dfc0484110901b58398806d6023e01b58397806d6012201b5804d806d6014e01b580db806d602ba01b585fc806d6107601b5853e806d602ca01b580a3806d6014601b58571806d615e601b58430806d607a201b582d6806d6107e01b5848c806d6104e01b58411806d6103e01b58434806d6103201b58425806d6036a01bf86a5806fe18e601bf84c2806fe037a01bf8278806fe032201bf84a2806fe047201bf8447806fe140201bf83ab83042037b022900dec0134037b0cb70587406d615c601b58430806d6123201b58048806d6048201b5863f806d2036f071f00dbc1bfc142501b58350806d60f4201b58120806d607a201b58425806d6045201b580da806de18e601b785dd806de130a01b78345806de141601b783c6806de044e01b780e0806de037a01b783d8806de0f920a5880dac2bcc036b083f00dac209c036b0ae300dac2184036b022900dac01d4036b0c9500dac2b94036b04f100dac250c036b004d0587405de0e5e01778398805de046e017785fe805de04aa01778129805de03c201778556805de0ff6017783f2805de1a1a0177841c805de0b7a017785b3805de0d86017785ae805de03ea0177849e805de1a96017784a2805de063e017780c8805de12660177827c805de0e36017780bb806d6013601b58523806d6013e01b580ae806d6007a01b58020806d6009a01b58604806d615aa01b58017827da02ef06c300bbc16f402ef008d00bbc020c02ef067300bbc1aa402ef07df00bbc1f8402ef093f0610404f60e62013d841b804f60da6013d8360804f60b72013d85e0804f607be013d85ae804f60122013d80fa804f61482013d849e804f61032013d8419804f6091a013d86a5804f6128a013d8425804f60e5e013d818e804f60322013d804d804f609ee013d8050804f6013e013d838d804f6002a013d8523804f61542013d801e804f6047e013d839e804f61812013d860f8278a01f30731007cc22e401f30bb7007cc074c01f30237007cc1e0c01f3021f007cc1e0401f30ac9007cc0f8c01f307fd007cc0da401f303dd007cc0f8401f3034b007cc0f4c01f30c03007cc047c01f30059007cc03cc01f30abb007cc062c01f3020303e8403ce0e5e00f38048803ce013600f38050803ce02ba00f380b2803ce009a00f3853d803ce18fe00f384be803ce177200f38084803ce0dfe0c18802cc298c00b307a103ff401360eda004d807c8236a002f0013000bc000c002f0255000bc094c002f01e1000bc2ab4002f0d0d000bc02c4002f00af000bc005c009b00810026c013400b30735002cc016401e700cd0079c04f401e701770079c2cfc01e700f3009dc04ec036b01f500dac2904036b093d00dac2514036b018b020e404ee0a6a013b822e804ee125609568079c343401e702550079c094c01e701e10079c05dc01e700af0079c02c401e7072f0079c067c01e701f50079c24f401e709450079c062c01e701910079c0aac01e7053b0079c2d0401e701af0079c12ac01e700f3009dc001c0277083b009dc21cc0277071b009dc209402770829009dc20b402770831009dc246402770c11009dc306c02770bcb009dc04ec036b09fd00dac27bc036b0a3700dac1c24036b070504814067e0e5e019f80bb8067e15e2019f84118067e104e019f84158067e0a6a019f84308067e05e2019f84958067e0316019f848c8067e196a019f80798067e000e019f84a68067e128a019f860d8067e0476019f84038067e03d2019f809d8067e1726019f85388067e0442019f859a8135202ef0c8f00bbc352c02ef093d029a404f604a6013d8686804f60006013d8009804f604aa013d8057804f6002e013d8040804f6155a013d80f0804f60162013d8026804f60e6a013d802c804f6019a013d857d804f6015a013d83fd804f6027a017780bb8067e167e019f80cf806d603ea01b58520806d6127a01b58142806d608c201b58218806d6068601b585fd806d6128a01b58079806d6107601b58435806d610e601b580c8806d6126601b5842e806d6104a01b58636806d6035a01b58425806d6105201b58478806d6105a01b5809c806d6106201b5860d82462033f009100cfc2bc4033f082300cfc209c033f082b00cfc1e7c033f086100cfc1174033f03a100cfc0bc4033f064d00cfc1634033f091900cfc32d4033f0cb700cfc07ec033f019500cfc03cc033f0c1100cfc306c033f014700cfc059c033f015f00cfc2a9c033f0c7f00cfc2844033f08e300cfc179c033f063700cfc092c033f062f00cfc1e84033f078d00cfc2744033f01b500cfc067c03bd017783cf805de1926017786a5805de127a045c809ec3434027b0255009ec094c027b01e1009ec000c027b0013009ec02c4027b0017009ec2ab4027b004d009ec1cd4027b0059009ec0244027b00af009ec0204027b00cd009ec1fec027b07e5009ec1cbc027b009b009ec0274027b0147009ec0594027b013d00bbc2cfc02ef017300bbc07d402ef093d00bbc251402ef019100bbc24cc02ef017700dbc001c036f01ad00dbc03cc13f9) (ReplayFast.packedGroup 3 0x88f00dac2804036b07570608402ce0fca00b3818b802ce130a00b38571802ce10c200b3865a802ce123200b38048802ce023e00b38114802ce0e6200b3812a802ce04a600b380f0802ce013600b38553802ce0e4600b38300802ce02ee00b38095802ce182200b38335802ce0eae00b38059806d6035201b58447806d6041201b5809f806d6161e04f080bbc261402ef0a0100bbc23ec02ef013f00bbc04e402ef000f00bbc283402ef098b00bbc1c04120500f58361803d61482048e8034c094c00d30d0d0034c1f9400d302550034c078400d300030034c004c00d300170034c08dc00d30bfd0034c22e400d30bb70034c074c00d300f90034c04f400d3011f0034c1cc400d30af50034c20a400d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb38571802ce0f3e00b38686802ce04aa00b38129802ce15e600b38430802ce0b5600b381e8802ce0b5a00b38242802ce107e00b3848c802ce196a00b380ca802ce12ae00b38649802ce192200b38413802ce048200b3811c802ce104600b3840f802ce10d200b3840c802ce109600b380da802ce028e00b380a1802ce036e00b280dac047c036b) (ReplayFast.packedGroup 0 0x2ce023e00b38398802ce0fca))))
def a16 : List (Nat × Nat) := [(11,0xe284001f80f9078038419a0c105f02b00e20600248104060020), (38,0x5f010007d036015407801d), (44,0x7f03f01820be049813009003a), (52,0x38a10007e03e41e00e1066830417c0ac0388180082030016808003e019), (89,0xe284001f20f0070833819a0c105f02b012408003f81f40e20600270120082030016808003e018), (121,0x38183c810007f03e81c80e206c026012008a04101e00ec06002000f8074032012), (122,0x10007f03c81c20d4066832018209203f0138090018), (124,0x1abc1fc0fc07c83c81c20cd064030417c093038813809004502080c005a020), (157,0x4001f20f2070835019a0c506082b012406002700b003c018), (158,0x1abc2000fe07e03e41e40e106a03341900c104902000f8060027012008a04101800b404001f), (187,0x15501e00ac04802000e206e03601780a003e01e00c005a024010007c022004), (207,0x8003e41e40e106a033819a0c506082b012407f03e81c40c80600270124082030016008003c019), (218,0x75638185c01e008003f81f40e2050022810406002d), (219,0x4b00d804501e00c005a005), (222,0x35895502f811e06a02000fe07d03600f807802000f807401c004), (223,0xf207203781a00cf06682f81600af051024810804e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1781a58005e1246001783978005e0136001780538005e02ba0017800b801a61576006980e8801a6038e006981d9801a60792006980aa8229a002f07e5000bc2b24002f0369000bc047c002f0233000bc0d2c002f072f000bc026c002f015d000bc0134002f0165000bc051c002f0237000bc2ff4002f0c03000bc0e34002f03dd000bc0f8c002f021f000bc076c002f0255000bc094c002f00f3000bc298c002f01c5000bc070c002f03b3000bc0f04002f012b000bc2b14002f0d5d000bc1d5c002f023b000bc238c002f024104a64001600060005801a800160ffa000580098001603b600058119800161a1a0005812a8001604a6000580578001601720005839880016000a0017855d8005e03a2001780e38005e039a001785638005e0136001780a38005e002e006981ad801a606b2006980b180d1a002f0731000bc00d4002f07fd000bc2b1c002f009b000bc0574002f0253000bc0954002f00af000bc02c4002f0ac9000bc0784002f0d0d000bc005c00d300690066c07d4019b02030066c2a1c019b07ef0066c08fc019b021b0066c0334027b011f009ec022c027b09cf009ec0dd4027b015501b2403360e6200cd801a803360ffa00cd856380336013600cd805480336043e00cd802380336080e00cd81ca80336077600cd81e380336025608fe805cc00d4017307fd005cc2b24017303af005cc0d7c017303ad005cc0d14017300cd005cc1ccc0173071b005cc1cbc017300ed005cc04a40173009b005cc027c01730147005cc28ec1405000581148001604aa000581298001603c2000580568001615d6000580578001600060005801a800160ffa000580098001603b600058119800160ff600058686800160e6200058002802e60172013d81ad804f606b2013d81aa804f612ea013d808f804f61076013d840f804f61046013d8413804f61056013d8417804f61806013d8608804f601f2013d80a3804f602be013d804d804f60e4a013d8563804f60386013d84b280d2201f308bd007cc032c140900b98398802e6006a00b98564802e6046600b98397802e6013600b98053802e6028e00b980ae802e602ca00b9805c803e6011600f984b6803e606ea00f9840f803e602c600f98411803e606c200f98413803e6038a00f980e5803e6105600f981b2803e606c600f98417803e602aa00f985a1803e611b20970805cc08cc01730731005cc00d40173072f005cc026c0173009f005cc028401730ac9005cc1e9c017307a5005cc20dc01730047005cc0dcc01730b5d005cc1c6c01730c03005cc28dc0173082f005cc00b40173002f005cc20ac017303c7005cc218c01730827005cc072c01730853005cc258c01730105005cc28bc0173012b0525401a607de0069804580db2000b097f0002c20c4000b082d0002c20a4000b08250002c2084000b00350002c1ff4000b0ac90002c1e9c000b07a50002c1de4000b07e50002c3434000b02550002c094c000b02570002c26fc000b00170002c0d6c000b03590002c06ec000b01290002c001400d30c810034c08fc00d301f705434005e0e62001783978005e01360017804f8005e028e025e8009c000c002702550009c094c002701e10009c2ab4002707fb0009c1f94002702370009c343400270013000bc005c00d30af50034c2ff400d308290034c22e400d308250034c2edc00d301d30034c01a40173039f005cc18f401730645005cc162c01730589005cc0e7401730647005cc21cc017301f5005cc29040173093d005cc1cd4017300b9007cc2fb401f30869007cc251401f30d4b007cc1cbc01f30819007cc062c01f30191007cc24cc01f302ef007cc026c01f3084b007cc14cc01f304d3007cc06fc01f300a1007cc027401f3009f007cc1c6c01f3061d007cc006c01f300b3007cc302401f309fb007cc27dc01f306ff007cc00ac120500b3801e82c4a00d302370034c005c00d30bfd0034c004c00d300030034c095400d302530034c078400d307e50034c343400d300f90034c01a4016700b3009ec1cbc01eb00f5009ec07d4027b0a41009ec24f4027b0945009ec062c084900f582ad803d6090a00f584958255a01670d0d0059c1f94016702550059c094c016701e10059c08dc01670bfd0059c03e4016700f50059c047c016700b3009ec1cc4027b08b9009ec2edc027b01d3009ec2bd4027b0829009ec2094027b0821009ec2ab4027b07fb009ec04f402b701f500adc24f402b7094500adc352c02b7018b00adc064402b7093300adc2cfc02b70c8500adc312402b7055f00adc2d0402b704b100adc06fc02b7083b00adc207c02b7054100adc208c02b7012b00adc023c02b7082700adc026c02b70bff00adc029c02b700a900adc051c02b7091900adc06dc02b70c7100adc333402b70b8705c6404f60e62013d83f2804f615c6013d812a804f604a6013d80f0804f6155a013d8686804f60ab6013d8430804f60b5a013d8495804f60316013d848c804f6196a013d84a2804f6129a013d811c804f6100e013d80da804f6028e013d804d804f6011e013d8042804f60cd6013d8350804f616a2013d80c2826a201eb06c1007ac158401eb00fb007ac07d401eb018b04a2402ce0d8600b382b1802ce033a00b380fa802ce031609448034c094c00d30d0d0034c1f9400d300030034c004c00d300170034c08dc00d30bfd0034c03e400d307310034c22e400d30bb70034c074c00d30af50034c20a400d308250034c208400d302550034c078400d30aad0034c1fec00d3013d0034c047c00d300690059c03d4016700b300adc07d402b70a4100adc24f402b7094500adc244c02b7043b00adc122c02b7043900adc352c02b7019100adc24cc02b7086900adc2fbc02b7083b00adc320402b7040f00adc06fc02b7081f00adc005402b7046700adc208c02b7012b00adc006c02b7082700adc2ffc02b7006d00adc1bf402b701b700adc01ac13f5006d848c801b60122006d8398801b600da015b85098056e0e46015b8390809f200db006d00adc056c0379) (ReplayFast.packedGroup 3 0x5785748015e025a005780328015e00b6005784ff8015e06720057854a8015e00ee0057864e8015e005608168016c094c005b02550016c02c4005b0aad0016c225c005b02290016c1cbc005b002d002bc23bc00af0057005cc015401730a37005cc310401730221005cc341c0671006980b6801a602d600698204801a60bc200698379801a6045200698119801a6002e00698664801a6025a0069803e801a60d3e006980e1801a615d200698032801a611d60069803b827fa002f0827000bc08a4002f0225000bc08cc002f01c5000bc072c002f0ae9000bc23dc15cd0005800980016046600058001800160fca00058686800161592000583fe80016006a000580028005e07c6001781f08005e073e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d80ec800b60466002d8556800b61a1a002d858c800b602d6002d80b6800b603a6002d8049800b60bc2002d8204800b6176e002d812b800b601da002d8458800b61172002d8417800b61056002d8413800b61046002d840f800b610d2002d840c800b61096002d844b800b600d2002d8285800b6005a0057834f8015e0396005780e18015e1992) (ReplayFast.packedGroup 0 0x2d812a800b604a6002d80f0800b6015a002d8575800b6015e002d8058800b603ae))))
def a17 : List (Nat × Nat) := [(2,0x7142000fc07c83c01c20cd06082b01260710300104060020), (9,0x7142000fc07c83c01c20cd06082f81580710300104060020), (11,0xcb80c105f82bc0bc049010007c03a019), (22,0x1c508003f81f80f9078038419a0c105f82481020710300124082030016808003e019), (54,0x1d58d6255406a02000fe07d03701b008203001780b404001f00e8038018004), (89,0x8e00f004001f00e805002200b), (122,0x4001f20f2070835019a0c80628304124060027012003c018), (124,0x3ab1c0c2e00e404001c40dc06c024811406002d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8250049c208401270c850049c334c012701930049c04e41701007b8647801ee1926042a802bc129400af0577002bc24ac12ad004783988011e04a60047812a8011e015e004786868011e03b60047805b8011e0466004783cf8011e03c2004783fd8011e00ae00478023801ee0b92007b824b801ee1926007b805a801ee013a007b804d801ee148a007b83968037200af0229002bc094c00af0255002bc02bc00af00ad002bc02c400af0d0d002bc076c00af00b7002bc076400af0233002bc1e7c00af0aad002bc015c00f70129003dc042c00f70093003dc324c00f7010f003dc01ec0829009380768024e106e009385ae8024e1232009384188024e105a009384148024e104a009384108024e04a60093812a8024e015e009380588024e155a0093859f8024e02e20093863c8024e04ea0093816a8024e103e009384358024e10460093840d8024e104e009384268024e10560093844b8024e11ea009384178024e01b2009380a58030200f7010b003dc04a400f70229003dc20dc00f70b5d003dc246400f70831003dc20b400f70829003dc1cc400f70233003dc112400f704a1003dc2e6400f70357003dc111c00f7007b0049c207c012701c50049c072c012708770049c120401270a450049c00fc149d005783fd8015e04a60057812a8015e015e0057857f8015e0f3e005786868015e199e005782528015e19260057819c8015e02e2005780938015e0246004e8018c00b4006307fb0018c094c006302550018c02bc00630aff0018c02c4006300050018c004c006302330018c000c0063079f0018c078400630d0d0018c074c006300930018c0174006309570018c324c0063092b0018c04dc006300bf0018c05c4006301270018c048c009d002d8398800b604a6002d812a800b6015e002d8056800b61a1a002d8009800b603b6002d8002800b6016e002d80eb800b603b2002d8119800b60006002d80f0800b6046e002d8397800b6005a0031804d800c6013e00318053800c6028e003180ae800c600620057808f8015e01160057853e8015e00b60057802b80466014a011980b180466019a0119810080466027a011984a28046613760119849580466100e011980878046602b601188066c2bcc019b082d0066c20a4019b08250066c2084019b04bf0066c2fdc019b01d102704029604aa00a581298029603c200a5868680296033a00a586a58068200af0253002bc08dc00af0255002bc02b400af00af002bc1cc400af0003002bc004c00af0005002bc00b400af0233002bc1cbc00af009b002bc027c00af0147002bc057400af0031002bc022c00af00a7002bc047c00af0a7d002bc016c00af00a5002bc062400af009d002bc343400af01db002bc02dc00af01d7002bc076400af0aad002bc1f9400af0229002bc015c019b01630066c033402d7020100b5c043c02d7013d00b5c26ec02d7080700b5c056c02d7011904a24056e038a015b80e18056e1636015b85658056e0cc2015b811082e42027b072f009ec0954027b0253009ec08e4027b01e9009ec223c027b09df009ec088414750119811d8046603f2011984038046618f6011983d9804660432011984f580466142601198110804660e52011985c98046612ca030c8087c0804021f01f70087c352c021f0c950087c29cc021f07b30087c29fc111500cd857980336105a00cd841480336104a00cd841080336097e00cd82668033609c200cd84358033602ea00cd80fb803360fc60a42802bc02dc00af05cd002bc055c00af0501002bc07dc00af0d4b002bc325400af0201002bc29cc00af07b3002bc29fc111500318119800c60e6200318397800c601360031804f800c604a60031812a800c6015e00318056800c6016200318686800c603b60031805b800c603ae003180ec800c603c200318556800c60ff60031841b800c600ae003185ae800c6106600318066800c600d20031807d800c60ad2003186a5800c6129a003180bf800c6039a0031811d800c603f200318003800c60d2a00318432800c6006209e08066c20dc019b02330066c1cc4019b072f0066c026c019b01470066c027c019b009d0066c075c019b00ed0066c0334021f01290087c280c021f0a010087c033c021f010f008cc034402330a3b008cc0464027b0a71009ec0884027b0b9d009ec20bc027b082b009ec209c027b0823009ec207c027b00f3009ec341c027b0b3f009ec063418f100f3826382e5a019b05770066c323c019b01d10066c0ce4019b0d010342400b604aa002d8129800b603c2002d8056800b615d6002d8058800b61a1a002d80ed800b6016e002d80b5800b602da002d8049800b6005a00cd82bb80336191e00cd80e880336026e00cd80e480336025a0cc8805bc07d4016f0cbd05d74016e023e005b85fc8016e01da005b868e8016e1402005b80678016e021e005b80688016e0246005b84438016e131a005b846d8016e144a005b83a48288a00af072f002bc1cc400af009b002bc029400af0189002bc059400af0147002bc028c00af009f002bc2bac00af079f002bc20dc00af0b5d002bc015c00b7005b005bc01a4016f08b9005bc2d7c016f0ad1005bc2154016f083d005bc1f4c016f00b70066c07dc019b0d4b0066c24f4019b060d0066c290c019b021b0066c282c019b02270066c02e4019b0a6f027f402e60e3600b9851b802e6005e00b9802082b5200d302370034c2c7c00d30aed0034c24f41289005b80768016e0252005b85ac8016e0216005b85088016e1406005b85008016e107a005b81258016e0eb6005b81218016e019e005b80688016e0232005b84e88016e13c2005b848d8016e03f2005b80178016e0dea0862802bc1cc400af072f002bc026c00af00a3002bc08a400af0aeb002bc333c00af05e1002bc102400af0047002bc178c00af0bb7002bc22c400af08b9002bc20bc00af082b002bc209c00af0823002bc207c00af0869002bc206400af084b002bc225c00af0941002bc283400af0a0b002bc2c2c00af002b002bc010c1205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4786498011e1a96004782258011e17f6004781208011e16de0047840f8011e112e004784118011e104e004784158011e105e004785fa8011e184a0047847a8011e029600d88014c00c40053002d0014c3434005300130014c076c005300050014c02dc005300030014c0954005302530014c0784005300470014c00a400f700fb003dc255c092d00298001800a61a1a002983cf800a6000a00298016800a6002600298018800a6008e0029803d800a6167e0029812a800a604a6002980f0800a600ae00298057800a6046600298094800a6012600298495800a603a2002984ab800a6005202928049c03b40127079f0049c01ec012708370049c2d74012709190049c20c40127082d0049c20a40127) (ReplayFast.packedGroup 2 0xf70b3f003dc20e400f70b5d003dc246400f70831003dc20b400f70829003dc209400f70821003dc03b400f70731003dc094c00f70255003dc02c400f70233003dc320400f70b6f003dc05c400f70205003dc04b400f70a45003dc11c400f701cb023c4011e1072004780768011e0f3e))))
def a18 : List (Nat × Nat) := [(20,0x1c508003f01f20f007083341820ac03e01c40c004902080c005a020), (22,0x1c508003f01f20f007083341820ac038818009204101800b4040019), (24,0x1c508003f01f20f007083341820ac04081c40c004902080c005a020), (35,0x2000fe07c83c81c20ce066830412409104202000fc07d03881900c004f024811407c030010007c030004), (43,0x8003f81f80f907903841a80cd062830412407e03e018003c018), (45,0xbe05c023008003e81c40c806002a013c09804902280f006002d0110080038019), (52,0x1ab82000f907903841a80cd05002480c004e), (61,0x38a10007f03f01f20e1066830417e0ac04c024812008003f01c40c005e0278124082030016808003e018), (82,0x1c508003f81f20e1067033418209204001f80e206c030013809204101800b404001e), (91,0x10007c83c81c20cf0668280124060), (92,0x1c08d5e11802a012407002000f8074036019), (102,0x67030417e09c02700b803c01c), (121,0xba00fc04e02480f801c), (135,0x10007c83c81c20cd06082c014009e04e8248122060)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31804f800c6028e003180b2800c6005e003180cf81942005f082f0017c03b4005f0c250017c20e4005f01290017c3394005f0c8b0017c303c005f0a030017c2b54005f0b370017c033c005f00d10017c2844005f074504f0400b615e2002d8411800b6104e002d8415800b6105e002d841b800b60cbe002d8327800b60b36002d85e9800b60a7a002d85ae800b617ea002d8647800b6166e00ba8014c1cbc00530af10014c208c005308270014c20ac005300810014c02dc005302290014c00a4005b07350016c026c005b009f0016c051c005b01650016c00b4005f06510017c2184005f01730017c3394005f09190017c043c005f0099026a400b6105e002d8076800b6184a002d841c800b60252002d8672800b61916002d8501800b6181e002d856a800b6019e002d8068800b6005e09e08014c08a400530af10014c208c005308270014c20ac0053082f0014c02dc005308370014c197c0053064f0014c166c00530bd30014c2d74005301290014c042c005300ed0014c225c005308f50014c02ec005300d90014c043c005300e30014c0394005304db0014c02e41415001981298006604aa0019805780066016200198686800660026001980ed80066000a0019805b8006603ae00198119800660006001983cf8006603c2001983f2800660e62001980168006600620019801480066023e0019800c801ee00f6009380528024e012600c1859f8030601aa00c180fd8030612ae00c186488030617c600c1849580306047200c1825980306056600c1806080376002a00dd80a380376028600dd8509803760e46009a806ac2bcc01ab082d006ac20a401ab0825006ac208401ab0233006ac10f401ab028d006ac351401ab0427006ac0d3401ab086b006ac074401ab01c7006ac217401ab0469006ac11f401ab084b006ac04ac01ab0b8704604024e15e6009384168024e1052009384128024e1042009386478024e19260093828c8318a00f7011f003dc1cc400f70d0d003dc076c00f700b7003dc075c00f701d9003dc08cc00f7079f003dc095400f70253003dc078400f700ed003dc01ec012701290049c2804012701470049c059c012701430049c057c0127009b0049c1c8c012707250049c1cac01270a1b0049c259401270a250049c08bc0127024f0049c024c01ab0b3f006ac02f401ab01fb006ac255c01ab0be3006ac090401ab092b006ac284401ab024b006ac274c01ab079d006ac1e4c01ab095f006ac06e401ab02af006ac31c4095d00bd8395802f6046600bd805e8035603a200d580e380356039a0d22805ec108c017b01c302104024e0f3e009386478024e1926009382118024e03860420803dc03b400f70253003dc095400f700af003dc1e7c00f701e1003dc011400f70b3f003dc01ec012701fb0049c255c01270be30049c024c017b092b005ec12e4017b0139005ec0aec017b0cab005ec00541745007b841c801ee16ba007b848c801ee1062007b8416801ee1052007b8412801ee1042007b8119801ee18c6007b8640801ee03a2007b80e3801ee08e2007b86518120a008b0c8f0022c324c08590019801480066023e0019801880066005a001983988006604a60019812a80066015e00198056800661a1a001980098006603b60019800280066016e001980eb80066046600198001800660f3e001983fd800660fca0019811480066008a0019857980066105a0019841480066104a001984108006600f60019805e80066167e0019800c8035603f600d584ab80356192200d585f180356048200d5811c80356018200d580a380356027200d580a180356013600d5852280356154e00d5853e803560e4600d580d98035610d600d58638805d20183011f0060c076c0183079f0060c28040183088f0060c058c018301250060c0484018302430060c330c018309d10060c26cc01830acb0060c1eac0183079d0060c072c0183095b0060c26c40183077b052b402f6023e00bd8398802f603b600bd805b802f6046600bd83cf802f6192600bd86a5802f6122600bd824a802f6087a00bd821f802f6048200bd8434802f6107600bd840f802f6104600bd8413802f6105600bd8430802f6123200bd8608802f601f200bd80a3802f602ce00bd804d802f6119200bd8690802f60386047c803dc126400f705cd003dc324c02ad0045808f801160e62004581298011604aa0045805780116015a00458058801161a1a004580ed80116016e0045811980116046e0045807680116008a007b8094801ee0216007b865d801ee1402007b80a3801ee027e007b80b3801ee0286007b80a2801ee0296007b804d801ee1326007b8645801ee1526007b853e801ee0522007b8391801ee1436007b8509801ee0e16007b8533801ee01aa007b8441801ee138e007b805e8037a008b02550022c094c008b01e10022c02b4008b0aeb0022c02bc008b00b10022c3434008b01db0022c02dc008b02330022c2ab4008b08390022c2d74008b09190022c20c4008b082d0022c20a4008b08250022c2084008b00470022c2cfc008b0045003dc255c00f70c81003dc128c00f7007b0060c05c40183083d0060c22c4018301270060c048c123500458129801161a1a00458556801160466004580ed80116016e0045812a8011601620045805780116008e0045859f801161072004585ae8011612320045841880116105a0045841480116104a0045841080116023e004583988011603ae004580ec801160f3e004581208011600f6004580fd8011617c60045804980116028e0045809f801160272004580a18011602be0045804d8011614fa00458391801160e4a004584358011611b60045840d801160302004585098011618e20045813c80116008a00c1842680306112e0a0a8049c20e4012700ed0049c047c0127079f0049c309401270a010049c34740127082f0049c048c012702430049c04540127082b0049c337c012709d10049c26cc012708270049c072c012707ab0049c29740127079b0049c208c012707c10049c268c15dd) (ReplayFast.packedGroup 3 0x478023801ee0252007b803d8024e167e0100803dc08cc00f701db003dc02dc00f70047003dc04a400f700ed003dc1cd400f7079f003dc324c00f70d4b003dc10cc00f70199003dc073c00f701cb003dc051c00f70d2b004d4011e15e2004784118011e104e004784158011e105e0047841c8011e0b3a00478023801ee17ea00fe8018c2bc4006308230018c209c0063082b0018c20bc006308370018c197c0063064f0018c166c00630bd30018c118c00630bf50018c042c00630c93005d400a615e200298411800a6104e00298415800a6010200298129800a604aa00298057800a6015a00298058800a61a1a0029805b800a603c200298556800a60e5e00298014800c6005a0031839a800c60136))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x82b0018c0204006301db0018c02dc006302330018c1e7c006300310023c011c00f7045d003dc194400f703a1003dc193400f7058d003dc218400f70c91003dc20ec00f70919003dc32dc00f70239003dc304400f70c1b003dc059c00f708c9003dc238c00f70637003dc070c0c5d004783cf8011e03b60047805b8011e0102004780188011e0466) (ReplayFast.packedGroup 0 0x18c2bc4006308230018c209c0063))))
def a19 : List (Nat × Nat) := [(12,0xe284001f80f9078038419a0c105601c40c004902080c005a020), (20,0x1c508003f81f80f907083341820b00560280124071030012408203e01800b0040019), (22,0x8003f81f80f9079038419c0cd056024810808003e01c40c806002a012408a030016008003c004), (23,0x1a1c2fc17008c03f81e40ce04001f40e206402a013c09204501f00c0040019), (24,0x10007f03f01f20f207083341820bf056024810807103201800a8049022810406002c010007c030004), (34,0x10007f03e41e40e106682e012409103f018003c018), (94,0xfc070830417e09804802000e2050027810407403901800b403c018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd822d800361046000d841d800360252000d80858003610d2000d8649800361922000d85f180036104e000d840c80036122a000d8177800360472000d85ff800361096000d861a80036003a000d848c800360c6a000d861c80036038a000d85d18003613fa000d830e80036118e000d8006800c618fa0031865782372005b0d0d0016c08dc005b0bfd0016c22e4005b0bb70016c074c005b07e50016c2b8c005b01db0016c02dc005b01d70016c08cc005b079f0016c094c005b07310016c00b40063011f0018c00c4008b04850022c2184008b06c30022c16b4008b0c930022c3244008b0be30022c2464008b0cb50022c0c5c008b02390022c13c4008b01b50022c0054008b01470022c050c008b0a130022c1c8c01350031808f800c60e62003180eb800c603b600318119800c60f3e0031812a800c604a6003180f0800c60fca00318686800c60062004580948011602160045802380116041e004580a380116027e004580b38011602860045804d80116008a004b84648012e1422004b85078012e0e46004b80fd8012e12ae004b81258012e049e004b850d8012e13a6004b81178012e0f3a004b83c98012e12be004b84ad8012e0372004b81118012e16b6030a8023c047c008f07310023c08a4008f01db0023c0764008f02330023c1e7c008f02550023c094c008f01e10023c2ab4008f07e50023c08dc008f0d0d0023c324c008f010f0023c10ec008f040f0023c2fec008f0bef0023c207c008f08230023c209c008f0bff0023c0114008f00a30023c029c008f015d0023c06dc008f089700de40116023e004583988011604660045804d80116148a004583928011608e600458524801160386047a8018c1cc4006305bd0018c123c00630c930018c324400630be30018c0c7c006302390018c13e40063001d0018c0054006309f90018c02740063006b0018c026c006307230638400b60e62002d80eb800b603b6002d83cf800b60da6002d8360800b60b72002d8246800b61926002d8648800b617c6002d818e800b60472002d827b800b6003a002d800a800b613f2002d861d800b6013a002d8353800b6148a002d80e181a3a00530d0d0014c000c005302370014c006400530bfd0014c22e400530bb70014c074c005300130014c076c005300050014c02dc005302330014c0954005302530014c078400530aad0014c1f940053072f0014c00a4005b0af10016c18f4005b06450016c190c005b06470016c208c005b07350016c20ec005b08270016c026c005b0bff0016c028c005b01470016c0594005b09190016c00b4006305330018c323c006301d10018c071c006301cd0018c08440063061d0018c18d40063062d0018c25bc195d002d8114800b60216002d8549800b60c6a002d80e2800b60386002d830e800b60c5a002d8012823ba0053072f0014c22e400530bb70014c074c00530ae30014c076c005300b70014c0764005302330014c1cc40053009b0014c02740053009f0014c02a4005301470014c0574005301650014c00a4005b002d0018c047c00630bf90018c20ec006300310022c2184008b06c30022c156c008b09190022c24ac008b01b50022c08e4128900318398800c6023e003185fc800c6107600318112800c60f3e0031868e800c60486003183ab800c6006200458094801161916004581088011603ee00458647801161a96004580878011616ea004582588011604820045811d80116009a00458554801161422004584ca801160e8a0ad48018c20e4006305630018c2fd40063092b0018c28040063023904a2400b603b6002d805b800b60466002d8369800b60d82002d82dc800b61782002d81ef800b60ac2002d8094800b61032002d8647800b603a2002d80e6800b61096002d818e800b60ce2002d8347800b616da002d847982daa005302330014c1cbc005308b90014c2edc005301d30014c1cc40053009b0014c05940053015d0014c051c005300a70014c028c00530ae30014c076c005300b70014c0764005302290014c00a4005b011f0016c29f4005b0bf90016c06dc005b083b0016c00b400630af30018c2184006306c30018c0f44006305ad0018c20fc006309190018c209c006301b50018c208c006302390018c207c006309450018c21a4006302410018c206400630c7f0018c212c006306a10018c0714006301c30018c19ac0063068b0018c250c11dd002d808f800b617f2002d83cf800b6046e002d868e800b60486002d83ab800b6005a00318094800c6021600318508800c6132600318125800c60eb6003184ea800c6110a00318124800c60e6e0031839e8236a005b02290016c1e7c005b08390016c16f4005b0b670016c2d74005b0bf50016c225c005b08330016c2804005b09410016c08e4005b00f10016c2514005b0b750016c0c7c005b01f90016c043c005b08650016c013409f100298114800a601460029804f800a6013a00298050800a60e62002980ed800a6016e002980ec800a6046600298369800a60d82002982dc800a61782002981ef800a602160029840c800a6109600298014800b609ee002d8087800b6063a002d8078800b616da02048014c1cbc0053071b0014c00a4005b08970016c1bf4005b08110016c012c13ed00298114800a6046600298475800a611de00298353800a60386068e800cc343400330013000cc076c00330005000cc02dc003301d7000cc076400330233000cc000c0033079f000cc095400330253000cc078400330aad000cc1fec003300b1000cc02b4003300af000cc006400530afb0014c0204005300290016c00c4005b013b0016c00b4008b00450023c04a4008f0047003dc2cfc00f70149003dc045c00f701d1003dc071400f7050f003dc318c00f7086d003dc06bc00f70531003dc255c00f70be3003dc245400f70beb003dc055400f70241003dc0584141d0047857d8011e191e004786498011e0a220c628022c2bc4008b08230022c209c008b082b0022c20bc008b08390022c1674008b00450023c2fd401fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8129800b603c2002d807a800b60252002d80168011e03b60047805b8011e0466004785568011e0e620047808f8011e0422004780a38011e0286004780af8011e0136004780db8011e0e4a004780c18011e12ca004784ab8011e128a0047811c802f2008b0c8f0022c324c0849003182b1800c6091e003184958255a005b048d0016c1584005b092b04ab400360052000d8686800360006000d811b800360032000d85fe800361172000d85db8003603a6000d83f28003615ea000d841480036104a000d80098003603b6000d800280036016e000d80eb800360466000d83cf8003604a6000d80168003615e2000d831e800360c8a000d82c5800360c86000d82c480036073a000d83238003610e6) (ReplayFast.packedGroup 2 0x2c000c000b079f0002c0954000b02530002c0784000b07e50002c08dc000b0d0d0002c004c000b00050006c0064001b0bfd0006c22e4001b0bb70006c074c001b00290006c0034005b00310016c0114005b0b3f0016c00b4008f045b0023c14cc008f092b04ab400b61a1a002d83f2800b60f3e002d8022800b604aa))))
def a20 : List (Nat × Nat) := [(2,0x38a10007e03e41e00e106683041580710300104060020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25800a8009619920025800d80096153200258590800960076002580208009614e20025807b82c2a000307310000c0244000302290000c2ab4000302550000c094c000301e10000c1e7c000300b10000c02b4000300af0000c00640003072f0000c1fec00030aff0000c3344000308310000c20b4000308290000c2094000308210000c1f9400030d0d0000c095c000300010012c026c004b009d0012c028c004b01650012c2d64004b083b0012c2124004b097b0012c002c004b00750012c2cfc004b001d0012c09cc004b03330012c0b44004b0c790012c21ac004b081f0012c206c004b08230012c2134004b08270012c225c004b082b0012c2504004b082f0012c22e4004b0ad50012c2e3c1789001d800e82df2001700910005c1cbc0017009b0005c059400170b590005c20ec001708490005c02a4001700a30005c042c001702290005c002c004b09930012c00c4004b08b90012c20bc004b082b0012c209c004b0ae50012c04d4004b00250022c2f14008b09410585400c612f600318085800c6171e0031848d800c61422003185e2800c60ec2003180a6800c615aa00318417800c6105600318413800c615ca00318012828820017072f0005c02440017009b0005c028c0017010b0005c08a400170bc30005c1a0400170bb70005c04d4001700250005c227400170a4b0005c2504001707530585400060216000180488000604520001858c8000602d2000185e1800060bb2000181ff80006176e0001845c80006105e0001841580006104e0001841180006103e000184348000610320001842580006112e000180008002e18e6000b85be8002e00aa000b85ad8002e1416000b84a98002e0056000b85858002e008609028000c05a4000303ff0000c176400030b190000c2f0c00030bb70000c22e40003082f0000c20ac000308270000c208c0003081f0000c21a4000308190000c212c000308970000c1bb40003010b0000c0244000302290000c1cbc000300750000c3324000301350000c01f40003069d0000c000400170aef0005c002c00630d030018c2564006300cb0018c0314006300e9006c400a6155a0029812a800a604a6002980f0800a60f3e00298001800a6000a00298058800a6015a00298057800a6003200298397800a60ff60029857f800a60fca00298686800a60bbe00298662800a60bba00298201800a60de20029832e800a6176e0029839a800a6117200298417800a6105600298413800a610460029840f800a610d20029840c800a6109600298014800c6046600318044800c6011a00318041800c60d060031835b800c600ea00318639800c6000e003184c2800c60062004585be8011615320045803480116002a004580c88142200630bb70018c22e40063082f0018c20ac006308270018c2b9c006308230018c207c0063079f0018c00ec0063005f0018c00c4008b01a90022c2f1c008b02090022c088c008b0c8d0022c1c6c146d003185db800c6117200318417800c6105600318413800c615ce00318411800c615de0031838e800c6142e0031849c800c6048600318027800c6048a0b548014c100c005305dd0014c177c00530d0d0014c331400530bb70014c22e40053082f0014c20ac005308270014c208c0053081f0014c21a4005308190014c212c0053065d0014c08a4005307fb0014c094c005302550014c02bc00530aff0014c0784005300ad0014c2bac005300b10014c2ab4005300290018c0764006301db0018c01a4006308b10018c225c006300310022c1424008b010f0022c31cc008b0b7d0022c0154008b0b5b0022c282c008b09530022c00ac008b0b0b0022c010c1205003185db800c6117200318417800c6105600318413800c60dde00318201800c60bba00318114800c6002e00318341800c6005a0031803e800c615ce003180e1800c615d200318032800c611d60031803b827fa005305dd0014c177c00530d0d0014c331400530bb70014c22e40053082f0014c20ac005308270014c208c0053081f0014c21a4005308190014c19740053072f0014c1fec005302530014c0954005300af0014c2bfc005301e10014c02b400530aeb0014c02c400530aad0014c1f94005302370014c00a4006306df0018c01a400630b1f0018c24f4006301910018c065c006309330018c06fc00630c8d0018c31cc006306830018c1c6c006300150018c001c0063001b0018c2a6400630b210018c00ec006300410018c2e4c006300f70585400a60806002982ee800a60bbe00298662800a6176e0029845c800a6105e00298415800a6104e00298411800a6103e00298434800a6103200298425800a6045200298458800a6112e00298014800c618e6003185be800c600aa003185ad800c61416003184a9800c6005600318585800c6008609028014c197400530cc50014c01d4005306830014c00b4005300290018c08840063071b0018c1424006307a30683400b60266002d80988013a005306830014c100c005305dd0014c177c00530bb70014c22e40053082f0014c20ac005308270014c208c0053081f0014c21a4005308190014c212c005308970014c1bbc005302290014c1cbc005300970014c01f4005306150014c000415cd00198397800660ee2001983ba800660f4a001983d380066080a001985648006617ce00198200800661566001981b88006607520019858180066105e0019839a8006602d20019840c8006610560019841380066001a001981c4800660026001980e880066038e001980e6800660772001981e580066078a001980aa8344a0027018b0009c0ff4002703930009c1004002709690009c1014002707850009c1e040027021f0009c1e0c002707d10009c0904002702030009c0fac00270b8f0009c0044002700850009c0f2c002707a103ff4004602d20011839a800460136001180b2800461422001184718004604960d168006c1c6c001b072f0006c0244001b009b0006c0284001b009f0006c28dc001b002b0006c210c001b00110006c00f413e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45841d8011610560045842480116104e004584bd8011610460045856880116103e004584348011610320045842580116130a0045854c80116141a0045800780116005609028020c026c008301650020c3344008301970020c352c008300750020c02dc008300690020c090400830acb0020c1b6c008306dd0020c22e40083083b0020c21240083097b0020c336400830a4b0020c2844008301510020c054c00830c6f0020c053415a9002583988009604a60025812a80096015a002580f080096155a002583fd800961a1a0025858c8009602d2002585e1800960dba002585db8009603ea0025849e80096016e002586a5800960322002584998009606660025828380096037e00258003800960e36) (ReplayFast.packedGroup 2 0x3d8668800f61062003d8416800f61052003d8412800f61042003d858e800f6141a003d8505800f61076003d838b800f60056003d8424800f6177e003d8435800f61036003d801e8011e1532004780078011e002a004785ec8240a007b02a3001ec2134007b003d04814011619a200458576801160db6004581f4801160b86004581918011610c2))))
def a21 : List (Nat × Nat) := [(0,0x1c508003f81f80f9078038419a0c105f02b00fe0700278124082030016808003e019), (5,0xfe07e03c81e00ae04001fc0e006402a013c08203c018008003e019), (6,0x2bf022810c08404001fc09204101e00c005a02000f8074032004), (8,0x31a03f817c0b805902580fe07d03901b80c805e02a010407c0380180088040012), (9,0xdda63407f03f01e00e106082f817009f04981c00c805402080e0060020), (12,0x7f03f01e00e106a03341820b8056024c10807003201500920410180080032004), (14,0x88013c092030010007c032011), (18,0x7142000fe07e03e41e00e1066830417c09204081fc0e00600270124082030016808003e019), (20,0x1c508003f01f20f007083341820ac03f0180092041018008003e019), (22,0x73e38a81bc09e02f), (24,0x1d00dda17e09702b810007f03e81a80c805402780f806001f), (30,0x1bb42fc11e08803c81e00a204e024812008003f81c00bc04901f00c005a02000f806401c004), (32,0x10007f03f01f20f207803841a80cd064030417c0ac049024410808003f81c00c806002a013808203e01e00e0060020), (34,0x11e08803c81e00d4067028812409003f81c00a804e02480f806002d010007c032004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1580778005616fa00158593800561252001586748005604360015800a800a617c200298495800a60316002984d4800a6129a002980be8201a00470ce30011c20ec004708490011c25ec004708330011c2cfc00470cd10011c20c40047082d0011c20a4004708250011c208400470c850011c31e4004703330011c24ac0047018b0011c207c0047094d0011c208c004701f90011c209c0047082b0011c20bc00470c870011c22e4004708650011c264c00470c3f048d4008619a20021841880086105a0021841480086191e002186a5800860a72002182b9800860a3e002182b8800860a3a002181c3800860482002183988008616820021841d80086103e002184248008610460021841380086105600218417800861172002185c78008600420023843a8008e00ea002384858008e0466002382a88008e0136002380b28238a004305710010c20ec004308490010c147c00430b410010c207c004308230010c209c0043082b0010c20bc004308b90010c2e3c00430bdb0010c023c004308b70010c026c00430a4b0010c02a4004301650010c054400430a210010c28440043076106654005e001e001783978005e1632001780b48005e1786001782ec8005e07fe0017832d8005e0ae6001785db8005e1256001780c58005e191e0017845c8005e128a001784a68005e0666001784178005e0472001780f48005e0476001784038005e000e001784158005e104e001784118005e103e001784348005e1032001784258005e11e60017844d8005e0076001785c98005e14e2001781108005e166a05068007c1cbc001f05df0007c3314001f05dd0007c100c001f065d0007c15d4001f0bb70007c24ac001f018b0007c323c001f08b90007c2514001f094d0007c0cd4001f082f0007c01a4001f02390007c07a4001f023b0007c201c001f00070007c20ac001f08270007c208c001f081f0007c21a4001f08190007c212c001f08f30007c226c001f003b0007c2e4c001f0a710007c0884001f0b35028440006155a0001812a8000604a6000180f0800060f3e0001800180006000a0001805880006015a0001805780006003200018397800061a1a00018014800060122000180008003e03b6000f805b8003e001e001785788005e0cb60017832c8005e0c96001784118005e0e6a001780b48005e1076001780058005e104e0017804d8005e1092001780e28005e1056001780b28005e0c76001785e8820ba001f079f0007c0064001f01db0007c02dc001f01d90007c0244001f02290007c1cbc001f0cd10007c1cc4001f000f000bc026c002f009d000bc027c002f00a3000bc02ac002f0165000bc338c002f083b000bc2124002f097b000bc0084002f0861000bc01a4002f05c5000bc1b74002f0045000bc20ac002f0ad1000bc043c002f0827000bc13f4002f00170011c31d4004700b90011c1ab400470a3f0011c070c0d25002180488008603b60021805b80086001e00218398800860e5e0021804d8008602ca002186718008601460021804e8008603b2002181148008602160021800580086003a002180e280086039600218015800860666002181398008605a20021818880086129e002184c98008615220021847780086029e002180108008e004608888015c028c0057009f0015c08a40057072f0015c3344005708310015c20b4005708290015c2094005708210015c07dc0057010f0015c00940057021b0015c225c005709b50015c34c4005701eb0015c0854005709bb0015c2ed40057023b0015c212c00570aa30015c29c41501002581148009611de002582748009611d606888007c076c001f00b70007c0764001f00910007c08a4001f0b190007c05a4001f0bc30007c1764001f03ff0007c1b74001f0bb70007c042c001f08b90007c20bc001f082b0007c209c001f08230007c207c001f08690007c2064001f084b0007c225c001f000f0012c141c004b010f0012c31e4004b0b7d0012c0154004b0a0d0012c282c004b09530012c00ac004b0b0b0012c010c1205000f80858003e02d2000f83768003e07fe000f82ec8003e0122000f81148003e002e000f86648003e026a000f803e8003e0d3a000f80e18003e0d6a000f801f8003e00ca08a88000c00a4000300910000c2ab4000302550000c094c000301e10000c1e7c000300030000c0014000300b10000c02b4000300af0000c00640003072f0000c1fec000307e50000c3434000300010007c165c001f065b0007c1cd4001f01690007c026c001f009d0007c027c001f000f0012c192c004b00410012c07d4004b093d0012c02dc004b02f50012c0644004b09330012c001c004b01ad0012c27f4004b04d90012c032414e1000f832d8003e0e6a000f83978003e0122000f80b48003e0136000f804e8003e0016000f800e8003e00ea02f48000c00a4000300910000c2ab4000302550000c094c000301e10000c1e7c000300030000c0014000300b10000c02b4000300af0000c00640003072f0000c1fec000307e50000c3434000307310000c0004001f00250007c026c001f009d0007c027c001f00a30007c02a4001f01650007c0104001f0b3f0007c0114001f01f50007c24f4001f00b70007c0644001f09330007c06fc001f001b0007c003c007b08b9001ec20bc007b082b001ec209c007b0823001ec207c007b0c79001ec3234007b0015054c4006e19a2001b84188006e105a001b84148006e007a001b800d8011e17aa0984801ec3344007b0831001ec20b4007b0829001ec2094007b0821001ec09cc007b02d1001ec0c14007b086b001ec250c007b081b04264003e007a000f80828003e0212000f80238003e000e000f854c8003e13fa000f85da8003e001e004b800a8012e0192004b82618012e0a0a004b854182202008f0cd10023c20c4008f082d0023c20a4008f08250023c2084008f02730023c0b44008f0c890023c0c14008f02a30023c21ac008f0cd90023c1c6c008f081b0023c27fc008f0a370023c2134008f00670023c00ac1205) (ReplayFast.packedGroup 3 0x2b85be800ae00be002b8077800ae0ae2002b85a0800ae0aae002b841d800ae103e002b83d0800ae1092002b8411800ae03be002b84bd800ae104e002b83ec800ae0352002b8415800ae0e3a002b849c800ae190e002b8490800ae1996002b80978038200530cd10014c20c40053082d0014c20a4005308250014c208400530c850014c253c005303110014c24ac00530b510014c26ac005309a90014c05ec0fb50015839880056000600158686800560fca0015855680056000a001581298005604aa0015805880056015a00158057800560e5e001580f0800560f3e0015800c800560002001580078005604ae0015800b8005600420015859f8005601360015804e8005602ca0015801180056000e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x781298001e03c200078003800a60a8e00298331800a60cce00298495800a60f42002985a6800a60f1a002980ef800a60f52002980c2800a6120201c08003c094c000f02550003c02bc000f00ad0003c0784000f0aad0003c00a4000f00070015c2df40057003b0015c00ac007b092b001ec2d44007b094d001ec26ac007b023b001ec088c13c1) (ReplayFast.packedGroup 0 0x783cf8001e04aa))))
def a22 : List (Nat × Nat) := [(0,0xe284001f80f9078038419a0c10560180092041018008003e019), (3,0x1c508003e41e40f0070833819a0c105f028814009204801fc0e0060027812407403801b00c005c02d010007803200e), (7,0x4001fc0f907903c01c20d406683141820ac04902100fc07003001240820300100078032004), (10,0x7142000fc07c83c01c20cd06082f8158060027812408203e01800b4040019), (11,0x10007f03f01f20f207803841a80cd062830415809204202040e006002781240820300100078032004), (13,0xf00570288124090038007c01e004), (16,0x8003f81f80f907903c01c20ce06683201820ac049024410808003f81c00c806002a013c082038018008003c004), (17,0x17e08003f81f80f907903c01c20d4067033418a0c1049024010007f03801900c005402780f803c010), (18,0x11e07802e816c09c038017808203e010007c03200e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x14c155c00530bf70014c349c0053071b0014c09ac0053003b0014c28dc0053052b0014c088c178d
def a23 : List (Nat × Nat) := [(20,0x174838a0f907903c017c0b7057828813c09c04902400e004f026012408a03a01c00d806002d0100078032011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1729 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1729 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1729 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1729 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1729 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1729 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1729 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1729 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1729 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1729 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1729 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1729 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1729 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1729 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1729 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1729 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1729 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1729 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1729 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1729 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1729 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1729 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1729 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1729 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1729 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1729 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1729 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1729 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1729 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1729 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1729 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1729 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1729 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1729 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1729 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1729 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1729 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1729 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1729 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1729 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1729 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1729 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1729 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1729 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1729 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1729 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1729 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1729 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1729 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1729 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1729 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1729 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1729 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1729 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1729 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1729 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1729 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1729 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1729 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1729 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1729 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1729 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1729 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1729 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1729 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1729 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1729 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1729 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1729 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1729 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1729 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1729 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1729 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1729 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1729 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1729 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1729 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1729 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1729 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1729 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1729 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1729 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1729 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1729 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1729 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1729 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1729 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1729 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1729 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1729 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1729 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1729 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1729 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1729 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1729 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1729 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1729 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1729 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1729 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1729 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1729 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1729 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1729 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1729 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1729 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1729 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1729 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1729 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1729 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1729 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1729 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1729 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1729 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1729 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1729 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1729 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1729 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1729 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1729 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1729 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1729 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1729 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1729 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1729 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1729 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1729 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1729 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1729 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1729 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1729 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1729 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1729 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 36, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1729 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8484) : outRef i%2≠0 → outRef i/2<1729 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he99_116 : i<7424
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
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
      · by_cases he116_124 : i<7936
        · by_cases he116_120 : i<7680
          · by_cases he116_118 : i<7552
            · by_cases he116_117 : i<7488
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
          · by_cases he120_122 : i<7808
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
        · by_cases he124_128 : i<8192
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8484 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8484 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8484 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8484 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8484 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8484 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8484 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8484 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8484 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8484 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8484 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8484 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8484 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8484 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8484 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8484 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8484 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8484 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8484 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8484 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8484 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8484 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8484 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8484 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8484 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8484 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<8484 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 1, newAt (1728+i.val)<8484 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1729) : newAt i<8484 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := newPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
      · by_cases he7_8 : i<512
        · have h := newPg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
