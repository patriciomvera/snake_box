import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x40142b03f9429509c0fb508141e506a17085a215e854e14384a211b84160ea2e991c94b24b6540c118b2d6502149b4b5c409d17b3a088f535346e68542125839e1178358ea13a702843a60d7005a4d670598d6683920e309d490b057039c0e383870e182fa0bd020f080c1fb04f0139 else (if page < 2 then 0x869e1a285f6161855e14684b20ee56e15ba8444b702e04b6f55f960558b0a492949510543d62954388c0528858e1620587527858b162950a163556a5269499541c37d50f43820edc3b4855611c0c5431450a03135095424508a0d90a3c21f507c21e507141b505941551354448320101 else 0x84c212283c93334cd5337593d65187321c2869618085da164856a14984be12183c563b853d28e58bd2824a3529258c56ea871a1b54655197467560987021a8868e17e85b2162856214784b611f84260ef57055c2571105156416ce5b9cf703dbcf7a54695185b961b339a0e6739b54aa)) else (if page < 4 then 0x494924a491d2454541166455dad76b95dff6ba5e06794ddd5656195778e59566555e346551e31654de307765890773588d7731a896a75aaa7135cb7726594972519477245946700d87b6fe9bf66889a13683da0e66a59aa64a992963e98ea63a58604f021d087361c386ae18185de165 else (if page < 5 then 0x4160f7c3abce7235f4d3633b4b8324947330ee831908981740409f2b7a55e2071f1fce6be555d553154d554d55055399cb7e5dfe064259087e4df8e7e35fa86251faa7ea543450cd43b50c943a50e543150e143750d93fa50093f54fdd400501d3f85005d0a743de867449e8a7b59244 else 0x188461f186c619186063b178c4b512d04aa12a449c126c497125849312484911228489121846d11b046911a046611644531144445110c43510cc421103c40d0fcc3db0f193b77e2d4135da97665d317475c116f75bad6df5b496c0595564058c962157e95c8546d4ca52b933d4b6d0da))) else (if page < 9 then (if page < 7 then 0x2a78a9c2a3ca8c2a2ca8929dca7529a4a662bb8a6427809d527509c127009bd26cc9b226bc9ae26b099926509922628986261097d25d495324c893020c48272098810203c80c202c80a201480320047fb1f687d81f207bb1ee87b31e8c7911da874a194064f18e863718d863218c462f else (if page < 8 then 0x5c3168059e150133214fd331d4ef5390cc4534ccc35238cc151fccbe518ccbb32b0caa4818ca344c0ca1328110d3ff8fe33f0cf183c0ce1737bcb1a2c44b102c38b052c10aff2bdcaf32bc8aec2bacae92ba0ae72b98ae12b80add2b70ada2b0cac02afcabd2ad4ab42ac0aaf2ab4aa3 else 0x3edcfb53ed0fb33ec4f9a3e64f933e20f203c7cf1d3c4cf0a3c24f063c14f013bf8efa3be4ef63bd4ef23bc4eef3b68ed83b5ced53b34ecb3b28ec83adceb53804e0037c4dee37b4dea37a0de73790de33770dda3720dc43708db936d4db3369cda33684d8f362cd895c64cde5c54cdd)) else (if page < 10 then 0x517145a51612264889221487d218485d215483520c48252084811203480520047fd1fe47e91f947dd1f444b512c44a911f447911c4451113444110f44291094419105441110344010ff43ed0fa43e10e643950e243850de3fc8feb3f80fde3f68fce3f1cfc13f00fbe3ef4fbc3eecfb8 else (if page < 11 then 0x45d86c534d46bb1b00d3047746bf34bd1c643650d5434cd2631f46b2172c279098425f094c13b04de216884a2095c4d66b59a966454d552f54b952354894fb53cd4f253b14eb53a54e253854df53794d153414cd532d489520948151f547c51e947551c947151ad4675199461518145d else 0x6f4dec876d1ec16085dad75b1d6b6029bca64e986161798025fd995062297f75fad5f643617365cc4eab3ab8ead53216e8531d6e635ed6cf35e94535b316ca34c542f50b942d5b356b95ad492358b562b58a0732581960351406c150b000150a95ef57ac0ad4b48a423d9525d22e4e5b)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x5df6210883e208881e2068812203880a20188021ff87fa1fc87ec03a709926514d08d340b8b9067fdee9680118e2e74b455ef9bc1757d7c35e846d53001b1e351cbe5420907749cd79c526207f7f9e094790e0907789db775a20847f920577f8dca77f89c126ce5cd47989f187c1ddba else (if page < 14 then 0xdd7a341e196566418052fb97cb774151e12954dc41e52b45a90c481bd8c9a3c3d2bc5bfd2fb65f220a01b4c4641a1d5d5efc59e0048c5f31785b345b50073ce8e1f4958a5a31b0c6b5a355d3558ca0321416c95acd6b258995e957a15030ef05b95c8d6e35b8804c524572f5cc1786 else 0x78b1efa7bf16337235c1f08dc1d272c189c67f02e3635d8a3659989a7bed8b367b59f461598c37eedfeb664dda279358bd665564d018458f5831187884cd0e4ad51ae11840685eccba04b75bd44a8501065317bd393d2ca5f09ad5486cdac5a8e20c636583f281485259e98ee68119fe)) else (if page < 16 then 0x28a0a3e15c92aa03b507d2fec28309b58d86764f71041c1043778af01ff96464bf12fa4afd2b60d980422ffcc012ff4cf334201cc07242dd0bb52f44bd433d0d2508842110850d8436d06502ce0a741a619981a3675c67d0adc185606580368158287bc98bf06ad97579f98cd6329924 else (if page < 17 then 0x589d25845bd009524d5d4597162253554d675f579e6b09d955de15cf57f1d941b25a852fa88f7353180d5020b956fa52af3514d3d38bd16a33c8bf83db12723d352e9435d88c7218c8c4a25c3d65a9ccc621593d06b99f1484423408bd11908c9dfc12ba0515f78ba55f859d41430bdd else 0x650c37c40ac05c14b52770ad02ac45816a1516db2701d85eb56292de01895ca70080dd33b8268055865f5cfa214458d7c15a64bef43315cb5740fd4576da4e7611d0275e568a76256b15bf43535ddd5704a1434a4a192f770b565b076d5d15964f8f5ad15045414f3c388556557a968c))) else (if page < 21 then (if page < 19 then 0x1cf07541dc8ec359307b64a89b065a2c1ed01ec07d15cc51755d852276819fa67e15da15d1073020d6b0416c1ec3dd8ad817a5e892898d837450d99519146521392be3610bc7561917a1661c5f492127d6c1d6c5152457813e45993601270172802b04392e422815cd2f5621177dd845 else (if page < 20 then 0x5ed57c92239579675407a40f8f5203dc8703d2c0735b100790139583075d1cc6341158502418f02ac071147d2fe39357d83938e6338d52ff39401bf412d1885c8804b41d96a20da59d64a8cd0007be20d33bc6606b392845b1819f14546c46ae9a5c49d98c738a4d784a40eaa1350938 else 0x620485527d971b12e440070b04181ddddbd1935be340108145c5c9c56a2dd6e76ec9db1344b342804cf1014c59c0158b2f07457d506843650ddcbde23457bc2260f5c3a94b97696502049a4a292f60a2b37e4bf22f7033c49e52517afca552ef98a14514a70025506a41bc76211817da)) else (if page < 23 then (if page < 22 then 0x4381843235da5f15a44e838909d03d4125a14c0bd90d159f60e219f339e90672fd8e4a4b94bf52c5051c1554de951e4f1653312bd49c4265496d0364a3d02449fc2da3da567654485902c8d4ee2de0b2a2c1d952380994f7445edb59fd5004584b756b2127c6b10e771b30f7423518c6 else 0x2e91d990b9926c4c356af4bc900d41190374b40b936819585563cafa13cd06453a13b913c5c55392c4f22e34b8a4b3182a4c2d31348e10e84c3923d4c3c7e54c553112d896a70c6d24f342852f4998bcb41d489d076031f2f182db6c4ca3b06681a038ec3560b545626c74bdb08a8191) else (if page < 24 then 0x2f14e525f717db4bc0be04b716a95ab523c49ed02d2e7d0db41994592eb00993a0d31b4bf52f135f8bec071c3725aa12b1389cb3e4460b58390cb7601d0bf14f155dc4bb93c910091272f28b8c75f965a2e58b8816693204c893194c9cb914fc931d67c13172e4931e4ff93e72f0d06c else 0x22192eecb9a2eb4bbc47291734fb116b0d54bbf4c2100f4511dfd47c0a842f84bba2fc07872f90bb31d4cbdf43356ab5f28f435ab17d92e60a564c60bc02278e512fa57b84cc55722fac09c4cad7d65aa90405664be2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2e902cf883620d8834bd6438c3ce514220d88342de883620d1d09e0414a620d883620d8834b792ef125f883620d883620d2ef53d78835b112e1620d883506c2e543255f004270dd0b2e4f593df2f7cb982e00be737bca9b485d7be10ad2360b6d05a2efa20d0000b812ed4bb4593cbb1 else (if page < 2 then 0x2dfa20d883620d883620d476e20d883620d495220d883620d883620d883620d391a20d8834ba3883506867e220d417e20d2fb220d4f7a20d5f4a20d6bf53dd883620d8834b7f8834e44883620d883620d883620d883620d8835540883620d06fc52a4184a9c3638b8f2ee8bd441ad7ca else 0x8834bae883620d883620d88357a5883620d883620d883620d883620d409620d286a20d8834b96416e20d883620d883620d883620d2e3620d883620d883620d883620d883620d883620d883620d883620d460620d883620d883620d883620d883620d883620d883620d1650bcb883620d)) else (if page < 4 then 0x883620d883620d0d2a20d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d8835dfc883620d883620d883620d883620d883620d391e20d883620d883620d883620d883620d883620d883620d883620d883620d else (if page < 5 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d88357fa883620d883620d8834f75883620d883620d883620d883620d883620d883620d883620d883620d2df220d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d))) else (if page < 9 then (if page < 7 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else (if page < 8 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d)) else (if page < 10 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else (if page < 11 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else (if page < 14 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d)) else (if page < 16 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else (if page < 17 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d))) else (if page < 21 then (if page < 19 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else (if page < 20 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d)) else (if page < 23 then (if page < 22 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d) else (if page < 24 then 0x883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d else 0x220d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d883620d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x18a0550228017140ca055022e2813408a005c5032813408b8a055026811714092045002e28194092045c502a812408b8a04d02481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020c102080fc0738204101f80f7f810407e01ffe04101f80bff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc0760379d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9b02d80ec03e01c00dc0640269b02d80ec03e01c00dc04c0169784b65e11f9784465a11d95843f580ec05e02bd603b01680aef01680ac017d80bc05a02bce037017809f7017809c00f9c05e029013de029013801f701780a404f1f088c74223d807403600bec03e01d00dee01900b801e780bc03e00f9e02f008803e7807c02200fbc03e011007cd016804401b3403a011006c9014806401324052011004d20190088026900c802400f48044012007,0xb0d0ade0aaf0a800a510a2209f309c4099509660950093a0924090e08f808e208cc08b608a0083c080d07de07b007820754072606f806ca069c066e064005dc0578051404b0049a0484046e04580442041403e603b9038c035e0331030302d602a90293027d0250022301f601c8019a016c013f011100e300b50087005a002d0000) else (if page < 2 then (0x58429f610a6d8428361097d8425b61094d8423f61088e102f81640a3840be05d028d7c237fc0be04f00fff030817c03f840be04f00fff030817c09ffc0c205f02bff030817c0b7f40ba04d00efd030817403bf40c205d026fd02e816c09bf40c205d02de102e816c09b840b204900ce102c815c093c40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026f1028813c023c40c2051027f1028813c093840a204f024f1028813c09b4e03701780a004f025011801d4e06701b80bc050027812808d4e06701b80bc050027811801dbc0be04f007df028813c01f4d096d3423bb409a045006dd026811401bb40ba04d022d1026811401bb40a204d022dd028813408b7409a04b022d2c21f3c09a04b005d90248114013a40b2049022d10248114013a40a2049022d9028812408ba4092047022d9024811c08b9c0ae04f023e7027812408f45086e2819408a005,0xaeb0ad50abf0aa90a930a7d0a670a510a3b0a0d09df09c9099b096d093f091108e308b508870859082b07fd07cf07a107730745071706e906bb068d065f0631060305d505a70579054b051d04b9045503f103c30395037f0369033b030d02df02b1028302550227021101e301b501870159012b00fd00cf00a100730045002f0000) else (0xbf847efe11dbf8447f81bc0be03ffe07b02f80fff81ec0de03ffe07b037817ff81ec0ee05fbe85c6fa161be8536fa141be84eefa12fbe84b6fa129be847efa11dbe8447e81ec0da05dbd84aff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbb85a6ee159ee06702b80dff81dc0ae037fe07703380dff81dc0ce057b88586e214fb88536e2141b884dee212fb884b6e2129b8847ee211db88466e2111e206d0348147881bc0d2051e206f0368147f81c40de02ffe071037813ff81c40de067fe07103781afe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d604dfa07103681aed2159e206902480a74819c092029e206903380a7881a40ce049,0x8b0089a0884086e0840081207e407b607880772075c07460730071a070406ee06d806c206ac069606680652062405f605c8059a056c053e051004fa04e404b60488045a042c0416040003ea03d403be03a80392037c03660350033a032402f602c8029a026c023e021001e201b401860158012a00fc00ce00b8008a005c002e0000))) else (if page < 4 then (0x3e817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403afa05e02ec1640aa04d00eaf81700b7059029812c036f605f02e016e0b205300dbd817c0b805b82c812c036c105882a4123820b10568247041620ad054e082c415e091c105882bc153820b105782b7bc15e0ab053f582ec15608beb05782ac117d60bb05782aeec15e0ab045f582b415608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157ce0b7057829edc15e0a7043f382bc1520a7af054829c10f6e0af054829f04142099048e0828413a091c1050827c123820a104f82670414209f04eed82ec13e09bbb04f826c117b60bb04e826eec13a09b045dd827c13a09b9f04e826c117ae0b704f825edc13e097043eb82dc132097b704f826412f9e0af04f823f3c15e091047e7827c12208faf04f824411f4209d0488236b413a091046d6824411a08b9d0488234117920a904c822724132091044d48264122089c904c822410f0207d0308106fe17dbf85c6fe161bf853efe141bf84eefe12f,0xc220bcc0b760b200aca0a740a1e09c80999096a093b090c08dd08ae087f0850082107f207c3079407650736070706d806a9067a064b061c05ed05be058f05600531050204d304a404750446041703e803b9038a035b032c02fd02ce029f02700241021201e301b401850156012700f800c9009a0084006e00580042002c00160000) else (if page < 5 then (0x2bc05f5a02dab015d480a69c04f4a025a3011cf807e6c0372e0178f007c68036240130e00785002fd83ac1b60bbef075833c15ff20e906482a7e41b20c904cfc83641ae0c9d10678324123dc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809da20cd06282374419a0cb062f5836c19e0cbd90648314113a20c90628227641a20c9062ec832418e0c5d1064831c18ba20cf064831f3c1920c7043f3833c1920c7d7067832418fca0c504281175418a085022f2835418a045cd062821408bca0cd06281175419a0c5022e4831410a045e5064831408baa0c90628117341920c5022c041820a1020c041820b1020e082c4142041c105e8284083820bd0588106020c105f81070417e0a1020e082fc162041c105f82bc13f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403a,0xb4e0b390b240b0f0afa0ae50ad00abb0aa60a910a7c0a670a520a3d0a280a1309e409b509860957092808f908a3084d07f707a1074b06f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703780349031a02eb02bb028b025c022d01fe01ce019f01700141011200e300b4008500560000) else (0xfc05d01f0074013e005d0180074013fe05b01f806c013f005b01c006c013e005b018006c013cc0518130027e009e0380078027fc0f004801f80e0010fc07802400f80700087f038012007e0300043f01c009003e0180021e00ce04801c009c010e006702400c004e0087f033012007e0260043f019809003e0130021e00cc04801c0098010e006602400c004c00867033012004e0260043c01900900380120021c00c80480180090010cc06402400980480087f02e812007e01d0043f017409003e00e8021e00ba04801c0074010e005d02400c003a0086602e812004c01d0043f815c09003f00b8021c00ae048018005c010cc057024009802e0087002b012006001600433015809002600b0021c00a80480180050010cc054024009802800866024009802300870027812006000f00433013c09002600780219809c0480130038010cc04c024009801800866024009801300867831418204f02281078a0c4e28113ec0f7f2079f703bfa81d7bc0dfda06deb035f481a79c0cfca065df02fee81776c0b7b2059d502ae881473409b9604bc9024df80fef407b66033,0xce00ca40c680c2c0bf00bb40b850b490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803df03a3035a031102c8027f024301fa01e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0xe005702780c002e00f6602b813c04c017007bf015809e03e00b003de00ac04f01c005801ee005602780c002c00f6602b013c04c016007b8015009e03000a003d980a804f013005001efe04f01f804601ef004f01c004601ecc051827809801ecc04f013004601efe07802700fc07000e7f038013807e0300073f01c009c03e0180039fc0cc04e01f809801cfc06602700f804c00e7803301380700260073f819009c03f0120039f80c804e01f009001cf006402700e004800e70032013806002400733019009c0260120039fc0ba04e01f807401ce005d02700c003a00e6602e813804c01d0073f816c09c03f00d8039c00b604e018006c01ccc05b027009803600e7f02b813807e01700733015c09c02600b8039980a804e013005001ce004f02700c001e00e66027813804c00f0073f81e009803f01c0031fc0e004c01f80c0018fc07002600f806000c7f033013007e0260063f019809803e0130031e00cc04c01c0098018e006602600c004c00c67033013004e0260063f019009803e0120031e00c804c01c0090018e006402600c004800c66032013004c02400638017409803000e8031980ba04c0130074018cc05b026009803600c7f02b813007e0170063f015c09803e00b8031980ae04c013005c018cc056026009802c00c6602a013004c01400633013c09802600780319809c04c0130038018fe07801f80e0013fc07801f00e0013fc06601f0098013e00660180098013ce0660138098013f006401c0090013e00640180090013cc0640130090013,0x11a4115b111210c9108010370fee0fa50f5c0f200ee40ea80e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803df0396034d030402bb0272022901e001a40168012c00f000b40078003c0000) else (if page < 8 then (0x3c01460730387f038014607e0307e038014607c0307f033014607e0267f03300fc04c011fe033014607c0267e03300f804c011f803301460700267003301460600267003300c004c011e7033014604e02667033009c04c011ff032014607e0247f03200fc048011f803201460700247803200e0048011e6032014604c024660320098048011fe02e80f803a011f002e80c003a011e602e814604c01d7f02d80fc036011f802d814607001b7802d80e0036011f002d80c0036011e602d814604c01b7e02b814607c0177002b81460600176602b814604c0177002b01460600166602b014604c0167e02a014607c0146602a014604c0147f02780fc07300f7f03c013c07e038007bf01e009e03e01c003de009e03981c003dfc0e004f01f80c001efc07002780f806000f7002780e606000f7f033813c07e027007bc019c09e038013803dc00ce04f018009c01efe06602780fc04c00f7e033013c07c026007b3013c073026007bc019809e038013003dc00cc04f018009801ece066027809c04c00f7f032013c07e024007bf019009e03e012003de00c804f01c009001ee006402780c004800f66032013c04c024007bf017409e03e00e803de00ba04f01c007401ee005d02780c003a00f6602e813c04c01d007bf816c09e03f00d803df80b604f01f006c01ef005b02780e003600f7002d813c06001b007b3016c09e02600d803dfc0ae04f01f805c01e,0x105210230fe70fab0f6f0f330ef70ebb0e7f0e430e070dcb0d8f0d530d170cdb0c9f0c630c270beb0baf0b730b370afb0abf0a830a470a0b09cf09930957091b08df08a30867081e07d507990750070706cb0682063905f005a7055e052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3f01900ae03e012005d900ae039812005de00c805701c009002ee006402b80c004801766032015c04c02400bbf81740ae03f00e805df80ba05701f007402ecc05d02b809803a0177e02d815c07c01b00bbf81e00ac03f01c0059f80f005601f00e002cf005601cc0e002cfc07002b00f80600167f033815807e02700b3f019c0ac03e0138059e00ce05601c009c02ce006702b00c004e0167f033015807e02600b3c01980ac0380130059c00cc056018009802cce06602b009c04c0167f032015807e02400b3f01900ac03e0120059e00c805601c009002ce006402b00c004801666032015804c02400b3f01740ac03e00e8059e00ba05601c007402ce005d02b00c003a0166602e815804c01d00b3f016c0ac03e00d8059e00b605601c006c02ce005b02b00c00360166602d815804c01b00b38015c0ac03000b8059980ae056013005c02cfe07002a00fc0600147e038015007c03000a38019c0a80300138051fc0cc05401f8098028fc06602a00f804c01478033015007002600a3801980a803001300519c0cc0540138098028fe06402a00fc0480147e032015007c02400a3801900a80300120051980c80540130090028fc05d02a00f803a0147002e815006001d00a3301740a802600e8051f80b605401f006c028e005b02a00c00360146602d815004c01b00a3f015c0a803e00b8051c00ae054018005c028cc05702a009802e0147e02b015007c01600a3801580a803000b0051980ac0540130058028fe078028c0fc070fe07801f80e0023fc078028c0f8070fc07801f00e0023,0x11f211a9116d112410db1092104910000fb70f6e0f250edc0ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606ed06a4065b061205c90580053704ee04a5045c041303ca0381033802ef02a6025d021401cb0182013900f000b40078003c0000))) else (if page < 10 then (0x3c01980c80380130091c00cc0640180098048ce066032009c04c0247e02e80f807301d7f03c017407e03800ebf01e00ba03e01c0075e00ba03981c0075fc0e005d01f80c003afc07002e80f806001d7002e80e606001d7f033817407e02700ebf019c0ba03e0138075e00ce05d01c009c03ae006702e80c004e01d7f033017407e02600ebf01980ba03e0130075980ba0398130075e00cc05d01c009803ae006602e80c004c01d67033017404e02600ebf81900ba03f0120075f80c805d01f009003af006402e80e004801d66032017404c02400ebf81e00b603f01c006df80f005b01f00e0036f005b01cc0e0036fe07002d80fc06001b7e038016c07c03000db8016c07303000dbf819c0b603f013806df80ce05b01f009c036f006702d80e004e01b70033816c06002700dbf81980b603f013006df80cc05b01f0098036cc05b01cc098036f006602d80e004c01b70033016c06002600db381980b6027013006dfc0c805b01f8090036fc06402d80f804801b78032016c07002400db801900b6030012006d980c805b0130090036fe05d02d80fc03a01b7e02e816c07c01d00dbc01740b603800e806dc00ba05b0180074036cc05d02d809803a01b7e02b80f80730177f03c015c07e03800bbf81c00ae03f018005df80e005701f00c002ee005701cc0c002efc06702b80f804e01770033815c06002700bbf81980ae03f013005df80cc05701f009802ecc05701cc09802ef006602b80e004c01770033015c06002600bb381980ae027013005dfc0c805701f809002e,0x11be1175112c10e310a7105e10150fd90f900f470f0b0ec20e790e300de70d9e0d550d190cd00c870c3e0bf50bac0b630b1a0ad10a880a4c0a0309ba097e093508ec08a3085a081107c8078c074306fa06b10668061f05d6058d054404fb04b20469042003d7039b0352030902c00284023b01f201a90160012400db009200490000) else (if page < 11 then (0x2080e406fd402bd404b28057d00afa025ea039e402bc8097d01cf5019f2033ec06e033b4052025ac047d00c80576013ac03600b9600f005d600f005d600d005dc012007f004801fa01cb78b1c0f611abff81f80f003f01f00e1fc0e003f01cc0c1f80e003e01cc0c1fc0f007001f80e0060fe06701f80e604efe07803380fc0700277e03c019c07c038013bf81c00ce03f018009df80e006701f00c004efe07e03300fc07c0267f03300fc0730267e03300f80730267f03c019807e0380133f01e00cc03e01c0099e00cc03981c0099fc0e006601f80c004cfc07003300f80600267003300e60600267803801980700300133f819c0cc03f0138099f80ce06601f009c04cf006703300e004e0267003381980600270133f81f80c803f01f0091fc0c803f01cc091f80c803e01cc091fc0f006401f80e0048fc07803200f80700247803200e60700247f038019007e0300123801900730300123c01c00c80380180091fc0ce06401f809c048f006703200e004e0247003381900600270123f81980c803f0130091f80cc06401f0098048cc06401cc098048,0xcba0c990c850c710c5e0c4b0c380c240c110bfe0beb0bd70bc40ba40b840b710b520b400b200aff0adf0abf0aa00a820a6a0a520a3a09f109b50979093008f408ab0862081907d00787074b070f06c6067d064105f805af0573052a04e10498044f040603bd0381034502fc02b30277022e01f201a90160011700ce0085003c0000) else (0xa504afa82cecc14b760b7059d4829410b5a0a9052d3828e941473a095042ce826412b5608f045d3822410f2e089043e2823410b8a089042d1822e8c10f1608587042fd03a8157980cfd81cfa81cf5812c057ec0d602bde06b015ef035812fd81bc0d7b40d604bf606d035ef033809fb81bc0cfa40ce027d2067023f7034819f781a40cf9408a025ea065022ed03281174819408bac0cfac0cb9c0cb7c0b601bf605f02dfb02e816ef81740b7dc0ae017ee05f02bf702c815ec815c08f5408a015ea055022dd02a8116c815408b6c0ab5c0ab4403201500980480228013e810407b0407a01d8203d016c101e80ee080e403304072029,0x7ac07970782076d074b0729070706f206dd06bb0699067706550633061105ef05da05c505b0059b057a05660552053e051d04fc04db04ba0499047804570436041503f403d303b203910370034f032e030d02f902e502d102b0028f026e024d022c020b01ea01c901a80187016601450131011d00c600a500840063004200210000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x3b583f00f9c50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698aff55010c08400300137018209d04d0266fc08003f81f40dc05e01f00ee80080038810407c03c01c00800237c08e01fc0fa06101d808003a01abf01fc0fa07a038817807c02fa001c40c204101f00f0052020ee05d82c015e0a60474001f20e506c0314171dc0be05802bc14c08ec105b810406fc40dc06c03081780b005002080b40416004001840b804f026808003f5e0a2049024411e084f406082ec16e0a404a7903bc1c80cf057828b3c15e0a2049023c109760a204f826c10c0848f017807c02000f806802d6004001840bc05c0280083c81be0d4067827c1252e03700f806002f015009a000fe07a03b01840bc05802800f80417004001c40d806802800c2e008003881b80d804f02680c30417604101dd1024811408604271409a049f907a8397ec1d60cbfb07783afb41d60abef07683afbc1ce0a7e50628297c81d40e6072028bac1cff60db065fd837c1b7be0db065ee836c137ba0db065ef835c12fe40da06b0350125820bd04ee082f415b820bd05dfc8304173ea0a5,0xd4e0d290d110cf90ce10cc90cb10c990c810c690c510c390c210c090bf10bd90b9a0b5e0afa0a890a1809b40950090708bd0874084507c90765071c06d3068a064105f805a1054a050104aa042d03d603720343030702e402c202a0027e025c023a021801f601ba01a501830161013f011d00fb00d9009d007b0059003700150000) else (if page < 14 then (0x5540050018009a00cc050027012208e04502201097004001fc0e206c0278134061920b0050024411c08cbc05802b41540a40466803141600a00488216c008003081780b80490228083c81c80cf064831c1760a204e8248122084f2075039016e0a9053f003380d4066032018009dc009003501980c80600087003300d406603201800997004001c40dc06802680c2f808003e81d00d805c01e75638181a80cc064fc07203781a80cc06402700b804536037819c07c03801b80c802d2e03700f806002f011f2038015806a03301900c002cbe02000fa07a0388194079d58e2e0e503f81c40df7e04001fc0e606e01f6082741340990466ec357d54042013c05e00f0027803901a80d206603201200500228003e81e80e807103701b00d003c0187903b41cc0cd056828b3c144092048823c109c80d406603201680ac054011004b901a80cc06401100480140060025140e406a03301900452b03901a80cc0640115a40e405a02b01500258d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d5d22d3828813c02200f5d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c72c38b83980cdcb0e060e403271637683900c9c08db20da02d6da35883500a9b60d5e0d402a6b03438330099600aaa09204800480215f8aaa0920097563a083c00e1d58e5a0ea03574038b83a80d55501140840050013441974190048ed474107901cbab83c80e5dac1fc07e,0x116b113910c91065101c0fd30f8a0f260e9c0e530dfd0da70d510cfa0ca30c640bf50b910b470ae40a8d0a4109f709bb09a3095708e8086b082207d9076a06fb06b10667061d05eb05b905870555052304d704a50473044103f503c30391035f032d02fb02c9029702650233020101b501830151011f00ed00ae007c004a00250000) else (0x1f40ee07603ac1940aaf907b03d01d00d805c4001f20f607403601717c04001f40f406c02e7d03781b80db065026b801b20d606a03201314a035016809804b0054a00d00300148098011f80e006e835019809cd0058024411c08c0445f02c015e0aa053023a5806c01800b405400ce806c03401920c60446802c01400910470223401600a00488238119600a004882381180888003e41e80e806c02e3601700a004c8250111bc0be050027c12c08ede05f028013e09a04763029812c08e044021ee01600a90530290111e00e006883381980c8fc07803b41d40e40667602f01600ad0520233b01780b005682a8149f80f007683901980acd80608274132088ec06082b415208cd620d503f81840bf55003e0110078013c01980c80308144023b6c1b409202bdf810007f03d01840ae03e01bf40381c001f40e806b01d80c005a024be02000fa07302e00f38a0b701bdb024006c010aa802f00f803c009e40ee07202f81600af054828812408e0425000fe06102080f00700300178082000fe07d03701b00bc05b02680fb8a0fa05f02ec154095e282ec077d58e0617004001c40d805002280c005fdc0be05802bc13608ba204f824812208f04275638185c0100071032013c09a030014fe032013804802080f73c14409f049023c109dc0cf05f02dc15e0a9048f003301900ba03000eb8a0cc06402b815002e01474037681a80cc064e046b1c505482881240910450226b4144092048823410d69813801cb4c09800c7141f80e006603200f8060e406a033018a0a90488227b817c0b005782a811ddc0be05782a814c08e,0x1255120c11c31179112f10e6109d105310090fc00f770f2e0ee40e9b0e520e090dc00d760d2d0ce40c9b0c520c090bc00b770b2e0ae50a9c0a600a2409e509a6095d092b08c708af084c080207df07b0077106e70676060605bc0599051904d00487040703be0375031f02d6027f0240022801d201890164013f00e8009200490000))) else (if page < 16 then (0x2c008003881840bc04d0100076740ba03f816c07c03b01900768007f03081040780370180046f808003e81e80aa04501e4700fa061022808003a005b802000e206c034013c0616004001840b805702800825c06e01f00c005e026005c700b803c010007402800bf907383601a00cf0648223401920c1054828012208ebe01f40f4074038818405b0e02700b803c00f005001a1c02e00f004001e00a0035a00f00690330190090028af01800be05a02b013803d5803c01640ac0540240062fc08003f81e80ec06e02f5f810007f03d01d80dc03ebf02000fe07a034819c07d7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00e86013003801000680280096004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007003001480980492c03600f006002d01500925006801c00c00520240044a007003001480980480089601b007803001680900194c03601700a004d0250032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680185c010007103701a00a0030b802000e206e03601400612e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088e017007802000e80680191002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500119e0c905802801320910474700b803c01000740340148e017007802000e80500191002800c00400110060023141780a004e826810ba00c5050024411c085ee06082ec15e0ad0476282f01600ad0550216000f907b03d01920b8d806082dc13e0990444600b002000c8058011780a004e826812808cfe07803bc1d40e60577402e01600a90530223a01700b00548290111940aa04d023811808b,0x153e14da1476141213bb1364130d12b6125f120811b2115c110510ae105710000fa90f520efb0ea40e4d0df60d9f0d480cf10c9a0c430bec0b950b3e0ae70a900a3909e2098b093408dd0886082f07d80781072a06d3067c062505ce0577052004c90473041c03c5036e032502dc0293024a020001b7016d012400db009200490000) else (if page < 17 then (0xdb60da02d65c05d00eb1a02d806d8d015c02ed0c0c80246b106b03500ac054e2c0e407001900c1b641c00da030016b43833819804e0266b0067033009c04cfe07802f81600af051d540450218109d00b8054828c123c0c147d041f80a303e70235781680ac054e046c306a81680add00dda0a38c016006e02000e806402db00c90608274132091e046af0b0035010007d03081780a80500248114041c509d01e807c03c01d80dc0356c08003f81e80ec06e01f00e006e0320136282e014009904b0217880c1020d000fa07102080f8052020e2830416e0b2057829812d7c04001f40d806102a80f25c04f01f00c005e02a0134a00d006501c00c00520269601f40e203b01780b4053ec0e705f02dc1640a901b4a009203801800a404c024b001fc0e206102c013c0417c04001f40e806102680b6fc07f03e81d80bc04101ddc00fe07d038814005e02dbf01fc0ec071030813c07d7c04001f40f405c019f402e01600a9052021f5418a0bc05002741352c03600f006002d011df00fe07d0388194077b00c906082a413a099d006082a41320910467603341820ad0548276dc1600a9052026410f760a004e825012208b8c016008201d00c8023781820b704f826411d7a03e01ec0d405a01d4a80d403a01700ac0151a02d00e803c01b0055d80f0077033015806d2a03500b805802b0057602ec15e0ad054dd007002400c0010fe07e03ec1d40dad404e026012a0848003f81e80dc05e02080f807803801800837819e0bb051028013e09b04c82134019a0b00548288140092048823a3c07f02780f804001f00d0047e81e80e206102f0134078020,0x12a81283125e1239121411ef11b01171113210f310b4106b10390ffd0fe50fb30f740f350f100eb90e700dc90d650cdb0c920c6f0c180bc10b6a0b130abc0a650a0f09b80961090a08b3085c080507bb0772072906df0695064c060305ba0571052804de0495044b040103b7036d032302e702a8026c023001a6013600c600620000) else (0x5d82b414009d04a022f811abc29c06e03381840bc05d02a014009e04d022803afc08003f81f40dc05e01d80bfab1c0caa812e05701b80c803e01d80c005e00e002554088014009a02f01480800237c03f81f40d806102680ee3806102680f004001d00a0032aa04400a004f02280c00400110067b02ec1700b7053027c06dda8d5e06a03301933019006a0330190098048ee06783141760b705802bc15a0a2049554088013c09a04501800a40400110024d816c03e01c00dc04c013e806ed03f81bc0c804fd5e17e07f03901c008003f81f40dc064030015009e03eaa802f008803c009abc1c006002d01580a9dc0e606f034019e0ca064031c16e09f04bc4009e04501800b4040011002f6a357808e2005002780c005a020008802e2004f02480c0040011003f02357804f811abc0e7da8e070007c83a81d00e405f02dc15e0a201b57828813e09204782138183900e406a0330193811abccba16006a032010007d03081780a80500228082740ba03f81740b603e01e00ec065da80e406a03301900b405602a6b102d01580a95c0a204f02480fe06102f815005dac40fe06102f8153f81f80f90518243f81f80c105d82dc147fc0fc06082ec14609ffc07803041600ad051f003301900a30307f03f01820be05d828f5783f81460710378193a01c5414607f03881be3c05b02780f807602000f803bf01980c805181f3811abc0c205f02a013ef808003e81c40d605c01dc780fe06101f008003e01a0075f010007f03e81b00b803bbf02000fe07302f00fb6016e09f04e82678014607f03881bc0c80609401c40ca03801800a4011bb00b405602a74007001a80cc06403063605b02b806c02ee280e403268906601335703300997e015802cbf00a80146ae067013b6103500a9b6c1c0060,0x145f1416136212fe125711f1119a113610c3106d102e0fd80f5b0edb0e840e380d840d450cf90c6f0c0b0be60b820b2b0b060ae10ac90a4b0a0209b609020891082b07f90789074a070e06c5067c063305f705ae0562051604b20476042a03d3036f031802ce0292023c01e501b301670128010300de00b90094006f004a00250000)))) else (if page < 21 then (if page < 19 then (0x5d2060828814201e00e0062e803041440a104900700317401820a2050824803c018c680c105880b8059ac019c0a204f02480fe06102ff902b814409803501980c802e00c4001fc0fa073037017007c03cf9079033c17c0bb05c028814009f04c8258125ac41c0060aa80290088028013c08d5e55404201fc0e206102a013c09a0450180080022004aa811004202000fe07102f013c09a0450180080022004eac7030b801fc0fa07102681140600118003e81c40dc04d018008003a011d5e0e003f817c0a804faa8110028012406002d010007c0239a0bc05802b41540a4f9079039019e0c905b82c015e0ad051023bb81760b005782b413e08ee046af03f81840be054eac7030b802000fa0710370190092030008f5638185c00fe07d03881900a00490187203201680ac054026012008a01200275638181fc0e206f03275638185f80fe07d03881900b605001d80dc0615500320110050027a01bb40fa06d03300b78a0f004f01c009804800f4781f80e003f81f007c02000f804fe41ce0cf06482dc15fc08d5e16007002000fa071028013c08a02000ee362e883b017602e01600a3e81bc0dc06d832817609fbf45d107602ec15e02c0146b032e8714098048d5c1c50260122e80288130018be02000fa07303600f31a03b017602e01600a3811abc2fc17c0b004001f80f907002e010007f03e80f807803b01b8083b51abc0e206f032013f5785f81e407f03e81c40c805e02d015008203e01d80defc0fe04001fc0fa06e03001680a804e01f00ec06e01e0097c83241600a90520267e81d80bb05802bc15a09a01d70235785f01c008003f81f40b405601dfc83c81760b704f8274132092ed46af03e81c40da0669601b009a03c01800b4048011b802000fe0710358134060011aa8110027813406002000c8047901800be05a02b015009c01e00978033c1900b0038012007403601700b0051d00d5e17e03f81f40c805402781040771802c00e0040019009f903c00e407002d01580a80120050018009680ac03a01b0078036017005001afc08003f81f40dc05b02780fac008003f81840ae0500100067b5169c14405a02b0152fc17c0b004001f80f905c02000fe07d030816c07c03c01d80839f1bb7b01760b005682a8153f80f907003301760b805902b41440a004e8250124086,0x1a5b1a0219a91950191118ab183b17d81741171c16dd161c156814e81478142c13b9137012e61290124411b7113710bb106f0fd50f960f4a0ef30e820e390d9f0d460cf00c970c580c260bf40baa0b5e0a760a2a097608b7086e080b078b072806dc0678061405ae053f04b5043503eb036102f2028e022a01de011200fa00b10000) else (if page < 20 then (0x1e40e4067830417c0af054828812408e0426783341820a905102641240910427802000fe07d038812408a04101f80c005a02901000677601fc0be054027e803341820a9051028012409104755408f83380dc04f024811406002000880139f1c540de04f017f5638185c01e008003f81f40e2050022810406002d9601b008a03c01800b400bd58e0614103f81f40e2064024811408203000e8066e008003f81f40e2049022810405e02daa814104801780a004f01f00c005a02000f8044009cf8e2a06a0335540a7044019c06e028013c0920450180080022004e80554097038015c06e03201800a004101f00c005e02d010004401c004e800e003881bc0c8060027f801f40e2068028010406002d0148023c016c09803801040730007c83d81d00b805802a41118d01ec0be05c02c812c036e283e41e6041dc05001f00c005e026010004401c008aa81c509d04d80fe07a03380f807803b01c00dc0095502200900420140092030017808003a0110024401e00ce056028813c092038014009203001000780237e078038013c08003f81cc0e003e9403c819e0be05782a814409204201c40ca03801800a7c81c80cf05f02bc1540a60510248109cb0dda12807202dc15e0a70388198070030014dc01e008003881b80c204902080a7ab1c0caa812c09401c40d406601e00e006002d014df81e00ce04001fc0e607001f76a3961abc2e00e607202000e2064028013c0600298c01840aa0380100064011d00dda07f037819005f7e04001fc0e206702f00f806fac41e0070afc09201b806402e00a0025c0100071037019c0c20490186b103501980c92e03881b807c03701780a401da00c905802b41440a0049024411d0007f03e81cc0dc06c01f00f2000e206e03601a006e02f0148092aa00a403200a004f57358eb1011eb1009f602ec15a0aa0548247ab1c0c2f808003e81c40cc05c01df5638181f40e206d033554088014006002f0100074022008aa807d0388184078030016809004001d008ff038013809803f018002be40e606682f015a0a905102474015a0a9051028013e092048df010007d038816c09a03bf906482dc15e0a905202225c07103700f806e02f01500a71a02b8150037013f5638185f00fe07d03881bc0778d015c0ac01d80aebf02400217401820a2050824803c01c,0x1a6919df196f18be187f180f17821743169c1645159e15201479144713a012b8125f11e21199113510dc10ac10300f890eef0e3d0dcc0d1a0c9d0c030b920aeb0a8709e00989093d08d908b4085b07f707c5076106f1068e061e05df05c705af0597054e04db048f041c038f033902d60273021c01c60162012300bd007e00590000) else (0xb7054828013a099043c700b804100e80680337401f809c03e00739f83f81e007e03874107802400e0010ba409c0480070021920b704f827413374813c09000f0042e9027813001e00c7c83941600a905376a03501980c8013f906a8280132096aaa0fe05701f805d74019809802600639f83f01e007c0385d0066027009801cb0054828c132091ec06082b41520a3e806082b41520a6ba00e004e01800397401440900085d0051027803d74014409c00e703011cb815c072037019007c03701800bc05a0120070012fc0fe04001fc0fa06e03201780a803e01b8088025ac4aa811e06a01780a803e010007c03a00e0027903781a80cf05f028814009f04c823810801e8c82000fa07a03600f00700300148098011e40d4067830417c0a204f8274124084aa8110042014009e04501800800220088003881b80d805001f00c005e0260074001fc0e206702f014007c030017803a000fa07a03a01840b805802800f0041c40b8050026812805a02000e806b781ae0be05d828814009f0470212000fa07a03081540a003c0100066f812c04001f40e206f03580c005b0007f03881ac0bc05001f00c00577408003d010407603701800a8041a80cf06082f813e0960490246fc08003f81f40ce03b01b80befc08003f81f40ec06e01f00eec007d03881840b00500100077f81f40e206102f0134076020b002000fa06102f016004001de407002a00d406603201800516004001fc0c20580278124041f40e8071030817809a03c0104780bc03b010007c02c00ebe02000fe07d03a0134077b60be05e02ec1640aa01d7142000f9073836017c0b805b82cbf81e00ba05b02780fa07002080c005402000f7141f80f907803341820ac0300104060020cd06283041600a905102801240910470223e417c0bb05b82c015e0a9051027c12408401b7903901c00c506082f81700b0057828813c09204882100c003a01b00a003dabcaa80e003f81f40e807103601a00c005402080f806002f010007c009d58d5e0fe072038010007f03e81c40c806002a013c09203e0185c010007103701b00920450187903801a80cf06082b8144092042018006c02e00f0063e81c00c105f02a812006001d00d8021e40e4067830417c0af0548288124084,0x19a4195b191118d218931854181517d9179a175b171f16e016a41665162615e715a8156c153014f414b514831451141f1407136212bd1223118c1101108410040f870f0a0e8d0e1e0dae0d3e0ccd0c5d0bed0b8a0b260ac20a5e09fc0998093508d1086f081807c1076b06fa066305d8054e04b703c502dd020f01ab00fa007d0000))) else (if page < 23 then (if page < 22 then (0x1c00cf05f027c13209703000e806dd00bb05c02b41520a4049024410d5c07f02780c005e02a010007c0359e0cd06082a414409f04902462208003e818409a0300168046aa01f40e204d0180074032011bf00f907382e016e0b005680a38013809203501980c806000e5f025808003e81ac076030016df010007f03e819408a03c01dd54088013c0920300168080023fc0fa06102f01540a003b0104780fe06102080dc03e01900779036c19e0c105f027c13a08eaa81100278114060020008803fc81a80cf05f028013e09a0475f025807d03d01c408202d0157d03a01c40dc06102680f00616003e81c40c20570268082e0080038819c0a002f014df80fe07d038816c09e03eb001fc0fa06102781340415541e40f004f02480e001e9601b006002d01200740232c036013407802d01480473015006a0330190098028f006401c00d40660320122aa83801580a204901800599c0cc03501980c804e0265f00fe07d03a01c40d603cbf01fc0fa06e02f01040771c01d808003a014008802ef807f03e81840aa03c01ddc00fe07103601a008202fbe02000fe07d03a01b00777e04001fc0f406701b80bef808003e81b00c205b01dcb00d804101780b404800cb801f40e2068028010405b5541f80e004901f00c17c03e81e80e2061026f803381900610288046aa83f013c09203e007aaa83c01980a203801335783800fe05f02a007eaa83f814409e03f007aaa838014409e030007bac19a0b005682901175541c00a80510180051760b0056829013a08bf906b833c1920b704ffc83d01ce0d806482deaa83f81c00a203f0182aa83f81980a203f0133e41ae0bb05b827c06dc08d5e06102f815003fd00c906082a4148091be01fc0fa06102a80eff01e00c1056828c1232c03e819406002d0154600b004100e806402d7c04001f40f4065016c700fa0550100074035f20c90548298148088,0x1595152514b5144513e2137e131812b2124f11eb1187112110bf105b0ff80f920f2f0ecb0e690e120dbb0d640d0d0cb40c5d0c060bb00b5a0b010aab0a5409fd09a6094f08f808a1084a07f3079c074506f906af0666061a05ce0582053604ea04a10455040c03c3037a032e02e20299024d020401ba0171012700dd009300490000) else (0x1f40e2068028013408203e01e00e0060020e807303041700b605702b41520a4cb812c07d02f81780b205601f409a03a0180033f815c09e03f010407e03bfe07c83dc1c80d406603041780a204f02480fc04c02080ffb51abc0fe07103781935885f810007f03e81b80c805e02b80fa5c0fc07c83c01a80cc06403141820bc05802b415206e01f00c005fabc1fc071037819005fc507f0330190071037813005ff80ba04e01f008203dfa074038817009a04101f00a4041dc0eb06082f815e0ad0476af07f01c40de064027f1507f03f00f8071037813ff81e40f00510278124070037819009e01eb881900a004f026012008a03801800a4040019008ca41fc0ce06602000fa07103781b00d004c01f80f0061fc0ce06601c40de0640265f010007d03a01c40b804d020f102680f005a02901000640230007c83601a20c906282e0140099a082d80fe07103380f807003701800a7f01e40cc064830417c08003f81f00e204c02080f806e03001780a4040019008d001f80c805602000e204802080f80600290107f03f019009204802000f8071026812005e0290107e033015804c02080f7f01e00ea072033018a0bc05d02b815a085fe06402e813c04802080fff81980ba04f013008203fe283e41e40d405f02f01760b705702b013e09204500ebe41e40e406a02f81780bb05c02dc1620af051027c12403a01b6602d813c07f026010407ff20f707903901a80be05e02ec16e0af0510248075980ba04f01fc09804101fff033015c098026010407e018fe06602e815c04c02080fff81980ae04f013008203ffe06602b809804101f807fab1c0c1cc0e40330192200c104e826813209601800800300110077f03f01d80ea05f02f01760b005682a8075f808003f81f40e807101d80bc05a024aa811004802100a004901780b4040011e0617e0be03c80fe07d038817807c03b8003f81e80c2057028012407c03701075638185c010007d03881b80a0049018702357858010006102f014009a02000cf802000fa07103701a007002d0148022a00d005001800a404802000c804401d4104001c40dc06102f013408a0300104001c40dc06c02800f006002d0120033c81a80cf05f02bc14009f04d024bf81f40f407102680f005a02900ed001b80c005e01f00c8050022008e206c02680f005a0290100044011550100071032814007803801680a62208003f81b80ae03e010007c01df40e206102f014009a02000e8033b51abc2e008003f81c409a029008f141f20eb06a02ec16e0ad04f824a000fa07403081780b605001d8082aa04a007003001480980480110057102780f805e02a010004401c008,0x1e1d1d941d241c8a1c341b761b2a1aaa19d11985192118d81869181317c7176e16e4163f158d153714d3147114001382128311eb114710fe1074101e0fc80f160e4b0df50d510cfb0c980c420bec0b960b4a0abf0a3509b8093808b8083b07bb073b06be064105c3054604d6046703f80389031602a5023601c3015200e2006f0000)) else (if page < 24 then (0x6b104001fc0fa07103701840a804902280c0041d58e0617004001f40e206e02800c0053e40e406782f81760b00578288124084f2072033c1820be05802bc15a0a20490212820f207803801a80ce06082f81740a2049021010007f03e81c00dc064030815007d4107903c01c00d4067030417c0a2049024010808003f81f40e006f03201840bc054024811407c020e285f817408003f81f40dc06402f015009804802080fb8a83f81f80ce03f81f00e206f03268706701fc0e206f0327141f20f206682f81780bb05c02dc1600af0510248075d00e046af03f81ec0ee06402a00efa01abc2fc08003f81f40c806102a00f805fac438a17e0be02000fe07d03881840bc04101f00dc06002f0105f817c0bc05d82e016e0a2049021010007f037017807c03a01b756381850410007f03e81c40de06102c8114078030e2828813c07f030817c0a804c0246af07902000fe07d03a81c40dc061024811408203e0180083ab1c0cd5e55407002000fe07d03881900a803e01d80c005e01f0024e817407f03e80f807803b01900ab8a10007f03e41e00d806682f01700b205702480fc07002080fefc17c07903c01c00d406082f814409204202000fe07d03981c007dd00d5e17e04001fc0fa06e03201840a803ec680b605702a004fc08d5e16006a02000fe07d03081500a00490228083c010007103701a00c204902080f80600290100023b51abc10007f03881b80c805e02800f8076030017803b8a83f81f80ae03f81f00e206f0326b10e285f010007f03e81c40d406602b00f25807d03880f006002d01500a78119741a80c804001f40c20540280114082037018008003fe40f005b01fc0e006102f815006dbb038a14105d02000fe07d02a00f807803700ff5638185c010007d038814008a03001780a77601840be05400fd5408802000c205e02c012407c030010007c022004e046af0b002000fe06102c014008a020fc078038010207f03801077601fc0c205f02a74035785f810007f03e81b80c805e02a00fbf81f80e004081c40837402000c105f02e015a0a200e0043f816c0ae03f01c40de06401b70235785f82c008003f81b80c205e02c011407c0370106b103f81f40e206e03081780b004502080f80600290107f03f01f20f006082f815e0a3f207203801820be05782b414409204201fc0e206f0320183b51abc1e007f03881900c205802a01240820290107560e285041fc0b604f02000fe07d03881840b004c02400f807803801b80c005e0290105f82c00fe04001fc0fa06e03201840bc05802280f806e022010004bf81740b604f01f808203ffe05d02d815c07e02080fff81c00b6057018008203fc6c0b605701fc08203ffa071037014009204101f00a4041f20e406d830417c0bb05b828813e096020fe02e815c07f03e010407fb60c105f02dc13e0990477f03801740ae03f018008203ff003e81c40dc061024810407c0290107f03f015c09e03e010407fb60c105f02f01760b205501076c1820be05e02ec1640ad0458107f01f20f007083040820300107d03a01c40dc05c0280134082030,0x2317227d21fd218020f61fe91ea81df61d831d371c851c121b851ab719eb194418d31812173716c615fa15211494145513ae130a125611e3115610f210310fc10f270e9a0e5b0db40d340cde0c9f0c120bc90b560af30a3f098b0928086a07c306a705ce0578052204cc048004110387033102db027801fb01a5014200d2006f0000) else (0x74037698d038a0f907803901a80c806283041700ae056028812408404001fc0fa07003081540a004c024011408203e01e00c005e020f9078038019a0c806082b815209204001fc0fa07002a01400900410180083a01abc1e00c805d02000fe07d03801840a804802080c005e02d0107c83c019a0c806082b415209204001fc0fa070030812008203e0180083f81f80f907803341900c105702480fe04902080c0041e00cd06082d81520a204902440e004e02080e6e8046019e0cd06082a414409204882100c204901c00dfe41d60d406082ec16e0ae056027c124041f907382f816e0b205480dba083c81e00e0056024010007f03d01c00c2050024811407c02000f803bf81f80f907803341900c104901c40820300107f03e419a0c806082dc15e0a9051024809004101feaf0b803f8100071036014008a030017fc83c81c80c105b82bc1520a20490238108036fc07c83c81e00e4066830415e0ad054fc83341820bb05b82c015e0a204901040759781f20be05b82c015e0ac054828812408401d00d805801ed6213b04001fc0fa06e03201840a004501f00838a14107c830416c0ae05482000fe07d03881b80c8061028013009003e0180082c008003081540a00450105f80be03041580a204001f40e807103701840a003c0180090031ac42fc16004001fc0fa06e03201840a805001f00835897401820b705102000fe07d03b01b80da06102a014008203e0180082e803701820a20460070031c08d5e17e0b002000fe06e03081500a004902280f80418d02740ba05702b00fe07d01f00f0076032fe057028c0fe07103781933c19a0c105802a414409d04902441090007f03e81c409204502080ec05e02dce05701fc0e206f0327c83c81c80cd05e02ec1700b005682a41440920425d02000fe07d02080ec06e0300150083ab1c0cba00c1051028412408003f81f40e204902080f806002000f7002e815c07f030010407ffc0fc07c83c019a0c806082a01240410180083811abc2c008003e81840a004f0100067b51abc2e008003e81c40dc05001800a6e8058019a0bb051027c10007d030817809e0490228083c81dc0e405f02ec1600af051024811c084c680b6057010407fbb00c205f02a013f76058010007d03081780a80500248114041c54d860fe07c83c81e00d405f02dc15c0a0049021010007e038018409204101f80d8040004c680ae051027808203ff206a033c17c0b7051028013e0920427f033815c07e03881bc0c9d001c007103781900c002fe7c71503f81bc09fd002fc16006702d810007f03e81b80c806102a012407c020,0x1d8f1be41af21a171932188117ea173616ac1656156e14d7143313b3131c129f1215115410ba0fba0f630e950dee0d060cad0bf90b6c0b160a990a1c09d3092f08b207d7078106ea066a05ea053604ac046d042e03a10278022c01af0159010000c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1585 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8729 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x1000000000000000000002000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000002010010001001220100500400040011a0010002002111225001800100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8730 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8730 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8730 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8730 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8730 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8730 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8730 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8730 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8730 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8730 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8730 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8730 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8730 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8730 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8730 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8730 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8730 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8730 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8730 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8730 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8730 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8730 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8730 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8730 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 49, refAt (1536+i.val)<8730 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1585) : refAt i<8730 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8730, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1585) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8730, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1585
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x750042c089c010b09d70042c180c010b07350042c080c010b05f90042c3144010b061b0042c314c010b03bb0042c2ef4010b07310042c303c010b00f30042c03c4010b00f90042c07dc010b09610042c27cc010b02f10042c27f40a8100378203800de109e00378157800de055a00378115800de017200378046800de019200378048800de0a8200378178800de03e2003784fe800de18560037819d800de06ce003782c1800de0ac2003783d2800de00be005a8015c00ac006f030f001bc101c006f0405001bc29e4006f0905001bc1b44006f0677001bc19cc006f066f001bc19ac006f0667001bc1ab4006f0663001bc1a44006f084f001bc0abc006f02ad001bc08a4006f0073001bc223c006f058b001bc01d4006f0071001bc063c006f022b001bc00b4006f005b001bc15bc006f0573001bc160c006f0739001bc0cec006f09e7001bc00dc010b09fd0042c1504010b09f30042c3044010b06cf0042c021402870c0f00a1c03fc016100378178800de16520037846f800de006e014383d68050e0b8607ae8016c0c3c005b04070016c1014005b0a790016c2414005b06d10016c19dc005b06730016c19bc005b066b0016c199c005b06ad0016c198c005b06910016c0174005b00fb0016c303c005b0c110016c2ef4005b05410016c0eec005b0af90016c2ca405e1001d842780076055e001d8156800760452001d803980076111e001d82c58007614f2001d84828007600e2001d80c780076080e001d81158007613ae001d8301800760c0e001d80f6800760bea001d84af80076184a001d813d8007609ee001d800e800b6099e002d82bf800b60ace002d8518800b600b6002d80a7800b602a2002d8035800b613ce002d844a800b60052002d80a1800fa003b0603000ec213c003b09d7000ec0abc003b02ad000ec08a4003b022b000ec181c003b0407000ec07b4003b0c25000ec13dc003b05f5000ec0c3c003b0405000ec29e4003b0905000ec1b44003b0677000ec19cc003b066f000ec19ac003b0667000ec1ab4003b0663000ec1a44003b0075000ec09e4003b0af3000ec186c003b0993000ec1b24003b0aa1000ec0bc4003b0825000ec18b4003b0689000ec0324003b0367000ec208c003b001b000ec2744003b00db000ec0cec003b001d053e4009e14f2002784828009e0da20027833b8009e0ce6002783378009e109e002781578009e055a002781148009e0a2e002780398009e111e002781138009e00e2002784418009e00ea0027824c8009e080e002782a28009e0456002784eb8009e0c06002781428009e009a002780238009e1826002786058009e181a0027827b8009e15260027810b8009e043a002780df8009e0bf2002783ba82f62002b0c4d000ac26dc002b0c1d000ac213c002b02af000ac0ab4002b022b000ac08a4002b0227000ac0a2c002b0b83000ac275c002b0bb7000ac3164002b050d000ac24e4002b0513000ac0c14002b03e3000ac1454002b03e1000ac11ec002b093b000ac1b44002b0683000ac162c002b0053000ac19bc002b068f000ac19ac002b0667000ac1ab4002b0663000ac1a44002b0c5b000ac1144002b0c5f000ac0a34002b00150013c1654004f05930013c01f4004f007f0013c26ec004f00270016c00b402bf087b00afc15fc02bf005b00afc01a402bf0a4f00afc1cc402bf08df00afc1b3c02bf094900afc0b6c02bf0af90284400b60c0a002d8317800b608f6002d8029800b607c6002d8427800b613ae002d8301800b60e6a002d8101800b60bf2002d8628800b60c36002d8629800b60732002d8073800b60f9a002d80c482f92004f00530013c162c004f04d30013c00ac004f0abf0013c05a4004f01670013c016c004f056905ed4005608f6001580298005618b60015822880056060a001581f18005607c2001584db8005605160015842780056127600158337800560cd600158333800560d5a00158331800560d22001584eb800560a2600158341800560d1e0015839d800560b160015849c80056055e0015815680056002a0027843d8009e0afe0027802d8009e00ce002780358009e02d2002780c28009e17d2002782d98009e0b6e002782da8009e0102002785448009e150a002783e08009e0dca002780168009e0296002781348009e052a0027806d8009e0dfe002784308009e1866002780138057e002e015f80a0800f2002b028b000ac213c002b0939000ac11ec002b09d7000ac144c002b0683000ac1a3c002b0053000ac316c002b0451000ac3174002b0605000ac18bc002b073b000ac2564002b02af000ac0ab4002b0227000ac1a5c002b0305000ac0f8c002b03e1000ac26dc002b093b000ac19bc002b066b000ac199c002b06ad000ac198c002b0691000ac162c002b0229000ac180c002b0735000ac080c002b05f9000ac3144002b061b000ac314c002b0399000ac005402bf05b300afc16dc02bf05b500afc020402bf073100afc318402bf005b00afc160c02bf032900afc057c06af016301abc056c06af07c101abc0b6c06af026904134057e150a015f83728057e0556015f80a58057e01b6015f80fe8057e0d36015f80db80d5a02b7032900adc057c02b7015b03dbc058c0f6f07b903dbc1edc15a30ad10597c09b4165f026f0597c2cbc06ad0c6180318318600ce0c6183db8318615120c6181378318604f60200800ac213c002b0735000ac1cec002b028b000ac24e4002b0959000ac014c002b058b000ac1b44002b03e3000ac0abc002b02ad000ac08ac002b09bb000ac2fa4002b0185000ac05fc002b0181000ac016c002b0583000ac0ca4002b01f7000ac005418c3000f0630c142418c309fd016d407de0f7201f783e9807de04da01f7813b807da18bf050d062fc11ec18bf0053062fc316c18bf084f062fc275c18bf0513062fc1a0c18bf068f062fc26dc18bf028b062fc24ec18bf066f062fc162c18bf0939062fc1b4418bf03e3062fc0abc18bf02ad062fc08ac18bf0229062fc089c18bf0603062fc318418bd) (ReplayFast.packedGroup 3 0x2780ee8009e03720780800ec1284003b0391000ec2324188d0015862680056183a0015842780056055e00158156800560456001585c180056002a001d82a2800760a2e001d82a5800760932001d80c78007600e2001d82c580076004e001d800e800ae08da002b801b800ae005a002b802d800ae0056008582bf8133a0057058b0015c063c0057084f0015c0ab4005702af0015c08ac005704990015c01c40057001d0015c11b4005700370015c00b40057005b0015c160c0057033b0015c00ac010b04f70042c0c3c010b04070042c1014010b0a790042c2414010b06d10042c19dc010b06730042c19bc010b066b0042c199c010b06ad0042c198c010b06910042c08a4010b00730042c223c010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2783388009e0456002781428009e00aa002780258009e00a2002785d38009e14020027800e8009e1886002782208009e1786002781c38009e0d760027817c8009e07a20027825f8009e1192002783338009e182e002783568009e01e2002783318009e0d22002785758009e14ae002780e08009e1422002784fb8009e0e1e002781238009e0492) (ReplayFast.packedGroup 1 0x2784278009e055a002781578009e00e2002785c18009e176e002784eb8009e0452002786228009e1426002780f48009e136e0027833c8009e0cea))))
def a0 : List (Nat × Nat) := [(10,0x7f03f01f20f006683201820ae0490104060020), (14,0x3e41e40f007203041740af054828812408403800e806c01e), (19,0xfe07e03e41e00cd06082bc15209203f81f40e004902080fc060020), (27,0xfe07803341820a904902000fc070030814409204101f00f0060020), (173,0x17d0780320182070036017809003e01800b404802000f806002200e), (251,0x4b823c0be05c02dc16406e02f00f806c030017808003e00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4d0015c0054005700270015c162c0057084f0015c0ab4005702af0015c01c400570b830015c2edc005701e90015c08ac005709d70015c00ac005f05df0017c1784005f03ff0017c22e4005f086b0017c21a4005f06830017c297c005f020d0017c0824005f0ad30017c1a3c005f09dd0017c0f4c005f085d0017c2f0400b5002b860e800ae189a002b800a800ae004e002b82c5800ae109e002b8156800ae055e002b8039800ae00e2002b85c1800ae176e002b84eb800ae0452002b8622800ae1426002b80f4800ae0456002b8113800ae01e6002b8015800be0c8e002f801780216051a0085805c80216100a0085862b8021604220085802d802161402008583978021605460bf68017c213c005f02af0017c0ab4005f022b0017c191c005f058b0017c01cc005f00710017c07a4005f02290017c089c005f002f0042c15fc010b008500a8c016c02a3020d00a8c2be402a3072f00a8c0a8c17ed002f801781282010b058b0042c213c010b02ad0042c0abc010b00730042c01c4010b022b0042c089c010b057f0042c016c010b005f0042c03ec010b01850042c2734010b06830042c1a3c010b073b0042c2f44010b06770042c19cc010b066f0042c19ac010b06670042c2954010b0c550042c2f04010b08850042c238c1801002f82c5800be109e002f8156800be055e002f8039800be00e2002f8113800be10f6002f8265800be0cde002f8341800be0ce6002f8347800be0cee002f839d800be17a2002f807d800be0312002f802d800be122a0c568015c2e0c0057084f0015c0abc005702ad0015c089c005702290015c08ac00570c1d0015c3134005700150015c275c00570c450015c284c00570bb70015c009c005700f30015c162c005706030015c00ac005f00b90017c0324005f02d10017c295c005f07330017c29dc005f02e90017c199c005f057f0017c1cec005f0a010017c19ac005f005b0017c084c005f066f0017c03ec005f01690017c0614005f06730017c24c40ced002b85c1800ae109e002b8157800ae055a002b8113800ae0452002b8115800ae183a002b8626800ae002a002b84eb800ae188a002b8509800ae176e002b8013800ae01e6002b82c5800ae00e6002b8038800ae03d2002b8015800be041a002f8464800be1402002f8397800be0546002f85fb800be00b6002f82b7800be0ae6002f82bf800be10f6002f8220800be1786002f8250800be0996002f8337800be160a002f839c800be0d06002f8339800be0d1e002f8042819da00570b830015c213c005702af0015c0ab4005702270015c08a40057022b0015c307400570c4d0015c0054005709d70015c311400570a130015c2edc005700270015c03cc005700710015c050c0057002b0017c21f4005f04a10017c13cc005f03910017c2f14005f06830017c1a3c0e75002b85c1800ae176e002b8079800ae0b16002b8427800ae055a002b8157800ae00ea002b8039800ae00e2002b84db800ae0cf2002b833a800ae0ce2002b8336800ae0cd2002b84eb800ae0c06002b80a6800ae0056002f8500800be0426002f80a8800be01be002f8070800be01ce002f85e1800be14e2002f850a800be15a6002f81db800be06da002f8179800be0afe002f83fd800be005e015f80358057e00da015f84e981b1202a3014d00a8c162c02a302ad00a8c0abc02a3007300a8c01c402a30bb700a8c275c02a3008900a8c15fc02a30c2300a8c2c9402a3005b00a8c158c02a3002f00a8c01b402a300fb00a8c05a402a3018500a8c215402a3090700a8c20e402a309cd00a8c157c02a3013f036240226136e0089833c802260cea008983388022610f60089835d8022609960089817c8022607a20089839980226070e00898337802260cce00898341802260ce600898356802260d1e0089833b802260cc60089839d802260d220089842b8022601e209608015c05340057058b0015c213c005702ad0015c0abc005700730015c01c400570b830015c2edc005709b70015c275c005706030015c25dc0057002b0044c084c0113008900a8c15fc02a30c2300a8c2c9402a3005b00a8c158c02a3002f00a8c01b402a300fb00a8c05a402a3018500a8c215402a3090700a8c20e402a309c100a8c157c02a3013f03624022610f600898265802260e66008981c380226097e00898337802260d0600898008802260ce6008983478022601120151833b80546031209148015c26dc005709770015c00ac02a3002d00a8c15fc02a3073300a8c0e1c02a30011025f4050e08d2014384448050e06f2014382208050e0d06014383358050e0d1e014383378050e0e760bc48079c213c01e709d70079c082401e707350079c311c01e70a010079c09ac01e708c90079c191c0057002b0079c02e401e700c90174400ae109e002b8156800ae055e002b8038800ae00e6002b84db800ae12ee002b8015803ce01e60143843e8050e09e6014382738050e0ce6014383418050e0cee014383478050e0da20143839d8050e11c60143842b8050e03120bb28079c26dc01e709770079c213c01e702ad0079c0abc01e700750079c01cc01e700710079c053401e7002d0079c15bc01e705730079c1ce401e70b050079c03cc02870a5700a1c29dc0287066700a1c02140287066b00a1c19dc028706730337403ce136e00f384bb803ce01e6014381d68050e139e014385b08050e02f60ac28079c053401e70c4f0079c021401e708850079c022401e700f300a1c0624028700f100a1c228402870a1d00a1c20e4028709c100a1c234c028708d500a1c157c028705a1048840226181e008985108022611c6008980448050e1586014380c3802c2010b073b0042c1b44010b08570042c2184010b07130042c0624010b013d041c400b60b16002d8427800b6055a002d8157800b600e6002d8038800b600b6002d85fa82022005704690015c2224005704490015c1184005706830015c19ac005700b90015c1a3c0057066f0015c1cec005706730015c19dc005708570015c06241229) (ReplayFast.packedGroup 4 0x9e109e002781568009e055e002780398009e00e2002785c18009e189a002785db8009e13ae002781148009e183a0027800a8009e188a002785098009e03d2002784db8009e0456002781138009e0c0600278013800ae0056002d8317800b6040a002d8302800b6174e002d8500800b617da002d8017800b612ee002d8016802160c8e0085839780216054600858064802160afe0085862b80216017200848064c162c0193005b0064c2024019300fb0064c0614019305d50064c30040193068303474021610f600858265802160cde00858341802160ce600858347802160cee0085839d80216118a008580c482eca005b002d0042c02e4010b00c90174400be109e002f8157800be055a002f8115800be0452002f8102800be1402002f82c5800be00e6002f8038800be03d2002f8113800be1192002f8397800be0546002f8017802160afe0085802d8021601f6008580b480216030a008586008021617ae0085834181a3a005f09b70017c19e4005f06750017c19c4005f087b0017c2f0c005f06bb0017c132c005f04bf0017c19bc005f06670017c1a0c005f0c170017c19cc005f068f0017c0624005f0bb3033b400b60b16002d8427800b6055a002d8157800b600e6002d8038800b6136e002d80a1800b612ee002d8044800b60afe002d802d800b6005a002f807d800be030a002f85fa800be0baa002f8600800be0d06068e8015c30740057))
def a1 : List (Nat × Nat) := [(19,0x1fc0fc07c83c019a0c806082480fe07d0248104060020), (68,0xf2078035016c0a204f024812008003e81c00c205e02a014009204501b00c005a020), (161,0x1e40f006a032016c0ac04f02000fa07003081500a004502080c0058020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2580738009609f600258146800960e820025822680096004a015581ca8055605ae015580f7805560ee2015580e08055603460155813381d9202a3058b00a8c2b7402a3010f00a8c030402a3057300a8c312402a30135002d403ce0b1600f3843b803ce084200f3834a803ce0b0200f38426803ce117600f38404803ce030a00f385d4803ce029600f383de803ce0b3a08be8064c0474019300530064c21dc019306770064c1b44019304fd0064c108c019306ab0064c143c019300790064c043c0193084d0064c1a0c019301350064c05a4019306e70064c2efc019301030064c0274019306e30064c05240ef1008781578021e055a0087838a8021e08ee0087843c8021e08f20087823f8021e08fa0087803c8021e01b20087803b8021e0cde008780608021e0d06008783438021e0cf2008783888021e1176008784a88021e17fa0087809d818ea010b0bb10042c0abc010b02ad0042c01bc010b00710042c01cc010b088b0042c009c010b00530042c2db4010b00850043c10bc010f052b0043c19fc010f01070043c2f3c010f009505d14021600a60085801b8021617fe008585c5802160d2a00858443802160ce600858337819aa006f088b001bc1b44006f0529001bc10ac006f06ab001bc1a0c006f0107001bc2e54006f084d001bc0244006f0065001bc04d4006f0771001bc281c006f002504cd4009e090a002782448009e09160027843c8009e0d06002783378009e0ce60027834a8009e0e22002784a882ffa002b084f000ac275c002b02af000ac0ab4002b0229000ac08ac002b0c1d000ac3134002b00150013c3114004f0a130013c009c006f0517001bc29e4006f054b001bc101c006f046d001bc01c4006f0905001bc162c006f018f001bc0214006f00370043c021c019304cf0064c15fc0193005b0064c03ec01930c0f0064c304401930bbd0064c1504019303bb0064c08341401008781878021e080e008782028021e14f2008784828021e0da20087833b8021e0ce6008783378021e0cd6008783338021e0d5a008783318021e0d22008780c78021e109e008781568021e055e008780388021e13ae008781048021e0056008785008021e1192008783238021e0a82008781dd8021e05e2008786088021e12c2008780788303a010b030f0042c101c010b04050042c29e4010b09050042c1b44010b06770042c19cc010b066f0042c19ac010b06670042c1ab4010b06630042c1a44010b018f0042c213c010b02ad0042c0abc010b00710042c07a4010b022b0042c08a4010b09d70042c0a14010b0a010042c1504010b00b90042c3044010b0c0f0042c03c4010b0aeb0042c0bc4010b06470042c00ac010b04cf0042c0114010b004f0042c13dc010b03bb0042c0704010b0a110042c2014010b070f0042c091c010b02490042c0774010b01b903c0400ae109e002b84eb800ae0e6a0c468013c213c004f09d70013c0abc004f02ad0013c08a4004f0c1d0013c0054004f0c450013c284c004f01e90013c3134004f09b70013c08ac004f028b0013c2e0c004f0bb70013c009c005709390015c144c005703050015c0f8c005705150015c0f840057093b0015c1144005706830015c162c0057066f0015c1a3c0057066b0015c1cec005706670015c1ab4005706630015c1a440057002b0042c0214010f04ab0043c15fc010f005b0043c019c010f00fb0043c05a4010f01850043c021c019304d30064c081401930bfb0064c1424019300e30064c032401e702a30079c305401e708c90079c191c01e7002d01cc4032601c600c985d580326121a00c983de80326028200c982c982182005b05090016c0b6c005b0aad00164021e0b16008785778021e15da008785468021e1596008784ac8021e027e08388042c0c14010b03e30042c0f84010b09b70042c0a2c010b084f0042c24ec010b066f0042c19ac010b06670042c1ab4010b06630042c1a44010b09d70042c144c010b06830042c1a3c010b058b0042c24e4010b01e90042c0abc010b02ad0042c08ac010b02290042c0824010b07350042c311c010b0a010042c09ac010b08c90042c191c010b05090042c0e64010b09770042c0b6c010b0aad0042c00b4010b005b0042c15bc010b05730042c160c010b00850043c310c09a500858556802160e7600858574802160e72008585828021610c200858017802160b66008580ad82bb2005f05090017c1b44005f08e30017c2ecc005f0acb0017c061c005f00870058400b600ba002d846c827a2005703e30015c014400570c4b02554009e1706002786268009e176e002784278009e13ae002781578009e055a002781148009e183a0027800a8009e188a002785098009e03d2002781158009e00e2002780398009e111e00278013800ae14c6002b8201800ae08d6002b8482800ae0b0e002b85da800ae0056002d8016800be0c5e002f8102800be17f6002f8621800be0a7e002f8266800be1806002f82bf800be1012002f802d800be01f6002f8379800be1442002f82d2800be019e08948016c07a4005b002b0016c213c005b02ad0016c0abc005b00710016c298c005b09050016c2ed4005b05870016c01cc005b088f0016c2e0c005b0bb70016c13d4005b002d0017c1334005f057f0017c159c005f005b0017c01ac005f006d0017c03ec005f01850017c1bcc005f08c30017c2254005f073d0017c0504005f01550017c1ef4005f003f0017c170c13cd002d80f4800b60056002d8186800b60806002d8200800b614c6002d8482800b60da2002d833b800b60ce6002d8337800b60cd6002d8333800b60d5a002d8331800b60d22002d8427800b6055a002d8157800b600e6002d8447800b600ea002d8038800b61706002d85db800b613ae002d8104800b60e6a002d8623800b61402002d8135800b61192002d8323800b60a7e002d81dc800b605de002d8601800b615d6002d84fa800b6161a002d845482252005704030015c0a14005700550015c012c005700510015c0ee4005704f50015c283c0999) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15385a68054e12b20153858d8054e0caa015385a78054e0506015382c28054e0e3a0153826a8054e0386015380648054e0f76015383de8054e0246015382568054e0406015382fc8054e17ca015382ed8054e0bde09008091c1b44024709b90091c0504024707130091c054c10c100f3839a803ce04060be48064c0304019301890064c062c0193063b0064c028c18910025808e8009600a60025843b800960cee0025842780096055e00258156800960b16002580648009602a200258210800960a020025834a8009601e600258426800960d0600258388800960b2a002582ec800960b26002580328009601f6002580b4800960dca002585d480096107a002583e580096022200258091800961336) (ReplayFast.packedGroup 2 0x961706002585d880096002a002584278009613ae0025815780096055a0025830180096010a0025843b800960cee002580438009600a60025808e80096004a0153833f8054e114e015383838054e0a06015382128054e0a32015384668054e0d0a0153803c8054e00ee))))
def a2 : List (Nat × Nat) := [(10,0x3f81f80f907803341900c10490104060020), (18,0x1fc0fc07c83c01900c105702a012407f0388104060020), (19,0x7e03c81c00cc05702000fe071032015009804902280c005c020), (21,0x3e41c80c105b82bc1520a20490238108041), (22,0x2aa05041e00ce06402400e006102f012008a03e01800b404001f), (23,0xe806af078033819008003f81f40e006a03201780ae054028012007c00e), (27,0xf2070033015008003e81c40dc060026012408a04101f00c005e020), (100,0x35785fc1fc08003881840bc04d02280c005e020), (121,0xe285f81820bc05d82e016e0a2049021010007f037017807c03a), (145,0xe8070235785f810007f03d81dc0e206402f015007c037), (168,0xd5e0fe04001f40e206e030813408a04101f00c005e020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f82bd8057e1322015f83e08113a02b7087700adc19dc02b7084f00adc0abc02b702ad00adc13f402b7007700adc11e402b7007900adc014c02b709d700adc143c02b7068300adc055402b7008500adc2a9c02b7039700adc25bc02b7067900adc1a1c02b7066f00adc047402b7030300adc22c402b7058b00adc180c02b7073500adc082c02b7015b00afc177402bf023100afc08bc02bf015f00c3c18bc030f060500c3c17e4030f0b4300c3c3144030f0b07030d4057e12c6015f85538057e1102015f838b8057e029a015f85158057e054e015f82cf8057e1232015f83548057e131e015f82d48057e035e015f80b38057e0082015f81408276202b7087700adc19dc02b7084f00adc0abc02b702ad00adc13f402b7007700adc01e402b7005300adc055402b7008500adc2a9c02b7039700adc082c02b7096300adc141c02b7029700adc043c02b706d100adc1aac02b708b100adc162c02b7071b00adc207402b7032700adc160c02b7005b00adc04d402b7016900adc312402b7096700adc027402b702d900adc227c02b701c100adc1c5c02b7075b00adc1d6402b701ad031f40556021e015582c580556030a015580c580556031a0155802d805561892015582b980556013a06e48042c1b44010b06ab0042c195c010b01550042c05240dc5002785c18009e17620027800a8009e109e002784eb8009e055e002781568009e00de002780388009e00e6002784458009e004e008583688021600a60085808e80216010a015b833f8056e0e0e015b829a8056e119a015b83428056e018e015b84ac8056e010e015b83dd8056e1862015b809d8056e140e015b84d98056e0b8a07128042c213c010b02ad0042c275c010b0b830042c0054010b0bb10042c0abc010b00710042c01bc010b00730042c009c010b011d0042c014c010b088b0042c0094010b06030042c162c010b008500adc031c02b70bff00adc2f7c02b7069500adc19cc02b7066f00adc19ac02b7066700adc056c02bf029700afc037c02bf00e100afc039c02bf00e300afc256402bf086d00afc219402bf0a5100afc295402bf015f00c3c2994030f097b00c3c05ec030f087b00c3c15fc030f005b00c3c04d4030f018500c3c2554030f06d50341405ee0352017b840e805ee10a2071a80afc162c02bf00d100afc160c02bf005b00afc017c02bf013500afc05a402bf018500afc244c02bf09b300afc2b1402bf06d503624056e0cde015b83358056e023a015b80298056e109e015b81568056e055e015b80398056e00e2015b80438056e113a015b832b8056e0cba015b83de8056e0d06015b80a48056e0296015b843e8056e02b6015f843d8057e1372015f80a08057e0dc6086080adc181402b7011d00adc014c02b707bd00adc0a9c02b7065700adc0aac02b7065d00adc213c02b702af00adc0ab402b7073500adc080c02b705f900adc22dc02b7084100adc07d402b700f300adc07fc02b7027700adc08c402b7027b00adc186c02b7063700adc076402b7013100adc27ac1111008780638021e0312008780c58021e0f9e0087804981eca010b058b0042c213c010b02ad0042c275c010b0b830042c0abc010b00710042c01bc010b00730042c009c010b011d0042c014c010b088b0042c1b44010b096f0042c14a4010b08b10042c1aac010b06950042c1a0c010b06730042c19bc010b066b0042c199c010b00850043c2a9c010f03a10043c3084010f008700adc21ec02b7057f00adc016c02b7013500adc27ac02b70b2300adc255c02b7045900adc0a3402b70991016f4021e1706008784278021e055a008781578021e00de008780388021e1116008784eb8021e00e6008780138021e010a008784b18021e0a3e008784588021e00a6008782948021e0d06008784b78021e0d2a008783398021e0cde008783358021e0cce008783688021e0d56008785538021e1842008781d08021e052e0087839a8021e0416008780438056e0bba015b81188056e045e015b80ad8057e0c5e015f83028057e0bf2015f85a18057e18a2015f85838186a02b7084f00adc0abc02b705e500adc0ab402b7023100adc01bc02b7071700adc30a402b7045900adc181c02b701ed00adc1e4402b7074700adc188c1691008781058021e109e008781568021e055e008780378021e12de0087834a8021e0ce6008783378021e0cd6008783338021e1116008783688021e0d56008782c58021e00e60087838d8021e0eb6008783ac8021e103a008780d68021e065e008783168021e0b06008780d88021e00b6008784f682962010b084f0042c275c010b0b830042c0ab4010b02af0042c01bc010b05290042c1a0c010b088b0042c1b44010b06ab0042c0474010b00530042c01cc010b00710042c054c010b05830042c15fc010b032f0042c12cc010b00850043c021c02b7071700adc08c402b705e500adc080c02b705f900adc314402b70b3100adc055402b7018b00adc281c02b709eb00adc0a8402b70747022c40556023a0155832b805560f7a015580a580556027a08dc80a9c162c02a7088b00a9c016c02a7080900a9c061402a7014900a9c052c02a707bd00a9c1ba402a7013d046e4021e109e008784eb8021e1706008781568021e055e008780378021e0a52008783418021e1116008783688021e0d56008784588021e023a008780298021e00e6008783018021e010a0087838b8021e0c0a008780798021e0316008785038021e13d6008784ab8021e05420087822c8021e05be008783a38021e03da008782fa8021e1046070c8042c2e0c010b084f0042c0ab4010b02af0042c01bc010b03090042c22c4010b03ed0042c25bc010b06950042c19cc010b066f0042c19ac010b06670042c1ab4010b06630042c1a44010b09d70042c14a4010b06830042c222c010b06d10042c1aac010b011d0042c014c010b00750042c01cc010b00710042c30a4010b0ac30042c2f74010b04590042c0604010b03a10042c3084010b06070042c07b4010b01a90042c29a416e1) (ReplayFast.packedGroup 3 0x27b03a64057e023a015f85b98057e0cae015f80a5822fa02b7047700adc21e402b7047d00adc01e402b700d900adc01dc02b7010f00adc030402b7066f00adc1a0c02b7068700adc19e402b7071100adc22ec02b7095100adc18ec02b7013b03d8402160b160085843b802160cee0085836880216109e008584eb80216055e008581568021612de0085827e8021608f200858458802160d5600858287802160cf20085803c8021600ee008580878021600a600858341802160d0e008583378021602aa008580428056e154e015b81cb8056e02b6015f843d8057e0afe015f802d8057e00ce015f809a8057e02d2015f86248057e12ce015f81468057e0142015f804e8057e05b2015f85ac8057e0382))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18f81ee8063e07be018f84468063e0d0e018f83378063e0cd6018f83338063e0d5a018f83318063e0d22018f80fb8063e0e62018f80078063e0fee018f816b8063e06a6018f84be8063e14fe018f82f68063e1042062c80c3c2234030f068700c3c19bc030f04d100c3c30bc030f0abb00c3c2f6c030f060700c3c07b4030f05f500c3c0a84030f) (ReplayFast.packedGroup 0 0x18f82fc8063e0406018f81928063e0602))))
def a3 : List (Nat × Nat) := [(19,0x1fc0fc07c83c01900c105702480fe0710248104060020), (66,0x1fc0f907003301900c105702a412408003f81f40e20600240104060020), (67,0x2fe08003881b80c205e0248114060020), (169,0x70033010007f03e81b80c806002f015009804101f00e0060020), (170,0x6af0bf83f810007d038813408a04101f00c005e020), (173,0x3c81980c806282b810007f03e81c40c204802280c005c020), (175,0x1ac42fc08003f81f40e206402f015007c02f), (189,0x37819e0c506082e016e0a2050027c132092), (195,0x17c09d03301900c105d02b815208003f81f40e804c02400f8078032), (199,0x25c11e08e03301900c105d82e016e0a904902100fa06e030817809804802280f806c030017808003e018)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x951005dc009401770285005dc016401770055005dc012c01770051005dc0e8401770717005dc12cc0177018f005dc221c0177017d005dc0a34017700bb0065c032c0373051f00dcc0b7c037301a700dcc07ac037301c100dcc1e5403730c0900dcc08b417f5017d8427805f6055a017d8157805f600de017d8445805f60da2017d8355805f61762017d8591805f6024a017d8096805f60272017c80c7c1814031f084f00c7c275c031f02af00c7c0ab4031f060300c7c07a4031f01c700c7c283c031f0a6d00c7c23bc031f022f059e405f60e2e017d8427805f6055a017d8157805f600de017d8259805f60bf2017d8302805f612de017d834a805f60ce6017d8337805f600ea017d813f805f61762017d8083805f602fa018f80d38063e031e01b982b2806e608b201b984bc806e603a201b984ad806e603fe01b985c3806e604be080c80c7c0ab4031f02af00c7c01bc031f04b300c7c20fc031f07c500c7c09dc031f000900c7c212c031f0aff01974061e0faa018783728061e0556018780888061e03fe018780e88116202fb010700bec1d4c02fb051f00bec279402fb02df00bec07ac02fb01a100bec070402fb076500bec099c02fb077100bec2c7c02fb027700bec116402fb01d103b5400961706002585d880096002a002584278009613ae0025815780096055a0025830180096004a017d8340805f6119a017d80be8061e10ee0187828e8061e0a0a018782888061e09020187833b8061e01b20187803b8061e021e018780608061e18920187809d8061e02de0187856d8061e0c76018785578061e0b4e086080bec1a0402fb08cd00bec1c4402fb0bb100bec213c02fb02af00bec0ab402fb006f00bec01c402fb007300bec222c02fb053900bec1a5402fb052d00bec0fe402fb048d00bec162c02fb067300bec031c02fb0b6f00bec19bc02fb066b00bec199c02fb003900bec04a402fb013500bec04ec02fb016f00bec009c02fb029700bec229402fb052500bec056c02fb0a9100bec260402fb03a900bec05f4030f005b00c3c160c030f057f00c3c0cd4030f017b025d405f60752017d8427805f6055e017d8142805f602a20b3680adc036c02b707f300adc021402b7086100adc15f402b705a903ce405460c0a0151834080546119a01518388805460d2a01518339805460cde01518335805460cce015181fc8054606c2015184c0805460366015183cb80546105e0151838d82b82010b07d50042c1fcc010b05a70430400e6140e003984d982482004f054d0013c1bcc004f08570013c1f3c004f00d50013c033c10bd002585c18009617620025800a80096109e002584eb80096055e00258156800960c06002580128009e004e0039843b800e60cee00398042800e60cfe00398453800e60e0e00398281800e608fe0039828c800e6119a00398342800e600f20039803b800e600a60039808e800e612b200398064800e60f7a003983dd800e6054e003985f5800e6024600398155800e609aa00398256800e60c0a00398101800e60bf2003985f2800e603ea003980f9800e603fa003980ff800e6046200398117800e604ee00398377800e604da00398137800e604f6003980ec800e60c6e00398629800e600720151831e80e6a010b00270042c21dc010b06770042c0094010b0b830042c2ec4010b00150042c213c010b09d70042c0abc010b02ad0042c180c010b058b0042c021402a3015b00a8c014c02a3011d00a8c054402fb069500bec05f4030f029700c3c1d14030f00e700c3c038c030f08bb00c3c0e54030f04fb00c3c1654030f05d900c3c164c030f018700c7c18bc031f060500c7c081c031f01b900c7c1cd4031f05f900c7c2a4c031f018f010bc182c042f018d010bc06ec042f07f9010bc0aac03f901b98427806e6055a01b98157806e600fa01b981ef806e613ae01b980ad806e6023a01b98029806e60b1601b98253806e60afe01b9802d806e602d201b9861e806e6109201b98146806e60e8201b98088806e605ae01b98226806e60382099080c7c1cd4031f05f900c7c2a4c031f0c5100c7c182c031f01bb00c7c07f4031f02ab00c7c0984031f061700c7c1f6c031f0a3d00c7c1e1c031f02a700c7c0a34031f025500c7c236c03e5018784278061e055a018782c98061e0bb2018782ca8061e111a018783438061e0cde018781ef8061e0b16018782688061e029a018785468061e147a018780b48061e02ce018781468061e0e820187802d8061e05ae018782b48061e0382018784c8830ba02fb088d00bec1a1c02fb084f00bec0ab402fb02af00bec275c02fb015b00bec047402fb005300bec162c02fb017d00c3c0a3c030f059500c3c164c030f07cd00c3c0624030f00f900c3c05b4030f065d00c3c2124030f087d00c3c0444030f060500c3c1134030f01ed05b8405f6111a017d8343805f610ee017d834a805f6109e017d8156805f6055e017d84eb805f602b6017d808e805f600a6017d82c5805f602fa018783de8061e0cae0187832e8061e02be018780a58061e10fa018782d98061e0b620187845f8061e157a018780a08061e02520187809a8061e0256018780988061e0276018782538061e00b6018782c18063a02fb084f00bec0ab402fb02af00bec275c02fb015b00bec047402fb005300bec162c02fb017d00c3c0614030f017f00c3c0604030f018300c3c0624030f018d00c3c016c030f056900c3c15cc030f058300c3c061c0373018f00dcc15fc094d018f81808063e07ba018f81ef8063e111a018f83438063e0cde018f83358063e0cce018f83568063e0cc6018f83488063e109e018f84eb8063e055a018f83018063e0e6a018f81018063e0bf2018f80d18063e03ee018f80c7806e604c6073080d1c080c0347032500d1c22340347068700d1c19bc0347066b00d1c199c0347087700d1c1a54034703df00d1c180c0347039500d1c25ec03470a9300d1c06a40347092300d1c29a40347097100d1c0d4c0347087500d1c13ec034700db00d1c02f40fe5) (ReplayFast.packedGroup 3 0x3a100bec308402fb051f00bec044402fb028d00bec0b7c02fb020d00bec069c02fb045900bec25e402fb076500bec1d8c02fb075b00bec179c0e1900cb84278032e13ae00cb81568032e055e00cb80378032e0a5200cb83418032e111600cb80398032e00e200cb83018032e0afe00cb82c08032e096600cb82158032e041200cb80f48032e038e00cb85368032e141200cb828f8032e140200cb82fb8032e0bc60754805dc2e0c01770015005dc213c017702ad005dc0abc0177006f005dc0c24017703ed005dc22c40177096f005dc1a5401770673005dc19bc0177066b005dc199c017706ad005dc198c01770691005dc01cc017709d7005dc14a401770683005dc222c017706d1005dc1aac0177))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f005dc222c017706d1005dc01cc01770071005dc00940177027f005dc2e0c01770bb1005dc275c0177096f005dc14a4017708b1005dc1aac01770695005dc1a0c01770951005dc19cc0177066f005dc19ac01770667005dc02ec019700cb00a9c016c02a7015300bec04d402fb029700bec2a9c02fb096300bec281c02fb095500bec255c02fb) (ReplayFast.packedGroup 0 0x5dc162c01770015005dc213c017702ad005dc0abc0177))))
def a4 : List (Nat × Nat) := [(18,0x7f03f01f20f0064030415c0920388104060020), (19,0x3811abc2c008003e81840bc054028012408a020), (28,0x1da8d5e17004001f40e206e030812408a030), (66,0xe046af0be058010007d03a01840be05c02a0140078020), (93,0x3f81f80f9078032018209203f81f40e20600248104060020), (168,0x1fc0f2067833018a0c105f02ec13e09203f013003c01c), (173,0xe046af0be058023808003e81840be05402800f004001d), (195,0x17c070033017c0bc05d82c815e08003e81d00e206002e013007803a), (199,0xf906082f81760b705782a414409f0490104074036), (209,0xb003e41e40cc06403041760b704902000fa071030815009804801b008003c018)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6790067c01e4019f00770067c1a0c019f06870067c2544019f066f0067c033c042f02170114c0834045302050114c0824045303970114c1c5c0453087b0114c2a9c0453014d0114c15fc1011021784b78085e0cf2021783438085e0cde021783358085e109e021781568085e09fa0217843b8085e0cee021783688085e0d56021781578085e00f2021784eb8085e0a1e021783418085e019e021781138085e110e021780f48085e12a2021780878085e00ee021784588085e0b16021783018085e042e0229838b808a60c0a02298114808ae12ce022b8373808ae0f62022b837d808ae05b2022b814e808ae0142022b804e808ae0a0e022b80be808ae00ce022b80b4808ae0ef2022b85ac808ae0556022b82bd808ae0196022b83e0808ae0bf6022b8444808ae10620afc8114c18140453096f0114c19e4045306870114c19bc045308770114c19dc045306d10114c1aac0453084f0114c275c0453050f0114c1a0c045309510114c162c045302af0114c0ab4045306030114c04d40453018b0114c016c0453017d0114c15fc045305070114c12a4045309630114c23840453023100794089e12a2022780878089e109a0227809a8089e02d2022783738089e0f62022780818089e013a022783718089e02920778810bc25bc042f0679010bc1a1c042f066f010bc213c042f02ad010bc0abc042f0079010bc21dc042f0677010bc1b44042f06ab010bc275c042f050f010bc1a0c042f0951010bc043c042f058b010bc054c042f005b010bc05f4042f0573010bc141c042f0a1b010bc05bc0c61015380878054e026a015380b48054e0f620153804e8227a019f096f0067c19e4019f06870067c19bc019f066b0067c213c019f02ad0067c0abc019f04fd0067c01e4019f08770067c19dc019f06d10067c1aac019f09d70067c143c019f06830067c2544019f010f0067c22c4019f058b0067c0a14019f00550067c012c019f00510067c0e5c019f07170067c12a4019f018f0067c1814019f05f90067c221c019f00cf00a9c259c02a7071f00a9c1ec402a702d900a9c141c02a7028d00a9c07ac02a701c100a9c1bd402a70c0900a9c08b417f500cf80878033e025e00cf80b78033e019e015380ff8054e0402015381558054e0366015383bc8054e01ba03548067c09ec019f01d10067c2f1c089d00cb80ff8032e03a20b7a805dc009401770b83005dc2ec401770015005dc213c017709d7005dc0abc017702ad005dc180c0177006f005dc01c401770073005dc222c017700bb0065c19fc019708a70065c1c1c019705350065c233401970b750065c1a14019700c70065c2564019700870065c032c019f07bd0067c1eec019f0c310067c0a9c019f0beb0067c048c019f013b0067c1384019f04b90067c2714019f02050067c06e4085d00cb84278032e055a00cb81578032e00de00cb833f8032e119a00cb83888032e0d2a00cb83398032e0cde00cb83358032e0cce00cb833d8032e111600cb80398032e00e200cb81428032e00aa00cb80258032e00a200cb81d38032e09c200cb825c8032e031e00cb85498032e110e00cb85d18032e019e00cb80688032e0d5200cb81998032e12f600cb80d4829a201770015005dc213c017702ad005dc0abc0177006f005dc222c01770073005dc01c401770025005dc2e0c01770bb1005dc275c01770603005dc02ec019700c70065c032c02a70153010bc2ffc042f0b8b010bc1a54042f0673010bc19bc042f066b010bc199c042f0887010bc085c044f00e70113c038c044f09590113c21b4044f08650113c2954044f020d0113c05f4044f01350113c0614044f09550113c1b540d05021783378085e055a021781578085e00e6021780388085e010e021783de8085e0daa0217832e8085e0f76021781538085e0d060217843e8085e0292021780a58085e040a021780dc8085e10f6021784dc8085e028202178371821820373073500dcc071c037305f900fa4054e0b16015384278054e055a015381578054e00de015384458054e00e6015380388054e13ae0153808b8054e16b60153808c8054e115a015384d88054e0d2a015383398054e0cde015383358054e0cce015380dc8054e041a015381028054e04120153852a8054e10fa0153843d8054e01ce015380a98085e0afe005a80dcc19bc0373066b00dcc199c037302a300dcc162c0373084f00dcc0ab4037302af00dcc01cc0373007100dcc09fc037309d700dcc05f40373006d00dcc05a4037301b9010bc039c042f0959010bc05cc042f0a55010bc2544042f01a7010bc1a0c042f05d3010bc175c042f07e9010bc2224042f0979010bc1e4c042f0703010bc21f4042f027b05ed406e6030a01b9807d806e6018e01b98013806e6113a01b983418254202fb066b00bec162c02fb084f00bec275c02fb02af00bec180c02fb084d00bec016c02fb088700bec15fc02fb01e900bec21ec02fb01c700bec29b402fb0a0100bec17dc02fb05e303aa4054e018e0153807d8054e02d2015380c28054e164e00268065c031c0197084f0065c0ab4019702af0065c01c40197006f0065c2e0c01970bb10065c275c019702850065c0164019700550065c012c019700510065c2e9c019700cb00a9c2ffc02a7069500a9c19cc02a7066f00a9c21f402a7066b00a9c21ec02a7066700a9c295402a7018f00a9c221c02a7010700a9c271402a7012700a9c04b402a7013b00a9c054c02fb029700bec038c02fb086d00bec069c02fb081d00bec299402fb00d100bec002402fb07a500bec15e40f89015383798054e0f9e0153806d8054e01a2015385298054e12460a648065c01440197004b0065c0154019702850065c213c019702ad0065c0abc019700730065c01bc019709d70065c180c019702a30065c045c01970b5b0065c0464019709b10065c1a54019706730065c19bc0197087d0065c19ac0197087b0065c199c01970a550065c069c0197018f0065c1e4c019708870065c2224019709fb0065c29940197097b0065c06a412e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x229805e808a60e820229827d808a605ae022980f5808a603820229837a808a618120229811682fea0347087700d1c1a540347071100d1c213c034709d700d1c14040347068300d1c0144034704a700d1c012c034704d100d1c0154034702ad00d1c2ff40347013b00d1c30ec034701a30114c22ec0453090b0114c18ec045300d5045f4085e111a021783438085e0cde021783358085e10ee0217834a8085e0e22021781518085e02360217808b8085e0232021780ba8085e12a20217827d8085e0db2021780d38085e02c2021780b18085e0f26021784e182222019f058b0067c21dc019f06770067c1b44019f084f0067c275c019f02af0067c0ab4019f096f0067c13f4019f06ab0067c143c019f) (ReplayFast.packedGroup 2 0x1a380288068e009601a3802a8068e00b201a381428068e0b1601a384278068e13ae01a381578068e055a01a384468068e060201a381ee8068e0a0201a381ca8068e09a201a382538068e0d0e01a383418068e031e01a383378068e084201a383358068e0cce01a383568068e0cc601a383488068e042e01a380d1808a6051a))))
def a5 : List (Nat × Nat) := [(93,0xfe07e03e41e00c806082480fe0710248104060020), (101,0x65c09603e817c0bc05d82c815e07d02680e806000c), (103,0xfe07c83801980c806082bc12408003f81f40e20600240104060020), (169,0x28208003f81f40e206e0268114076030), (190,0x31a05001f20cf06082f815e0a204902000fa07102080f8060020), (209,0x3e41e00cc064030415e0a204902000fe07d038818409804802080fc060020), (220,0xe283d817c0bb05c02dc15e0a9), (275,0xeac70304001fc0fa071032013408a04101f00c0052020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1010093c23b4024f01070093c0a7c024f04310093c07a4024f01c70093c3144024f0a6d030d403460d0200d18466803460e2200d1834a803460ce600d183378034607f200d1813f8034608ba00d184bc823a2001302850004c213c001302ad0004c0abc0013006f0004c01cc00130b5b0004c0a8c001306810004c2334001307110004c1a54001306730004c19bc0013066b0004c199c001300c70004c162c001303f90004c222c001300710004c2d140013087d0004c09c4001301a70004c0114001304bb0004c033c001304310004c041c001302170004c04a4001301270004c04ec0013016f0004c009c001302970004c056c0013081d0004c2604001303350004c1d6c001300d10004c00240453026d03c54085e0d02021784668085e0e220217834a8085e0ce6021783378085e07f2021784458085e04fe021784278085e055e021781568085e1566021783198085e08ba021784bc8085e1242021785b38085e0e06021783278085e0536021780e98085e039a0217830d8085e0462062c8067c07a4019f01c70327402ee004a00bb813f802ee170600bb85d8802ee002a00bb8427802ee13ae00bb8157802ee055a00bb805d8033e10ee00cf833b8033e0da200cf80678085e0cfe021784538085e0e0e021782818085e0a32021784668085e0d0a0217803c8085e00ee021780608085e0e22021784ac8085e16ea0217833c8085e0d0e021783378085e042e022981148097e09aa025f81248097e0316025f809d8097e0f7a025f831d8097e1772025f82ce8097e01a608608124c1ec4049301a30124c0a84049301130499408a60cfe02298466808a60e220229833c808a60d0e02298337808a60cd60229843b808a60cee02298427808a6055a02298157808a600f2022985ba808a600ee022984ac808a6163602298060808a60b0a0229832a808a600b602298443808a60afe02298256808a6038e02298114809260316024983dd8092617d607bc8114c1b9c045307b10114c0a74045301130114c296c08a50217843b8085e0cee0217833f8085e109e021781568085e055e0217803c8085e16ea0217803b8085e119a021784ac8085e01820217828c8085e13ae021783428085e0da2021781428085e00aa021780258085e00a2021781cd8085e09aa021782568085e031e021782128085e03460217809d8085e1772021785908085e0ffe021781488085e06560217844d80d62034706e700d1c1ec40347010300d1c04340e2500cf805d8033e004a00cf85c18033e176200cf800a8033e0b1600cf80678068e03460217810b808a6021e02298060808a604520249856e809260f62024982b980926026a005a8114c0304045300d90114c213c045302ad0114c0abc045300790114c21dc045306770114c045c045301190114c22b404530bef0114c26c4045306790114c1a1c0453066f0114c08a40493087d0124c08140493017d0124c03ec049301690124c18ec049301730557408a60cd602298333808a6021e0229847a808a6144e022980b4808a601ce022980be808a6041a0a54810bc162c042f088d010bc0f7c042f0687010bc19bc042f066b010bc199c042f02170114c08a40493020d0124c0814049302090124c2954049304d10124c129c049300e70124c05340493057f0404408a6042e02298446808a60d0e02298337808a607be02298427808a613ae02298157808a6055a02298301808a6045202498268809260492025f81468097e017a025f83a08097e09f6025f816b8097e02fa025f80f58097e034a025f80c28097e04aa025f85fd8097e045a025f812f8098e094e026381458098e053202628145c0f7c051702970145c039c051703950145c070405170a2f0145c1d64051707650145c179c0c7d026383dd8098e1372026380a4823aa04bf04d1012fc181404bf03df012fc1cd404bf0be5012fc039c04bf0395012fc07041811025582f1809560bca076c8124c08a4049304d10124c085c0493088d0124c1a1c0493066f0124c21dc049306950124c1c440493084f0124c275c049305010124c1a0c049303df0124c162c0493027f0124c0ab4049302470124c04d40493018b0124c04ec0493016f0124c08ac0493017d0124c16ac049305ad0124c13ec04930bc90124c20d40493059d041e4091e0f62024785fe8091e13e202478150824ca045302170114c2234045306870114c19bc0453084f0114c275c045305010114c1a0c045308770114c1a54045303df0114c162c045302290123c02f4048f04fb0123c05f4048f01690123c0614048f0abf0123c22ec15850229843b808a60d2a02298427808a6055a022981148091e02de02478415808aa0453014d0114c21dc045306950114c1c44045307b10114c1ecc045302290123c266c048f04a70123c16ec048f05bf0123c15fc048f05670429408ae0316022b809d808ae18760c368114c2234045306870114c19bc0453066b0114c21dc045306950114c1c440453084f0114c0ab4045307b30114c2ff4045309f10114c0a74045308870114c1134045301c7052d4085e10ee0217834a8085e0e22021784278085e13ae021782808085e0d06021782c58085e055a021784a88085e042e02298102808a6041202298268808a6094e02298576808a60afe022980b48016a042f0877010bc1a54042f084f010bc0ab4042f02af010bc1c44042f09d7010bc1404042f0683010bc2544042f007d010bc22ec042f05b1010bc0464042f099b010bc046c042f04fb010bc153c042f06d7010bc2234042f0687010bc19bc042f03df010bc162c042f017d010bc03ec042f0135010bc05a4042f0be3010bc18cc042f082b010bc2894042f028d010bc1d04042f04d1010bc0d4c042f02d7010bc070c042f01eb010bc1bd417f501a385c18068e002a01a385d88068e004a01a3805d8068e019e01a382c58068e050a01a385d38068e03460217806c8085e021e021780608085e02f2021783d88085e0276021780b78085e0c76021780bb82aba02f3017500bcc05e41001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb5b0049c222c012706810049c24bc012702a30049c2334012707110049c1a54012706730049c19bc0127066b0049c199c012700c70049c162c012703f90049c0fdc012705370049c01c40127027f0049c275c0127017d0049c01840127006b0049c01b4012700fb0049c05a4012700270049c0a5c01270a910049c056c012703a90049c2604012701a70049c1d6c012707590049c09b40127026f0049c024c01a3087b0068c15fc01a305670068c215401a306df0068c053c0dc1009384278024e055a009381578024e00de009380678024e042e00938083810c20013084f0004c0ab4001302af0004c01bc001300730004c2d6c001300c70004c162c0013088b0004c01c4001306810004c2334001309d70004c0a14001300090049c024c01a301290068c04ec01a3016f0068c009c01a30a910068c056c01a3015101d44024e109e009384eb8024e0012009381428024e055a009381578024e00de009380398024e16b6009384458024e0d02009384978024e0546009384668024e0e220093834a8024e0ce6009383378024e018e009381fb8024e0a6e0093813f8024e01a20093843d8024e009e009381d48024e02a2009380d38024e0f260093822e8024e156600938049804060202012785148049e0dc20127807b8049e02da0a348068c213c01a302ad0068c0abc01a3006f0068c01cc01a30b5b0068c0a8c01a303f90068c222c01a306810068c275c01a307350068c17e401a300d10093c2acc024f) (ReplayFast.packedGroup 0 0x12700090049c213c012702ad0049c0abc0127006f0049c01cc0127))))
def a6 : List (Nat × Nat) := [(4,0xfe07c83301820af04902000fc07d03881bc0c204902080fc060020), (73,0x5c01fc0f9066030417c0af04902000fc07d03881bc0c204902080ec060020), (93,0x7f03f01f20f0064030412407f0388104060020), (103,0x3b81820be05b82bc15208e), (188,0x7f03e81c40de06102680fc078020), (209,0x1d00dda17004001c40dc0640280134060029), (277,0x35885c410007f03e81b80c8061028011407c020), (291,0x3ab1c0cc6817007802ec10007f03e81c40dc050022810406002e), (292,0x74037698d02e00bb04001c40dc064028013406002e), (298,0x1a00c5058024411c085)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d0045c2794011702e10045c07ac011701a10045c0704011702550045c1d94011707630045c099c011702690045c02440117008b004ac0414012b00b1004ac02cc012b0713004ac156c012b05c7004ac1744012b0689004ac1da4012b019b022d402460ee2009183e28024604ee009182b2802460ed6009180e88116a011f084f0047c0ab4011f02af0047c01bc011f088b0047c01c4011f073b0047c2564011f09b70047c1a54011f06730047c19bc011f066b0047c199c011f058b0047c0fc4011f00730047c014c011f0be90047c0614011f01890047c1cb4011f00270047c1bcc011f05830047c15fc011f05810047c1d04011f02950047c036c011f03310047c12d4011f042d0047c0b84011f0c330047c0d74011f097d0047c29fc011f05e50047c06640c59002584278009613ae0025815680096055e00258037800960a5e00258341800960d1e002584db800960d2a00258339800960cde002581f8800961552002582c5800961116002583688009600ea00258039800960546002584dd8009611c600258243800960a42002580128023e051a008f83a08023e0122008f80478025605c2009580f580256034a0095812a8025600720095804a802ee040a00bb8104802ee09ba00bb843d802ee029a00bb82bf802ee184600bb802d802ee0b9a00bb8035802ee00da00bb84e981c4a012b0039004ac26dc012b0695004ac19cc012b066f004ac162c012b03f1004ac1c0c012b064f004ac09ec012b0277004ac024c012b042d004ac071c012b01c9004ac21ec012b062d004ac0774012b0c23026e4024e0b02009383b88024e00ca005a801cc26dc00730695001cc19cc007303f1001cc0a140073004b001cc014400730703001cc193c0073087d001cc12d4007301cd001cc07740c590025842780096055a002581578009600de002584eb800960a5e00258341800960d1e00258445800960da2002580398009611c6002582908009613760025824380096054600258038800960e76002584ac80096136e0025834a800960ce600258337800960cd6002583338009607e200258554800960b160025803a80096004e0025807d8009601e200258012800e600b6003982bf800e60b020039825a800e6085a00398104800e60e3200398067800e614ae00398135800e6034e003983d5800e614aa0039804a82eea004b00f70012c03d4004b084f0012c0ab4004b02af0012c01bc004b09d70012c14bc004b06830012c1a3c004b088b0012c1b44004b00730012c238c004b05210012c26ec004b04870012c0a8c004b09b70012c1a54004b06730012c19bc004b066b0012c162c004b03f10012c0a14004b00590012c0154004b004b0012c0144004b03a30012c21f4004b04b50012c069c004b018f0012c1e4c004b08870012c116c004b05650012c20fc004b02770012c170c004b07010012c252c004b027b03e340026002a000985c180026109e0009815780026055a000985d880026004a0009805d800260d02000984668002600120039843b800e60a3a00398282800e60a220039833b800e600ee00398087800e6018200398063800e60f6200398060800e6021e00398340800e6119a0039843b800e60cee00398427800e6055e00398156800e600ee00398063800e60c66003984eb800e60a3600398342800e60aa200398388800e60cf200398343800e60cde0039806c800e600f2003982c5800e607ca003981f3800e604fe00398497800e60a16003982dc800e60dc2003982e4800e6100200398557800e61522003980b4800e6073a00398106800e602fa00398049800e2018f00c10063c0364018f013b0063c05bc018f0adb0063c18ec018f0aaf0063c169c10c1009381518024e0d02009384668024e0e220093833c8024e0d0e009383378024e0cd6009383338024e01820093806c8024e10ee0093833b8024e07ce009382e48024e0b96009384008024e155e0093814b8024e1522009380b68024e073a0093856d8024e034e009384308024e0f26009382d48024e11120093851d8024e06b6009384c08024e03660758801cc016400730285001cc21dc00730677001cc1a040073092f001cc142c007302a3001cc162c0073084f001cc135c00730b47001cc0114007301a7001cc12bc007300cf001cc109c007300390049c16e4012705c30049c18cc0127012d0049c05bc012707c90049c15ec0dc900398151800e6019e00398213800e610ee0039833b800e60d0200398497800e60da200398466800e60e220039833c800e60d0e00398337800e607ca0039828d800e607ce0039813f800e6055e00398156800e60dc2003982e6800e61146003980b0800e602c6003985e3800e608aa003984bc800e60e0600398327800e603a6003980e6800e6138e00398118818b2001306810004c2334001307110004c2ec40013084f0004c275c001302af0004c0ab40013006f0004c01c40013088b0004c14e40013052d0004c0fe4001306950004c162c001300c70004c19cc0013066f0004c19ac001306670004c0024007300390049c04a4012701350049c04ec0127016f0049c009c012702970049c2a44012708a50049c056c012703a90049c1494012703610049c26040127020d0049c069c01270ae50049c1d6c012707590049c05f4012701510049c06c40127087d0049c0114012704bb0049c06b4012701af0049c18b40127022f0305400260d0200098466800260e220009842780026055a000981578002600de0009834a800260ce60009833780026018e000982c58002607f2000984458002600e6000980388002613ae000985ad800260012009380688024e02fa009380308024e01f6009380b48024e026a009380138024e0126010185488040602b6010182718040602a203a88068c1a0401a308cd0068c1c4401a3084f0068c0ab401a302af0068c01bc01a306950068c19cc01a3066f0068c162c01a3088b0068c01c401a3020d0068c082401a303a90068c21ec01a30a910068c15fc01a300270068c03ec00b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x780138001e0312000780788001e01ea0007807b8001e01fe000785ea8001e1586000781428001e00b20007802a8001e00a20007843e8001e07460007825a8001e031e000784438001e00ea000780d38001e01160007834e8001e0c86000783c98001e000e0091822d80246020a009182b280246129600918350802460f8e009180e78024604f607008045c213c011709d70045c0abc011702ad0045c18a4011702310045c08b40117061d0045c191401170c090045c2914011701bf04054001e0f260007822d8001e0aca0007841f8001e0f8a0007813b8001e000e008b83298022e03d602e0803ac01bc00eb03f1003ac2aa400eb088b003ac1b4400eb00750045c01cc011709b70045c1d4c0117) (ReplayFast.packedGroup 2 0x784278001e055a000781578001e00de000782938001e13ae000782978001e0d06000783478001e011e000782438001e004a000784458001e00e20007839d8001e12b2000782a88001e136e0007834a8001e0ce6000783378001e0cd6000782c58001e0da2000781f88001e00e6))))
def a7 : List (Nat × Nat) := [(3,0x7c83c01c00cc064030412408003f81f40e00500248104060020), (4,0x3f81f80f907803201820920388104060020), (18,0x7c83c01980c8060824810007f03e81c00de0610248104060020), (28,0xf007703301600af049023810807f038013008203f), (69,0x3e41ca0cf06082f81760b7051027c124041), (71,0x3a003c01980c8060824810007f03e81c00c204902080c005e020), (73,0x10006802080f80780300148098040008), (99,0xe046af0b882000fa071030815009a020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9f10045c2ff4011702a10045c042c0117099b0045c24f40117068d0045c16ec011705bd0045c1ab401170a550045c077c011707dd0045c02c4011700b30045c198c011702ab0045c052c0117055b0045c1dcc011706910045c07ec011700990045c2b8c0117063f0045c09940fc900758302801d600a200758025801d6050a00758427801d613ae00758156801d60c060075861d801d60c760075834c801d6052a0075806a801d601b60075845f801d610fe00758485801d600e60075859f801d6068e0075818f801d60376065e8039c17e400e70b3d0039c286400e701f50039c077400e701cd0316401c600a200718025801c6050a00718446801c60cea00718427801c613ae00718156801c616760071843e801c60d660071826f801c6093a00718464801c6127600718335801c60d0600718623801c60e2200718333801c6110e007185fe801c602760071861d801c611760071834c801c60c760071806a801c6117e0071843f801c61216007185c78299200df00510037c012c00df00550037c0a1400df058b0037c213c00df02af0037c0ab400df02250037c088c00df021f0037c088400df02870037c045c00df01190037c05d400df00390037c01bc00e305b30038c16c400e306d90038c05bc0c65006f8427801be1362006f85ad801be1276006f85fd801be0cde006f810c801be0cd6006f843d801be1812006f833382952007302af001cc0ab40073021f001cc0a1c0073087d001cc137c0073093b001cc1a0c00730711001cc26c40073099b001cc16c4007306d9001cc05bc0c65001580288005600960015802980056050a001582c580056111a0015833a800560ce2001584278005613ae0015815680056078e001582448005610f2001585cb80056166e0015859a800560d0600158337800560bf2001583028005615260015849d800560c1600158388800561432001580dd800561726001580fe80056035a001580d480056055600158316800561672001580eb80056146e0015821c8005610ea001584f8800560276090a8004c180c001304850004c0fbc001304b30004c0e84001304db0004c17e4001308c90004c181400130a930004c2cf400130b410004c182c001308ef0004c3054001301e5050c4001e109e0007800a8001e001200078003800e60a66003983158145a000f09b70003c19e4000f0b830003c213c000f09d70003c0abc000f02ad0003c2edc000f0007001cc21dc0073050d001cc13fc00730513001cc145400730687001cc19dc00730079001cc036400730077001cc1a0c0073058b001cc19bc0073068f001cc1cec00730959001cc009400730879001cc00e400df0ad50037c18ec00df07cd0037c142400df028d0037c030c00df009f0037c0a4400df02db0037c07ac00df01a50037c095400df006f0038c01c400e70bd50039c061400e7018d0039c016c00e705730372401c603d600718427801c6055e007180d2801c604aa00718037801c607c6007184eb801c60c0600718151801c600e200738102801ce17f600738329801ce0e0600738328801ce03ba0073810e801ce0c5a007382f481d9200e3058b0038c134c00e3089f0038c05a400e3018d0038c059c00e3005b0038c20e400e305690038c170400e30bdb0038c17341595006f81f1801be109e006f84eb801be050a006f802a801be0096006f8028801be0732006f8269801be0956006f804582fea0073084f001cc0ab40073050d001cc13fc00730877001cc19dc007302af001cc01e400730077001cc275c00730513001cc1a0c0073068f001cc0094007306d1001cc26dc00730679001cc1a1c0073066f001cc162c007300fb001cc06240073016d001cc00e400df0bd50037c016c00df08e30037c15cc00df057f0037c160400df05090037c286c00df083b0037c25e4122d003980b6800e601ee003984db800e60cf200398343800e60cde00398427800e6055a00398286800e609fe0039843b800e60cee00398157800e600f20039803b800e613ae00398289800e60d0600398347800e6004a0039843c800e6060a003981f0800e607c600398335800e60cce00398356800e60cc600398348800e60e76003984ac800e60b160039806c800e600f600398301800e6050a0039802c800e600aa00398025800e600a2003981cc800e609a600398255800e60c0a003982fc800e6031e00398443800e60072006f8037801c6034e00718045801c60c86007183c9801c611120071808a801c60aca007183bc801c60f8e00718155801c604f601fe8037c12ac00df04d30037c17e400df06050037c05b400df00f70037c03d400df00f10037c062400df050d0037c13fc00df00d90037c26dc00df06790037c1a1c00df07530037c142400df08e70037c0b6c00df01eb0037c068400df01c10037c1d8c00df07650037c09a400df02670037c032c00df02ab0037c1f7400df07d50037c0a9c00df057b0037c07d400df027703e1400e610ee0039833b800e60da200398151800e611c6003980ba800e60a12003983bc800e6034e0039808a800e60f2604508012c1cec004b09590012c162c004b00d90012c014c004b0be90012c0614004b01890012c0634004b072d0012c18ec004b05730012c027c0dc9000785c18001e176e000784db8001e109e000784eb8001e055e000781568001e00de000780388001e00e6000784458001e0d2a000782938001e0a62000781f88001e0a5e000783398001e0b16000783418001e0cde000783478001e0cd60007839d8001e0cce000784ac8001e004a000780478001e090e00078003800e6051a0039805c800e60e8200398046800e60a4200398170800e603d6003980d2800e604aa0039801c801d617aa007580c2801d603120075802d801d6144a007582c1801d60b02007584be801d6066200758216801d603260764801cc26dc00730695001cc19cc007303f1001cc213c007309d7001cc0a1400730055001cc012c00730051001cc00e400eb03a3003ac21f400eb04b5003ac022c0c85) (ReplayFast.packedGroup 4 0x2b0b83000ac2ec4002b084f000ac0abc002b02ad000ac001c002b0225000ac088c002b021f000ac0884002b0287000ac275c002b0603000ac0a14002b0053000ac0154002b004b000ac0144002b0009000ac005400df0ba70037c01bc00e30071003ac181400eb008d003ac19bc00eb093b003ac022c00eb05b3003ac01f400eb07b1003ac22ec00eb013b003a4022e050e008b84278022e0c06008b84eb8022e055e008b81568022e0442008b81118022e044a008b81428022e00aa008b80258022e00a2008b810f8022e00e2008b83028022e011a008b83378022e1276008b84d28022e0e22008b80458023e0c86008f83208023e17f6008f85008023e0f26008f810c8023e03d6008f804780246167e0091831c8024615c20091851c802460376060a8047c2fec011f05f90047c2cf4011f00730047c2514011f0b410047c07cc011f060b0047c2cc4011f03750047c0dc4011f02b90047c06ac011f01030047c277c011f00050189402360cd6008d843d802360cce008d80398023614aa008d85498182a011700710045c18140117004b0045c0154011700530045c0a140117088d0045c19d4011706710045c19b40117084f0045c0ab4011706730045c24ec0117086f0045c1c44011709a10045c268c011709a50045c038c0117069f0045c01d4011701890045c03c40117013b0045c03fc011707b10045c1ecc0117))
def a8 : List (Nat × Nat) := [(3,0x1fc0fc07c83c01900c10490104060020), (4,0x7c83c81c80e006a03301820be04902100c004c01d00d805c01e), (10,0x3f81f80f9078030412407f03e81c40a004c02080fc060020), (18,0xe806af04001fc0fa064030815009a04502080c005e020), (28,0x7141e40c905d02000fa07a03881a80cc05002600f0074030), (57,0x7c83c81c80db06a02f81780bb05c02dc15e0a20490210074036), (70,0x31a03e41e40e406a02f81780bb05c02bc14409204200e806c01e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9580c68025600b60095861d802560ad2009582b9802560b06009582bf802561176009585ed802560faa0095831a8025604f60095806d8025605220095804580256186a009585328025614a60095841481052011706b50045c1adc011706070045c07b4011705f503a6401be1116006f8368801be109e006f84eb801be055a006f84b7801be0a52006f81f7801be0d56006f849d801be0d06006f8337801be00de008b80458025609b60095810280256012a00b9808d802e6023200b984a8802e60a3e00b984cd802e60b6200b980be802e6026a0632804ac022c012b04db004ac1814012b0205004ac09fc012b084f004ac275c012b0529004ac1a0c012b088b004ac1b44012b06ab004ac0fbc012b058b004ac0ab4012b0603004ac091c012b0135004ac062c012b005b004ac05f4012b057f004ac147c012b0009004ac12cc012b00e905f24022e0b16008b84278022e055a008b8045802560b66009582d88025615da009580b7818ca0117014d0045c19ac011706670045c213c011709d70045c14a4011706830045c222c011706d10045c1aac011703ef0045c162c011702ad0045c25440117008b004ac02c4012b042b004ac02540173020d005cc082401730a55005cc21ec01730aa7005cc15fc017307f9005cc05a400b5009581f7802560b160095844580256109e009584eb80256055a0095804a802e6074200b98464802e613fe00b98015802e60a3e00b9843d802e612c600b982bf802e60ff200b980b48016a0163084d0058c04d417f9008b84458022e0da2008b83558022e12a2008b80488022e011604b2804ac0fbc012b058b004ac222c012b084f004ac0ab4012b0aa7004ac03a4012b07f9004ac147c012b016900be4022e029a008b84458022e0da2008b83558022e0b16008b84278022e055a008b85618022e1012008b80c58022e0b02008b83d98022e13e2008b82158022e053a008b822c8022e038e0a5a8037c0c2400df03ed0037c0fbc00df066b0037c199c00df06ad0037c198c00df06910037c213c00df09d70037c14a400df06830037c162c00df088b0037c0abc00df02ad0037c180c00df04850037c047400df006f0045c18bc011706050045c02e4011704b30045c17e4011702030045c022c012b05b3004ac16d4012b007d004ac0204012b05b1004ac023c012b0697004ac282c012b02ab004ac052c012b0871004ac0e84012b01bb00fe4022e109e008b84eb8022e00de008b83018022e0a52008b83418022e0172008b82598022e0406008b83028022e0c5e008b82428022e0612008b81f68022e07de008b83358022e0cce008b83568022e0cc6008b83488022e1116008b83688022e0d56008b81578022e055a008b834f8022e01160095805880256012a0a54805cc12140173011d005cc222c017306d1005cc1aac0173058b005cc213c017302ad005cc15fc0173064d005cc016c01730135005cc2efc01730c49005cc20dc017307b3005cc10ac0173099b005cc11640173029d005cc17d40173029b05be402c60c0a00b18317802c6109e00b184eb802c60a5200b18341802c6111600b18368802c60d5600b181f7802c60b1600b18156802c6096600b182fc802c6152600b18305802c6037600b185c9802c603fa00b180d4802c604c200b18197802c60d1a00b182c1802c6021600b1802d802c6026a0724804ac222c012b06d1004ac1aac012b058b004ac2a9c012b007f004ac1cc4012b0099004ac0524012b0171004ac0254016306e90058c0a04016305f90058c21ec0163057f0058c00a40163005b0058c01ac007d0099808e802660ff2009980c68026602de00998624802660f66009983ec8266a012b011d004ac0aac012b0149004ac07fc012b068d004ac09ec012b01d9004ac1eb4012b0459004ac04c4106d008b83028022e0c5e008b808e8022e109e008b84eb8022e0a52008b83418022e07de008b84458022e055a008b83018022e0122008b82598022e0116009582fc8025601e6009581d0802560316009585498025618920095841b802560c16009580858025608b20095850c8025603b2068c8048c162c0123057f0048c016c012308090048c0614012301490048c26e40dd1008b83028022e0c5e008b808e8022e07de008b84458022e109e008b81568022e0966008b82fc8022e01e6008b80c28022e02fe008b80c08022e0316008b84268022e03ee008b86248022e106e008b82158022e001e008b81508022e0216008b822c8022e05be008b83468022e03b2099e8037c121400df011d0037c0c2400df03ed0037c0fbc00df066b0037c199c00df06ad0037c198c00df06910037c14a400df06830037c222c00df06d10037c1aac00df058b0037c213c00df02af0037c0ab400df04db0037c053400df006f0045c023c011700710045c01d40117008b0048c0e840123020b0048c21ec0123057f0048c016c012301690048c0614012307f90048c253c1255008f82d98023e0b6a008f82d881b2a011702970045c0534011704850045c0c24011703ed0045c0fbc0117066b0045c199c011706ad0045c198c011706910045c14a4011706830045c222c011706d10045c1aac0117058b0045c213c011702af0045c0ab4011700710045c0e84011700750045c147c0117071b0045c022c011f07590047c3024011f026f0047c21ec011f057f0047c2154011f006d002d4022e0742008b81848022e07da008b81f78022e0d5a008b83318022e0d22008b80e08022e12f6008b84c08022e05be008b82c18022e0ac2008b802d8022e00c2008b802e8022e1582008b84a68266200eb014d003ac258c00eb007f003ac1fe400eb06cf003ac059411f1007180a6801c6154e0071803f801c60ff200718398801c602ca08f88037c136c00df014d0037c121400df011d0037c162c00df088b0037c213c00df02ad0037c23ec00df08090037c060c00df018b0037c15a400df05810037c312400df0bdb0037c30bc00df042b0037c0a8400df027b0037c181c00df01ed0037c17d40e99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87b0061c30f40187057f002d402ee10ca00bb80a6802ee0b1600bb8105802ee148a00bb8604802ee14c200bb84bd802ee01b600bb82c1802ee00b600bb809a802ee02d200bb80c2802ee0f6600bb83ec826720173066b005cc199c01730879005cc05340173058b005cc213c017302af005cc0ab40173021f005cc23ec01730809005cc060c01730569005cc160c01730c2f005cc2994017301ed005cc17d41251009580a6802560b160095842780256055e0095815680256043e00958446802560cea00958338802560cda0095838880256134a009584328025612a20095805880256187e00958115802560f62009583d98025613e200958150802561336009582dd802560fb2009580c2802560312) (ReplayFast.packedGroup 2 0x4cc0a1c0133084f004cc24ec0133066f004cc21e40133011d004cc19ac01330667004cc05340133058b004cc0abc013302ad004cc087c0133088b004cc089401330221004cc275c01330865004cc0264017700b1005dc221c017700b9005dc039c017700e3005dc2f840177086d005dc02ec0187))))
def a9 : List (Nat × Nat) := [(55,0x1fc0f907803901c00d4066030412408404001fc0fa071030014009804802080f8060020), (56,0x3ab1c0cd5e554070031415c08003f81f40dc06402f811407c03c01d80c005e01f), (58,0x7563819abcaa80e006282b810808003f81f40dc06402f813c08a03e01e00ec06002f), (69,0x17e8ba20ec06082a8058028), (71,0x8003e81e80e206e0328114078030), (72,0x70033010007f03e81c40dc064030017809804101f00dc060020), (74,0xd620f0064830417408003f81f40e2064030814009804101f00ec060020), (76,0x1d58e066b007f03e41920c105d02b812408003f81f40e2064030814009804101f00ec060020), (88,0x3ab1c0c10007d03881b80a004101f00c0052020), (92,0xc680f906483041740ae05482000fe07d037017809804101f00ec060020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb81118032e050e00cb80658041e115a010785ad8041e1362010780618041e1276010783378041e10fa010780828041e00b6010780be8041e0afe01078104821ea020b0ae90082c03ec020b01850082c18ec020b07cf0082c20e4020b00d50082c167410c100cb82c58032e109e00cb81578032e055a00cb810f8032e0b6600cb82d88032e0c6600cb809a8032e027600cb80b78032e00b600cb84268032e0c7600cb83e78032e105600cb82c18032e083600cb806d8032e052200cb81908032e1052034c8061c2194018701190061c045c0187058b0061c213c01870b5b0061c26c4018708c70061c24ec0187089d0061c19bc018701850061c016c0187017d0061c15fc01870209025b40266050e0099842780266055e009981568026604420099810f802660446009981128026600de009982c580266111a0099833a802660ce200998336802660cd2009984458026613ae0099815480266013200c380618032e0196010582d5804160b66010582da8041600fa010583d880416026a010580c5804160276010580b78041600b601058372804160b06010582bf8041601b6010580808041601ce01058071804161176010584ac8041610da0105849d8041610ca010583378041617c2010584bf8041610f60105810383022020307cf0080c1ef40203059d0080c20540203014503ef4032e109e00cb84eb8032e018600cb82c58032e055e00cb81568032e043e00cb84458032e044a00cb81118032e044200cb81438032e019601018337804060cd60101843c804060cce01018083804061876010180808041601c60105845d8041612b2010584368041610ca010580788041617c20105834180416040e010584b980416148a0105806d829820203066b0080c213c020309d70080c180c020301010082c0414022b018b008ac03c4022b06d503414041e0cce010782c58041e109e010781578041e055a0107810f8041e01f60107809d8041e00b6010784268041e106e010782c18041e110e010784448041e14ca010780f68041e0bea09288082c213c020b02ad0082c0404020b018b0082c04ec020b07bd0082c195c020b0c3b0082c2ee4020b059d0082c052c10c1010183d8804060f660101841b8040605420101814e8040611120101807f80406110e0101852e8040603da010182fa804061206010184188040603ae062c807fc162c01ff0581007fc213401ff0809007fc03ec01ff0159031d403c60cd600f18302803c60c5e00f182c5803c6109e00f18156803c60c0600f18432803c60d3e00f18058803c6110e00f18068803c6026a00f180c5803c6027600f180b7803c600b600f1861d803c60ade00f182b9803c60b0600f182bf803c610f600f18562803c6187200f18079803c60d1a00f1858382f8201a3084f0068c0ab401a307b10068c27c401a302a10068c042c01a308890068c1a3401a301ed0068c0764120500cb84278032e13ae00cb80618032e0b1600cb81578032e055a00cb810f8032e111a00cb833a8032e0ce200cb83368032e044a00cb81118032e044200cb81438032e0ce600cb849d8032e0e2200cb84d28032e045600cb84328032e0d3e00cb80588032e0f6200cb83d98032e13e200cb81508032e021600cb84cd8032e0b7e00cb83468032e0b7600cb806580346052e00d180738034601c600d1845d8034610de00d1861d8034601f600d1807c8034600b600d182c1803460afe00d18068803c60fa600f1831b803c604d600f1813d803c6011600f18532803c614aa00f184bd803c6040e00f1840382b8201a3088d0068c19d401a306710068c10e401a308910068c2c1c06f900cb81508032e0e2200cb84328032e0b1600cb84278032e055e00cb81568032e043e00cb84468032e0cea00cb83388032e0cda00cb83de8032e030a00cb80c08032e031200cb802d8032e187600cb831d8032e0f9e00cb82c18032e0afe00cb806d8032e052200cb8065803460c6e00d1813d80346011600d1861a8034614ca00d1852980346105204148065c162c019701850065c016c0197057f0065c213c019702ad0065c062401970c3b0065c0a84019707110065c2194019709410065c30d4112100c382c58030e109e00c381578030e055a00c3810f8030e111a00c3833a8030e0ce200c381438030e022e00c3808e8030e023200c3843c8030e078e00c382448030e0d7200c383378030e0d0600c383338030e127600c383888030e136200c384cd8030e00fa00c382d88030e117600c383198030e026a00c3809d8030e00b600c384268030e0c7600c383e78030e0b0600c384438030e01b600c381488030e14ca00c384148294a01330287004cc213c013302af004cc0ab401330221004cc087c01330223004cc08940133006f004cc162c013300990061c16cc018705b50061c16c4018706330061c04d40187016f0061c016c0187084d0061c20ac018706e50061c160c0187041b0061c036c018703210061c0d340187025b041440266050e0099842780266055e009981568026604420099810f802660446009981128026600de009984eb802660c060099804c8030e10fa00c382388030e07ae00c3826f8030e127600c3808e8030e0d0600c383888030e045600c380588030e0d3e00c383d88030e0f6600c384f88030e083600c381508030e021600c3814e8030e088a00c383468030e0c0e00c380f68030e0bea00c383a68030e106200c380ed818b201330287004cc213c013302af004cc0ab401330221004cc087c01330223004cc08940133006f004cc162c0133088b004cc275c0133014d004cc02540133093b004cc19bc0133066b004cc21e401330667004cc0474013300b9004cc02ec01330865004cc0264018706830061c175c018706d50061c25cc018701850061c060c018702950061c036c0187005b0061c010401870a530061c160c0187026f0061c197c14c900bb8070802ee01be00bb84ac802ee124a00bb80b6830ea0173066b005cc05340173058b005cc2024017300b9005dc1604110d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b88065c1814019702050065c18bc0197084f0065c275c019706030065c19cc0197093b0065c21bc019706990065c28040197087f0065c01cc08290039808c800e6022e003982c5800e6109e00398157800e6055a0039810f800e6111600398112800e6044600398110800e6050e003984eb800e6019600398073800e602e60039801c80456017601158083804560b66011582d8804560db2011580b7818ca020f08650083c162c020f084f0083c275c020f0b5b0083c26c4020f08c70083c24ec020f03a50083c19bc020f020d0083c19ac020f0a450083c05f4020f06670083c2984020f01690083c036c0e6d00cb808c8032e022e00cb82c58032e109e00cb81578032e055a00cb810f8032e1116) (ReplayFast.packedGroup 2 0xcb83028032e040a00cb83178032e0b1600cb84278032e13ae00cb81578032e055a00cb83018032e0b6600cb803e8032e0b6200cb83198032e026a00cb809d8032e00b600cb84268032e0c7600cb82bf8032e01aa00cb8065804560cde011583358045610f60115844380456167a))))
def a10 : List (Nat × Nat) := [(28,0x7f03e41c00c906082e815e09204001fc0fa07103781840a004c02080f8060020), (76,0x1fc0f907803801920c1057024810007f03e81c40a004c02080f8060020), (92,0x63407c83241820ba05702000fe07d037017809804101f00ec060020), (93,0x3811abc1c008003f81f40c205f0280114076020), (97,0x70307f03e41c80cc06082bc12408003f81f40e206f032017809804802080f8060020), (101,0x7c83901a80cc06082ec15e0a2049021010007d03881940c205e028013809804802080f8060020), (104,0x7563969c0cbf017007803041760a904001fc0fa0710370140082030), (120,0x75638198d01f20f007203501820bb049021010007f03e81c40dc064030814009804802080f8060020), (127,0x10007f03e81c40dc06d03081780a004101f00c0052020), (128,0xbf058010007f03c01b80cc06102f01500a004801f00d8040018), (130,0x3811abc28208003f81f40c205e0280104076020), (131,0x70307f03e41c80d4066030415e09204202000fa07103781a80cc064030813009004101f00c004001e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3982c5800e6044a0039826d800e6029a0039805c800e6011e00398038800e600ea003981d0800e60072006f8105801be0966006f82bf801be1846006f802d801be0062006f80c2801be145a06e8801cc213c007302af001cc0ab40073021f001cc147c007303a1001cc136c0073014d001cc0a1c0073096f001cc24ec0073066f001cc19ac00730667001cc0fbc00730309001cc162c00730225001cc0884007309d7001cc291400730a59001cc00e400df04b30037c15fc00df05670037c016c00df006d0037c05a400df01850037c1ff400df07f90495400e6109e00398157800e6055a0039810f800e60742003980a6800e6050e003984b7800e6127600398337800e60cd600398333800e607de00398440800e60b1600398445800e6044a00398110800e613ae0039854d800e61812003980e0800e612f60039816f800e60b060039832d800e602d2003980c2800e60ff200398515800e60b3e06a88004c2234001306750004c19c40013066d0004c19a40013084f0004c275c001306030004c0a14001300530004c01540013004b0004c014400130009001cc02f4007300cd001cc00e400df0ba70037c01bc012b0605004ac0234012b066f004ac19cc012b086f004ac2fec012b0219004ac07ac012b0733004ac302414e1006f8028801be0096006f8142801be1676006f826c801be093a006f8166801be03820c08801cc014c00730285001cc223400730675001cc19c400730b97001cc2cd4007303c7001cc120c007302c7001cc070418110015842780056055e0015815680056000e0015810f800561116001585c1800561762001581128005604460015811080056050e001584eb80056002a00398037800e601320039801c8025601860095807180256012a00bb8388802ee017600f184ac803c6127600f18436803c6187600f18337803c610fa00f1807d803c60cd600f18102803c6109a00f18443803c6115e0a00804ac038c012b00e7004ac0384012b00df004ac213c012b02af004ac0ab4012b021f004ac0a1c012b0865004ac025401e305b30078c01f401e307b10078c22ec01e30be10078c04d401e3093b0078c21b401e3020d0078c19bc02f900958432802560b160095842780256055e0095815680256044a0095811180256043e0095811080256050e009584eb802560c060095804a803c60c5e00f18102803c60c0a00f18083803c60cde00f180788042e011a010b83418042e0afe010b836a8042e030a005a8083c0814020f08650083c213c020f02ad0083c19cc020f093b0083c21bc020f09a50083c08ac020f06430083c1904020f0a010083c02c4020f09f10083c1e4c08110095843280256109e0095815780256055a0095811280256043e0095811080256050e009584eb80256012a0107849d8041e10da010783378041e10fa010783358041e0cce0107852a8041e041a010785228041e02fa010785308041e00c20107807d8041e02d2010780c28041e0cb2010783fb8041e18760107836a8041e0abe09528061c2e0c018700070061c0054018702870061c213c018702af0061c0ab4018702210061c087c018702230061c089401870bb10061c01bc018700990061c00e40187027f0061c162c018706030061c0aa4018700d50061c030c020f07110083c24ec020f066f0083c041c0217087d0085c0814021706050085c22bc0217010b008ac1ec4022b0135008ac062c022b005b008ac03cc022b057f043d4042e0542010b80888042e01fe09328083c0a1c020f084f0083c1c44020f093b0083c19bc020f066b0083c199c020f058b0083c0abc020f02ad0083c087c020f088b0083c0534020f065d0083c0414020f08090083c0624020f018b0083c0634020f084d0083c15cc020f05830083c18ec020f07cf0083c1ec4020f07e90083c221c020f0a650083c036c020f02910083c0a84020f08890083c2974020f08290529403560b5600d582d98035600fa00d583d880356026a00d580c580356027600d5802d803560b0600d582bf804020187027f0061c162c0187084f0061c0abc018702ad0061c0894018702230061c0884018702870061c275c018700c3006ac0354020f093b0083c19bc020f00f10083c1a0c020f09ab0083c0a84020f01110083c03fc126500d58432803560b1600d5842780356055e00d5815680356043e00d58446803560cea00d58338803560cda00d584d280356045600d580588035613e200d583d8803560f6600d5815080356133600d5849e803560b7600d583de80356030a00d580c48035600b600d5861d803560c7600d583e7803560b0600d582bf80356186a00d5806d80356052200d5853280356082a00d5841480d1a01870a510061c21940187058b0061c0a1c0187084f0061c02540187093b0061c19bc0187087d0061c19ac0187014d0061c1974018706670061c20240187018d0061c1ab40187056f0061c15cc018705830061c15fc018705810061c1c2401870c390061c21ec018708870061c065c018705f504c640256109e0095815780256055a00958111802560d3e0095813f80256043e00958446802560cea009584d280256012a00c381158030e016200c383598030e0f6200c384f88030e083600c381508030e021600c382228030e12f200c383468030e0c0e00c380ea8030e0bea074c801cc162c0073084f001cc0abc007302ad001cc087c0073088b001cc2ec400730225001cc088c00730221001cc0a1c00730117001cc0464007300390061c0814018708af0061c030c01ab00e7006ac05cc01ab00cb006ac041c01ab0959006ac165401ab05d9006ac164c147900cb82d98032e0b6200cb836c8032e02de06328061c0814018701190061c045c0187011b0061c09fc0187058b0061c222c0187084f0061c275c018702ad0061c032c01870b5b0061c26c4018700c3006ac2fec01ab0a01006ac24ec01ab08cf006ac2b3401ab066f006ac213401ab0979006ac019c01ab00fb006ac044401ab09ef006ac20b401ab0c3b006ac1b040b19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb868037c181400df062f0037c0a1c00df084f0037c25bc00df093b0037c19bc00df066b0037c199c00df011d0037c0abc00df02ad0037c087c00df03ef0037c162c00df02250037c180c00df00910037c12cc00df05f90037c080c00df0be50037c061400df017f0037c060400df005b0037c213400df05830037c10ac00df032f0037c096c00df01970037c1e3400df0a550037c07dc00df026b0037c003c00df02df0037c07140fd500398427800e6055e00398156800e6043e00398184800e607de003981f6800e6050e003984b7800e6127600398337800e60cd600398333800e60d5a00398331800e60d2200398242800e6023a003984eb800e60a5200398341800e6111600398368800e60d56) (ReplayFast.packedGroup 2 0x1c6109e00718157801c6055a0071810f801c60966007182fc801c60c0a007181f7801c60b1600718112801c6044600718110801c613ae0071802d801c6109a007182c1801c6085600718197801c604ba00718628801c604b6007180cb801c60c36007183b3801c604660071811b801c60c1600718316801c603c6))))
def a11 : List (Nat × Nat) := [(4,0xfe07e03e41e00e407003501980c104902100fe071028813008203f), (10,0x1fc0fc07c83c018209203f81f40e20500260104060020), (28,0x1fc0f907003241820ba057024810007f03e81c40c004c02080f8060020), (55,0x7c83801a00c906082ec12408003f81f40e2064030017809804101f00c005e020), (56,0xa003e41c00d006783241820be05d824810007d038818009804101f00d8060020), (101,0x8003e81e80e20650280114078030), (106,0xc504001fc0f007103701940c205e028012008a04101f00f0060020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9806f803a601c200e98076803a601d200eb8432803ae07ae00eb804a803ae124a00eb80b48213201d300e70074c0a5c01d3084f0074c0abc01d302ad0074c089401d3021f0074c088401d302870074c275c01d300c30074c018401d3006d0074c05a401d301850074c03a401d7087d0075c0e3401d704d90075c0b3401d7093b0075c1c6c01d70a450075c070401d708bb0075c0d3401d707590075c09bc150500e9814b803a60b1600e98427803a6055e00e98156803a6044a00e9810f803a6050e00e98301803a6029a00e9855f803a6145600e983ea803a6106600e9845d803a617c200e98153803a6054a00e98020803a610da00e9838d803a60f1e00e98137803a6043a07588061c162c0187084f0061c0abc018702ad0061c08940187021f0061c08840187005b0061c2134018705690061c15bc018705730061c160c0187057f0061c02b4018700c30074c0e3401d304d90074c0b3401d3049d0074c0704181100c380a68030e165600c383ea8030e02ce00c380208030e04de00c3805c8030e017600c3838d8030e0eb200c380e08030e037e02b4805dc223401770675005dc19c40177066d005dc19a401770375005dc0dc401770a6f005dc0ae4017701ed005dc0714017706c703cf402e6085200b981cf802e605ba00b9822b802e6038209908056c120c015b02c70056c103c015b03190056c1b1c015b01c503f540266109e009981438026600de009982c580266055e0099815680266043e009983018026600ea0099802d80266109a0099804a802660afe0080804ac22e4012b03bf004ac097410cd008182c58020600b6008182b9802060ade008182b480206109a0081842780206055e0081815680206044a0081810f802060442008184eb8020600e20081800c802060102009581c68025609b20095816680256093a009580e0830220103058b0040c213c010302af0040c0ab40103021f0040c2234010306750040c19c40103066d0040c0894010302210040c275c0103014d0040c02e4010308fb0040c2cac0103066f0040c060c0103018d0040c19cc01030bdb0040c2aec010307d50040c21bc0103027b0040c0a84010300db0040c022c01030a530040c291414a900758156801d601f6007580c2801d617e6007582ca801d60b2607cc800cc162c0033084f000cc0abc003302ad000cc08940033021f000cc016c0033084d000cc15a40033056f000cc15cc00330583000cc006400eb04d9003ac0b3400eb041b003ac0c8400eb06c7003ac07140fd500198446800660cea00198338800660cda001980a68006611f600198595800660306001980c68006617b600198020800661576001983ea8006604f60019813780066003200758150801d6052a00758045801d614a60075832f8299200e3058b0038c213c00e302af0038c0ab400e302250038c087c00e304830038c0b1c00e304710038c1b1c00e3014d0038c202400e305830038c160400e303190038c103c00e301c503f5401be022e006f808e801be0232006f84d8801be10f2006f849d819ba0073058b001cc213c007302af001cc0ab40073021f001cc222c00730bb1001cc088400730287001cc25bc00730309001cc0fbc007303ed001cc12140073093b001cc04740073066f001cc19ac00730667001cc1ab400730663001cc1a44007300390037c18bc00df06050037c01bc00e305b30038c16d400e3007d0038c020400e305b10038c023c00e306970038c1ed400e30a0b0038c0aac00e3014b0038c21c400e301350038c0e8400e301bb0038c016c00e302070038c07f400e3057f0038c17e40965006f8427801be055e006f8156801be043e006f8184801be07de006f81f6801be050e006f84b7801be1276006f8337801be0cd6006f8333801be0d5a006f8331801be0d22006f84eb801be0a52006f8341801be090a006f8445801be0da2006f8355801be051a006f82c5801be00de00718038801d6040600758103801d609660075852a801d60afe0075802d801d600d2007580b4801d200e3028d0038c213c00e302af0038c0ab400e3021f0038c121400e3006f0038c088c00e3088b0038c1b4400e306ab0038c1a7c00e3062f0038c0c2400e303ef0038c0fb400e302870038c25bc00e3093b0038c19bc00e3066b0038c199c00e306ad0038c198c00e306910038c047400e309d70038c14a400e306830038c162c00e302250038c088400e30071004ac15fc012b064d004ac016c012b0061004ac01a4012b0169004ac0614012b0075004ac0e84012b0095004cc02fc013300ad004cc0b7c013307d3004cc1c84013301c1004cc1fac17a5009581d0802560a52009583418025607de009581848025611160095828f80256148a0095852c802560ede0095804a802660b1e009982c8802660b2a009982cc802661506009983f0802660fde009980758205a012b0297004ac0474012b06d1004ac1aac012b0697004ac0244012b07db004ac2ae4012b059f004ac266c012b0919004ac168c0ef100918155802460292009180a5802460d1a0091843880246048a093e803ac047400eb0aa7003ac165400eb05d9003ac01fc00eb06e5003ac1cc400eb099b003ac00a40fa500718302801c60c5e00718427801c6055e00718156801c6043e007181f7801c60b1600718112801c6044600718110801c613ae00718259801c60bf200718038801d6074200758549801d60c16007585c9801d60376007585c3801d60352007580d6801d603fa0075813d801d6065e00758316801d60556007582c1801d6170a0075802d801d608b200758033801d602d20ade8038c213c00e302af0038c0ab400e3021f0038c12cc00e305f90038c181400e3062f0038c0c2400e303ef0038c0fb400e302870038c25bc00e3093b0038c19bc00e3066b0038c199c00e306ad0038c198c00e306910038c047400e3058b0038c222c00e30aa70038c03a400e3007f0038c147c00e307310038c01c400eb0069003ac05a400eb07ad003ac1fe400eb027b003ac0aac03fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20b0075c105401d707330075c2644087900718427801c6050e00718037801c60b1600718157801c6055a00718112801c6043e0071803a801c600e200eb802d803ae109a00eb800c803ae0ad200eb82b7803ae0ae600eb82c1803ae0afe00e98074803ae071a00eb81058127201d3088d0074c19d401d306710074c19b401d3014d0074c23ec01d30b2b0074c060c01d3018d0074c02e401d30bdb0074c2aec01d307d50074c02ec01d3027b0074c0a8401d302950074c036c01d3020b0074c022c01d30c330074c1ccc01d303470074c067408790099842780266050e009980378026600720099806680266017a0099814680266055e0099815680266043e0099844580266176200998301802660132) (ReplayFast.packedGroup 2 0x1d7014d0075c28ac01d707d50075c0a9c01d702a503c7402ee042200bb82c5802ee109e00bb8157802ee055a00bb8112802ee043e00bb802d802ee109a00bb82b7802ee0ae600bb82c1802ee0afe00bb8056802ee017600eb8595803ae071a00eb810581272017700b9005dc02ec01d7))))
def a12 : List (Nat × Nat) := [(12,0x5001f80d006483041740a204902000fe07d03881b80bc04e026010407c030017808003e010), (28,0x1fc0fc07c83801920c105702480fe07d03881800a204c02080f8060020), (55,0xe282b80fe0710378190098048), (56,0x3f01a00c906082fc1740ae051024810007f03e81c40c806102f013809804101f00c0040010), (58,0x7142820ba04001fc0fa06e03201840bc04c024010407c020), (64,0x2800fc07c83401920c105f02e815c0a204902000fe07d03881b80c205e027013008203e01b00c0040010), (72,0x7563969b641c00de06e033c17609f03f81f40f6060), (74,0xfe07e03e41980c905c028c098028), (76,0x7f03f01f20e0064830417c0ba05702480fe07d03881900a204c02080f8060020), (86,0x1a00cc064830415c0a2049021009c04c01700a0030010), (92,0x6803381980c1051024809c04c01600a003c010), (93,0x2800fc06803241820bf05d02b814409204001fc0fa071027013008203e018008003c010), (97,0x14007e03c81bc0d0064830417c0ba057028812408003f81f40e205c027013008203e018008003c010), (116,0x1f80d006603241820bf05d028812408404001fc0fa07403881b80c205e027013007c03c01b00c805e0280120078030010), (117,0x2fc17c08003e41920b804001fc0fa06e02e00f807803b)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2184278008613ae002181438008600de0021814680086017a002180668008601d2002180c2800860daa002183418008602d20021807d800860b160021815780086055a0021810f80086111a0021833a800860ce20021844580086044a0021811180086044200218301800860b020021808580086052e002180738008601de00218076800860042014f80618053e0c9a014f85a98053e02da014f80b08053e040e014f838d8053e02e2014f80e08053e037e02b48061c039c018702970061c213c018702af0061c0ab4018702250061c087c018702210061c275c018701150061c030c029f031f00a7c0e0c029f073300a7c0714029f020700a7c1c6c02e100c380738030e052e00c384278030e055e00c381568030e044a00c3810f8030e044200c384eb8030e0c0600c381018030e0186014f83638053e029e015980e083022029f00e700a7c162c029f084f00a7c0abc029f02ad00a7c087c029f088d00a7c19d4029f067100a7c19b4029f066900a7c0894029f022300a7c0a1c029f09d700a7c180c029f0a6f00a7c2f84029f025b00a7c0654029f085900a7c0714029f07f900a7c1fb4029f075d00a7c1bf4029f02ab00a7c186c029f01e30394400860c060021814380086109e0021815780086055a0021811180086044a0021810f80086111600218446800860cea002183388008600de002180748008601f6002180c28008602160021807380086052e002182c08008613ae0021836a800860d06002180b48008600d20021802f8008600c2002182c5800860442002184898008602b2002183268008616a6002180b0800860042014f83638053e029e017b80b6805ee040e01718570805c61472017180dd8182a02db02af00b6c0ab402db021f00b6c0a1c02db0ba101be40086111a0021833a800860ce200218336800860cd20021816380086057a00218538800860042016d8357805b6040e016d8522805b60fe2016d8332805b6056e016d8349805b6134e081e80b0c21b402c30ac700b0c22ec02c305d90562405660b02015984898056601ce0159814b805660b1601598446805660cea01598338805660cda015984278056613ae0159808a80566024e0159836380566029e015980a2805660706015981038056615c20159851c805660376060a80a2c080c0289014f80738053e111a014f833a8053e0ce2014f83368053e0cd2014f81568053e0382014f80e18053e06d2014f83588053e17c2014f819e8053e0cc6014f82cc8053e137a014f83f78053e0d2209a680a2c1b1c028b00e700a2c3024028b0a5500a2c2f84028b084900a2c26f4028b011100a2c099c028b06b700a2c07bc0ec9012784468049e0cea012783388049e0cda012783348049e109e012784eb8049e0e66012785388049e0406012785498049e148a012783058049e056e012785c98049e04da0a86808ac12c4022b02dd008ac0e7c022b0203008ac2a4c022b0721008ac0704022b0759008ac06ec0c15010b84278042e00de010b836a8042e0c0a010b83178042e055a010b83dd8042e0f7a010b80798042e0292010b80a58042e0216011584dc804560282011584638045610c2011582c982eaa0217006f0085c0ab4021708910085c21ec0217066f0085c24ec02170ba90085c164c02bd010785cf8041e0b260a4c8078c061401e301690078c120c01e3086d0078c2f9c096100e98302803a60c5e00e982c5803a6109e00e98157803a6055a00e9810f803a6111a00e9833a803a60ce200e98336803a60cd200e98112803a6044200e984eb803a60c0600e9802d803a6109a00e982b9803a60b0600e982bf803a600e200e98040803a6031a00e9804c803a6040600e98079803a6052e00e98073803a6018600e98074803c6038200f180e2829ba01d306c70074c302401d307eb01b84030e111a00c3833a8030e0ce200c383368030e0cd200c385388030e056a00bb80df805ea01330415004cc0c7c01330733004cc07c401330193004cc1b1c013301c503b240206013200818040802ee022200bb8372802ee01b600bb805d8030e038a00c380e180c42010300810061c0714018703170061c0c54018705f50061c0974151d0099804c8030e022200c383728030e01b600c3805d8030e0d8e00c383f58030e062a00c381a08030e04b60858805dc223401770675005dc19c40177066d005dc19a4017702bf005dc0ad401770a75005dc096c105100998040802660d8e009983f5802660812009980f7826b2010302bf0040c0b0c010302b50040c07b4010305f50494401c60c0600718214801c605ba00718196801c603e2007180c9801c604b6007180e2801c61252007182ff81d7200330b83000cc001c00330015000cc213c003302af000cc0ab400330221000cc087c00330223000cc089400330009000cc00e400330bb1000cc180c00330071000cc16cc003305b7000cc16d4003305b1000cc02040033084d000cc0254003300cd000cc02f40033028d000cc213c003309d7000cc006401330297004cc039c013300ed004cc02ec01850081809a8020602d20081855e8020610560470800cc162c0033084f000cc0abc003302ad000cc08940033021f000cc016c0033084d000cc15a400330583000cc15fc003300ad000cc0474003300190040c03a40101007185c1801c6000e0071800a801c6109e00718157801c6055a00718110801c6043e00718111801c6044a00718004801c60072007185d8801c60c060071804c801c6041e00718038803c6078e00f181eb803c6012a00f18459803c6109a00f181e1803c600ce08428038c084c00e302110038c083c00e3084f0038c0a1c00e3006f0038c033400e300bd0038c0a3400e3058b0038c0abc00e302ad0038c089400e3021f0038c180c00e300710078c039c01e300ed0078c02ec01e3005f0078c05a401e301850078c03ac01e3087d0078c0e3401e304d90078c0b3401e3093b0078c1c6c01e3020b0078c1e7c01e307650078c22ec01e3049d0078c0c8401e302670078c15fc1379) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe70085c0384021700df0085c213c021702af0085c0ab40217021f0085c0a1c021701c10085c070c02170be10085c0cf4021705990085c26f402170a870085c29f4021707ef0085c1554121d00f18427803c6050e00f18037803c601d200f180c2803c60daa00f1807d803c60c0a00f18317803c6055e00f18156803c6043e00f18445803c6044a00f18111803c60c0600f183dd803c60f7a00f18079803c6029200f180a5803c6054e00f180788042e0216014f84dc8053e0282014f84638053e10c2014f82c982eaa0217084f0085c0abc021702ad0085c0894021702230085c087c021702210085c180c021704150085c1ccc0217025d0085c07c4021707050085c1b1c021707650085c087413b5) (ReplayFast.packedGroup 2 0x30e01ce00c3814b8030e0c5e00c382c58030e109e00c381578030e055a00c3810f8030e111a00c3833a8030e0ce200c383368030e044a00c381118030e044200c381438030e13ae00c3808a8030e0186010b82c18042e024e010b83638042e0216014583f580516028a04148085c160c0217))))
def a13 : List (Nat × Nat) := [(12,0x3f81f80f907803041740ae04901fc0fa0710260104060020), (16,0xfe07c83241820bb057028812408003f81f40e2064030814409804101f00c0052020), (56,0x1f20ce066032418204e02600a0030010), (64,0xbe03e41a00cf06603241820a2049021010007d03a01c40c204c01e00a0030010), (76,0xd006783301820b6051024810804c01b00a0030010), (93,0x1bc0cf06283041700b7051027c132092), (97,0x17c08e04601f20d006483041760a204902000fe07d03881840be05c02c013809804101b00a0040010), (116,0x14007c83401920c105d828812408003f81f40e206e030813809804101f00c0040010), (120,0x3e41a00c906082ec15c0a204902000fe07d03881900c205e027013008203e01800a0040010), (131,0xbf05801fc08003f81f40dc064030817808a03e01b8088040012), (138,0x7c83c81bc0d406703301820bb051024810804e02600d803c010), (176,0x17c06703300fe07d03881980c806102f813809803c), (184,0x7903781a80cf05f02ec1440a004f824811c084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3070040c1814010302ad0040c03cc010301070258401fe051a007f805e801fe019a007f801c801fe02d2007f82c5801fe109e007f8157801fe055a007f8112801fe0446007f810f801fe0442007f8143801fe13ae007f803f802060c86008183208020601320081814b80206010200ad8056802fe15da00bf8166802fe083600bf83f5802fe04220a008056c0614015b01690056c162c015b088b0056c213c015b09d70056c01d4015b01170056c0464015b011f0056c26c4015b0acd0056c2124015b093b0056c00ac015b066f0056c21f4015b087b0056c2adc12590081842780206055e008181568020604460081805e8020600fe008183218020602d20081803280206019a00818146802060b160081810f80206111600818143802060b0200818040802b60b6600ad82da802b615da00ad844b802b60dca00ad8166802b604ce00ad806d802b603d600ad83b6802b6069a00ad80cf81d92010305810040c0614010301690040c0194010300cd0040c162c0103084f0040c01d4010301170040c04640103011f0040c0204015b09b10056c2124015b093b0056c21f4015b0ab7049640266049e0099812680266046a00998119802660c36009981228182a010301170040c0464010301210040c047c010309b10040c24ec0103066f0040c21f40103066b0040c21ec01030abb0040c199c010302090040c15ec01030a570040c1f24010301eb0040c09dc0c9d007f80c2801fe02d2007f82c5801fe055e007f8156801fe043e007f8143801fe09b2007f8436801fe1056007f855f801fe0e22007f84d2801fe1176007f84a882fca0073058b001cc213c007302af001cc0ab400730225001cc088c0073021f001cc016c0073084d001cc160c0073057f001cc01c400730099001cc19040073002b001cc0afc00730315001cc07ac007301c503cf400860b160021842780086055e0021815680086043e00218445800860da200218112800860446002181438008613ae002183018008612de002182948008607de0021835580086127600218341800860cde0021801c8008609b600218102800860c0a00218010801fe05be007f80f5801fe0c8e007f85fd801fe182a007f803f802060a3e008181518020602d2008180c28020615ae00818040802b60b2a00ad82ec802b600fa00ad8372802b6158a00ad80c3802b60d3e00ad8150802b6022200ad82fd802b60d1a00ad822c802b603be074c8040c136c010306050040c0fbc0103088b0040c258c010308dd0040c03cc010307bd0040c0504096500218102800860612002181f78008607da00218335800860cce00218356800860cc6002183488008604fe002182c580086109e002184eb80086017e0021828f800860042008185fd802061402008180328020600ce008184bc8020608560081808880206178e008182b2802060f82008182c08020604f6008182ab8020613920081813b82c0a0073084f001cc0abc007302ad001cc087c007303ef001cc0a340073058b001cc222c00730225001cc088c0073014d001cc00e40103011b0040c02fc0103008f0040c0b7c010306470040c01fc010301690040c0614010307f90470401fe07de007f82c5801fe00b6007f8426801fe0afe007f8215801fe005604b2801cc053400730287001cc213c0073096f001cc24ec0073066f001cc275c007302af001cc0ab40073021f001cc14a400730683001cc222c007306d1001cc1aac007303ef001cc22040073058b001cc089400730223001cc08840073051f001cc190c00730641001cc008400730169001cc061400730987001cc1fe400730ac3001cc28ac00730297001cc167c0073024d001cc08cc0d51002181f7800860b160021802d8008602fa002182bf80086041204b2800cc2e0c0033084f000cc0abc003302ad000cc001c00330221000cc087c00330223000cc089400330015000cc00240033028d000cc2ec400330603000cc00e4003300bd000cc0334003300190010c008400ff05b3003fc16dc00ff05b1003fc01fc010308b70040c0f1c010300950040c0f340103011d04d4401fe109e007f8156801fe0b62007f8157801fe00fa007f82da801fe0b66007f82c5801fe044a007f8111801fe043e007f8110801fe050e007f84eb801fe00fe0081809a8020602d2008183da80206157a0081836c802060dca008181518020610f20081824180206058e008180a58020601b600818337802060d8e008181a18020612760081837880206117e0081834c80206049a00818128802060c26073e803fc162c00ff084f003fc0abc00ff02ad003fc089400ff021f003fc016c00ff084d003fc03a400ff0583003fc047401590021842780086055e0021815680086043e00218143800860c0600218037800860042007f8139801fe05ea007f845b801fe116a007f804a801fe079a007f81b5801fe109a007f8073801fe01f6007f80c28041a0043084f0010c0a1c0043006f0010c0334004300bd0010c0a340043058b0010c0abc004302ad0010c08940043021f0010c0884004309d70010c03a4004300610010c017c004301690010c008400ff00f1003fc0a5c00ff00e7003fc03bc00ff00ed003fc030c00ff057f003fc02e400ff007f0040c0204021705970085c22ec02170be10085c24ec021702070085c1c6c0217066f0085c05c40217066b0085c199c12f5007f8073801fe052e007f8157801fe055a007f810f801fe111a007f833a801fe0ce2007f8336801fe0cd2007f8112801fe0442007f8143801fe1226007f8085801fe024e007f80e0801fe0386007f81b4801fe0d62007f85f0801fe067a007f8331801fe0b32007f803f8051610b6014583f7826d2024f06c70093c1fac024f03710093c081c02e1010b84468042e0cea010b83388042e0cda010b83348042e057a010b85388042e0d5e010b81038042e148a010b83328042e056e010b83498042e10b6010b83fb8042e0ac2010b83f78042e002e06fe805cc039c0173086d005cc02e4021708bb0085c04441091) (ReplayFast.packedGroup 3 0x83831c8020e05860083852b8020e05660083815e8020e057e008385388020e0222008385e38020e0aca008384f78020e0f82008383338020e0d5e008382c08020e10920083813d8020e0aae008383358020e0cca008384e58020e1392008383378020e0d26008382c68020e04ee0083849d8020e0dfe00838041802b60f8600ad82a9802b6149607d08040c0814010301350040c213c010309d70040c0ab4010302dd0040c07ac010306470040c3054010302a30040c0204015b05b30056c16c40f690081831780206030a008180b48020601f6008182c580206109e008184eb802060c0600818040802b6052e00ad8073802b602c200ad808a802b60c9a00ad805c802b60b020b528040c0fa40103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398146800e60b1600398427800e6055e00398156800e6043e00398446800e60cea00398338800e60cda00398334800e6044a00398111800e6044200398143800e613ae0039801c8018e00c6007f8032801fe00ce007f80b4801fe00fe00818102802060102008383218020e0c82008385fd8020e14020083804c8020e0f26008380f58020e052e) (ReplayFast.packedGroup 0 0x398066800e6017a))))
def a14 : List (Nat × Nat) := [(12,0x1fc0fc07c83c01820ae04901fc0fa0710260104060020), (16,0x1fc0f907003241820af04902000fe07d03881800a204c02080f8060020), (28,0x1fc0f9064830415e0a204902000fe07d03881840a204c02080f8060020), (76,0x7903b81c80de06a034019e0c9051024811c04e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2870007c19fc001f08cd0007c1c44001f093b0007c19bc001f00150007c14d4001f09d70007c1a14001f0b830007c14ac001f03f50007c222c001f06030007c122c001f011d0007c003c0027028d0009c02f4002700cd0009c148c002702e30009c1b1c00270013000cc00640103005f0040c03ec010301350040c0614010300390040c01fc010307bb0040c1ef4010300210040c01f4010301230040c1384010304b90040c181401e5007f8146801fe0cfe007f8466801fe109e007f8157801fe055a007f810f801fe07ea007f8445801fe044a007f8110801fe052e007f8073801fe01de007f84ac801fe074e007f80e0801fe0fd6007f8217801fe0b02007f803f802060666008183cf80206041e0a48803fc070400ff084f003fc0ab400ff0599003fc26f400ff07a3003fc099c00ff026d003fc1d9400ff020f03ad401f60f76007d83de801f600420bea801cc16cc007305b103da400860b2a002182c981f320027084f0009c0abc002702ad0009c087c002703f50009c162400270b4b0009c0d7c002701ef0009c070c1359000f84278003e055e000f81568003e043e000f82458003e023a000f81108003e0446000f81128003e050e000f833f8003e119a000f83888003e1276000f83378003e002a000f85c18003e0a56000f84458003e001e0013807d8004e030a0013861d8004e1772001384ac8004e0c76001383dd8004e0f7a001382d28004e0b3a08608007c213c001f02af0007c0ab4001f021f0007c122c001f011d0007c0884001f02230007c0894001f02870007c19fc001f08cd0007c1c44001f093b0007c19bc001f00150007c19ac001f06670007c2e0c001f052b0007c0fd4001f088b0007c180c001f000f0009c148c002700e30009c004c004302e30010c0064004302830010c1624004305850010c2d2c0043035f0010c1384004301ef0010c0674004300630010c070c004306f90010c09ac004307210010c28fc004303a70010c0084007308ed001cc16cc007307b1001cc04ac0073018b001cc03cc00730ae7025c40086053e00218519800860ea20021857d800860e9e00218137800860bfe0788800cc213c003302af000cc0ab400330223000cc087c00330221000cc180c0033005b000cc195400330583000cc10bc00330333000cc07c400330705000cc096c003301c5000cc24a4003305ff03ae4004e109e001381578004e055a0013810f8004e001e001382918004e01c6001381108004e0446001381128004e050e0013833f8004e119a001383888004e1276001383378004e002a001383358004e0cce0013829a8004e13ae001383428004e07ea001384458004e0da2001383018004e00260019800c800860aea002182c4800860b0a002185a58008606be002182708008600c600218010800e6085e0039812e800e603da003982fa800e610620039854e818b2004300130010c28fc004302790010c2c74004300050010c16c400430b010010c28cc0e250019808e800660cfe0019842780066055e0019815680066043e00198445800660da20019811180066050e001981548006601aa0019834e80066179a0019801081382001f084f0007c0abc001f02ad0007c0884001f021f0007c088c001f02250007c0a1c001f067f0007c2334001f07110007c24ec001f066f0007c0054001f03f50007c003c003302e3000cc095c003306c7000cc006400730589001cc2d2c0073035f001cc07bc007301c304d640066109e0019815780066055a0019810f8006600b60019832a800660b0600198217800660666001980e281faa001f084f0007c0abc001f02ad0007c087c001f02210007c088c001f02250007c0a1c001f067f0007c2334001f07110007c24ec001f066f0007c0054001f00190007c1384001f011d0007c222c001f06d10007c0aa4001f000f001cc00840073069d001cc01f400730959006a4003e109e000f81578003e055a000f810f8003e09c2000f808e8003e0442000f81118003e044a000f81438003e0cfe000f84668003e0e22000f849d8003e0cde000f800a8003e0cd6000f83338003e07ea000f84eb8003e0c06000f82bb8003e0b12000f85a58003e06be000f8007800e600c60039801c801fe085e007f812e801fe03da007f82fa801fe1062007f854e818b200c7035f0031c0fd400c703330031c25f400c7025b0031c17b400c707490031c23fc00c70191031640086109e0021815780086055a0021810f8008600b60021832a800860b06002182178008606660021812d80086032e00208007c1384001f03f50007c12e4001f000f0031c080c00c700e70031c2914074d00398002800e6109e00398157800e6055a0039810f800e616a200398589800e6040e03a68007c1384001f06050007c0fd4001f04b90007c080c001f05f90007c03cc001f0a450007c05fc001f01810007c0e9c001f000f00fb400860a6a002184278008613ae0021833f800860d0a002182a88008600b60021832a800860ff6002182c180086085e0021825c80086066600218101800860bf2002183c68008618a2002181d3800860d420021807380086001e0a3e800cc04740033067f000cc213c003302af000cc0ab40033021f000cc222c00330287000cc0aa400330585000cc016c00330655000cc160c0033057f000cc10bc00330333000cc12e40033025b000cc065c0033078d000cc0e9c003300e7000cc035400330bcd000cc09ac0033000f000cc0b8c00330257000cc07140fd5001581fa80056109e001584eb800560c06001581428005600a60015802a800560096001580288005610f200158270800560c0a008c8004c2e0c00130bb10004c213c001302af0004c0ab4001300070004c0894001302230004c087c001302210004c180c0013058b0004c005400130009000cc006400430021001cc02f4007300390031c22e400c703eb0031c2e9c00c700950031c2a2c00c701eb0031c069400c702110031c213400c703c30031c1be400c700670031c044400c705650031c09a40f81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2230002c180c000b02830002c15b4000b05890002c1614000b05870002c2d2c000b035f0002c1384000b09790002c0744000b00630002c0814000b0bfb0002c148c000b0b630002c0204000b042f0002c0064000b00bd0002c001405c50019832380066033a001980e181be2000b0005000cc006401070a430041c049400710081812e802060bea0081841880206153a062c800cc2d7c003307b1000cc26fc003302a1000cc18641659001384278004e055e001381568004e043e001383018004e00b60013832a8004e0b06001382bf8004e085e001381998004e0972001380f48004e04ba001380e38004e032e07848007c213c001f02af0007c0ab4001f02210007c087c001f02230007c0894001f) (ReplayFast.packedGroup 2 0x2c09fc000b084f0002c0abc000b02ad0002c087c000b030b0002c0fd4000b03f30002c0a1c000b067f0002c2334000b07110002c24ec000b066f0002c19ac000b06670002c1ab4000b06630002c1a44000b05350002c275c000b06850002c1544000b088b0002c1b44000b067d0002c0894000b))))
def a15 : List (Nat × Nat) := [(2,0x7f03f01f20c906082bc12408003e01c40c204c02080f4060020), (4,0xfe07e03e41e00c104901fc0fa0710260104060020), (7,0x3f01f20f0064830415c09204001fc0f80710260104060020), (9,0xa003f01f20c906082bc10007c038818409804101f00f0060020), (10,0xc680fc07c83901a80cc060824810807f03e013008203f), (12,0x1920c105802bc15a0a204e8248122084), (16,0x58010006102f015408a020), (28,0x5c0100071037019408a030), (49,0xba00fc07c83301920c105d82b412408403e0130038018), (62,0x1d00e046af0bf058010007f03701900c205e02280f8076020), (63,0x8c03f01e40cf064830412208e03f81f00c205f0288130082020), (64,0x3e41920bb05c02c015a0a90510274124084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83048003e148a000f81d88003e071e000f84638003e011a000f83558003e0cde000f83688003e0cee06728004c00140013010f0004c162c0013084f0004c0abc001302ad0004c01dc001300790004c2e0c00130bb10004c001c001302250004c088c001302210004c275c001300090007c0a34001f00c10007c0284001f009d0007c0314001f00b70007c25bc001f000f0009c19e4002706750009c19c4002700910009c26ac002700130032c018400cb00670032c01a400cb006b0032c04d400cb01690032c061400cb01530032c1b9c00cb06e50032c1de400cb029d0032c15cc00cb057d0032c15ec00cb056b0032c052400cb079b0032c1f0400cb00bf0032c040c00cb05bb0032c16fc00cb00950032c00c400cb07bd0032c19ac00cb06b90032c0a5c00cb066f0032c1acc00cb06730032c19dc00cb00650061c1934007d00bf8376802fe0dd600bf8578802fe0db600bf80e1802fe151600bf80f7802fe0d8e09ac8009c213c002709d70009c0abc002702ad0009c0884002702250009c0244002702230009c01e40027000f0009c043c0027058b0009c21340027005b0009c15a40027056f0009c15c4002705730009c160c0027057f0009c2d640027015d0009c06340027016f0009c058c002701650009c059c0027079b0009c1b9c002707c10009c0a74002700950009c00c40027066b0009c19bc002706730009c19dc002706d10009c004c017f08650355400c60cce00318443800c6111200318407800c60bea0a8e8009c162c002709ab0009c213c002702af0009c0ab4002700770009c01e4002702250009c088c002702210009c0a1c002709d70009c0aa4002706d10009c1aac002700bf0009c0a5c00270aa70009c004c006300310061c0194018705af0061c0524018707e30061c1f6c018701470061c167c102900658302801960c5e00658368801960d560065852880196109e0065815780196055a00658110801960d2e0065814e8019613ae0065834180196044600658143801960c0600658154801960d9a006583ec801960b7e00658155801960296006580328030e0c6e00c383e98030e10e200c383088030e0c1e00c3813d8030e04d600c380fd8030e03f200c381298030e042600c382fe8030e047a075e8018c017c0063014d0018c2f6c006307d90018c00c4118d00bf8368802fe0d5600bf8528802fe0e5600bf83dd802fe0f7a00bf846e802fe029200bf809e81b32012b0433004ac117c012b02e7004ac17d4151d009181428024600a60091802a802461732009181e48024606fe0091816480246091e009180e0830220013010f0004c162c00130bb10004c213c001309d70004c180c001300090048c01fc01230091004ac2b74012b07b1004ac15cc012b0135002d402460b160091803f8024601b20091842780246055a009181578024600f20091808b80246023a0091808c80246185a009186138024601220095802d8025601f6009580b4802560c76009580b982aba0123084f0048c0ab4012302af0048c01e4012309b10048c19e4012306750048c19c40123058b0048c01dc012305730048c160c0123057f0048c287c012309750048c2244012302970048c02ec1179007f806c801fe021e007f80bc801fe0f62007f809d801fe02de007f831d801fe02ee0aae8004c043c0013084f0004c0ab4001302af0004c01e400130bb10004c0894001302230004c088400130009003fc003c00ff07b1003fc04d400fb084f003ec275c00fb010f003ec2ec400fb058b003ec26ac00fb0683003ec1ec400fb016f003ec062c00fb02af003ec0ab400fb0077003ec01e400fb0225003ec088c00fb0221003ec180c00fb084d003ec016c00fb056f003ec15cc00fb0583003ec15fc00fb0b81003ec0a5400fb00d7003ec029400fb00dd003ec286c00fb0ac5003ec1f5c00fb0b19003ec017c00fb0065003ec19dc00fb0673003ec19bc00fb066b003ec21ec00fb0667003ec221c00fb0889003ec22dc00fb0a59003ec07b4010100658155801960da20065834b8019611c20065846e801960d5600658438801960d3e00658371801960d1a0065809e801960f7a0065814b80196154e0065800a80196048a006583bb801960122006580db80cfa00bf041d002fc0c8c00bf034f002fc096c1051001581d580056097a0015827280056160e045e8009c2814091d000f808b8003e023a000f808c8003e10f2000f82498003e118e000f83378003e0d56000f83398003e0da206768004c25bc001306790004c19d4001306710004c162c00130bb10004c213c001309d70004c0a14001300530004c01540013004b0004c014400130b970004c307c001308af0004c21e4001304930004c0dfc001305f90004c18140013066f0004c1a0c00130a930004c19cc0013060b0004c19dc001301bb0004c2e4c00130a190004c1b44001301fd0004c06b40013027b0004c1aac001302610004c18b4001309510004c186c00130b850004c1ec400130c510004c10ec0013012f0004c2f1c0821000585c18001617620005842780016055e0005815680016000e000581128001604460005810f800160442000581438001613ae000584458001600120005833f8001607ea00058295800160a6a00058466800160d0a000583888001612760005833780016002a0005800780016000a001380098017e00be00658032801f601f6007d809a801f6030a007d804a801f6051a007d805e801f6019a007d8291801f605c6007d8321801f60c82007d80f5801f600fe007d805c801f6085e007d805f801f60072007d803e8030e09c200c3810282fea017f028d005fc0484017f00ad05ba402e6109e00b98157802e6055a00b98112802e60c8200b98111802e6140200b9810881faa015b01eb0056c1604015b08970056c2114015b02670056c09dc015b07650056c08440c9d00958466802561876009584ac802560106009585ba802560f62009583d9802560f76009583de802560b8a009582dd823b2010705b30041c16c40c65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1585e38005616320015813d80056014a001582ab800560ef20015815580056029200158501800561032001580f5800560c8e0015835f800560ed6001580818005604ee07c88009c2e9c0027084f0009c0abc002702ad0009c0894002702230009c087c002702210009c275c00270013000ac190c002b0641000ac005400cb0bfb0032c1e4c00cb02190032c0ddc00cb0c09021f4005612de0015833c800560cea0015813f800560d660015824f80056088e001584bc825720027045f0009c1394002700150009c181c002701e70009c07440027075105964003e050a000f83018003e0236000f808b8003e0232000f80ba8003e174a000f83768003e0db6000f85008003e1446000f858a8003e15e2) (ReplayFast.packedGroup 2 0x19608660065825e8019609ca006580c780eaa0067010f0019c247c0067000d0019c15ec006707690019c1e9c006707990019c2b14006705590019c154c006708190019c00cc0fcd00158087800560f620015809780056105a001580b780056126a001580968005604fe001582b280056159e))))
def a16 : List (Nat × Nat) := [(2,0x7f03f01f20f006082480fe0710260104060020), (4,0xfe07e03e41e00c105702480fe07d0388104060020), (7,0x1f20f207203801a80c1057828812408403f81f40e206f032018009a03f01e00e806c01e), (9,0xfe07e03e41e00e0064830417c0af049018009c04101d00d805801e), (10,0x70030417c0af051024810808003f81f40e206e03201800a004d02280f007403801b00c005a029), (24,0x5f807403801920c103000b0050010), (25,0x17c09604400fe07d038814009c04d01e00e806002e016808003c011), (47,0x1f20e0064830417406001d00a0038018), (50,0x3e41c00ce06082f815e0a2049018009c04101d00d805001e), (62,0x5001fc0fc07c83801920c104901fc0fa07103701800a004d02080f8060020), (63,0x2000fe07d03881840a004d01f80f0060020), (65,0x5c0100071032814008a030), (74,0x1d00e0067032418206002700b0050010), (86,0x12807703401820af04882380e20680328104060029), (92,0x3c81a00cf064830415e0a90510248122041), (95,0xfc07803901c00d0064830412408403501980c806002700b0038010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d802d801f60ade007d82b9801f60f82007d80b181b9200d3010f0034c162c00d300670034c05a400d307c10034c15ec16b1006581028019601ae006585fd8025200bf04e5002fc107400bf00b90167400d6021e003582c5800d6135600358157800d6055a0035803b800d600f200358393800d6029a003580a9800d6113e0035802d800d6031a003580b7800d602ce003582b4800d614560035832e800d60dce00358020800d60b3e003583ec800d60fc6003582af800d60b5206bc8019c043c0067058b0019c213c006702ad0019c0abc006700790019c0894006702230019c213400670b690019c0184006700670019c04d4006701690019c15f40067057b0019c1b9c006707790019c1e6c006707c10019c040c00670149005f4004e109e001381568004e055e0013803c8004e044a001381118004e11320013808b8004e0232001383768004e0dd60013802f8004e01720a228007c0014001f00150007c02dc001f00c50007c213c001f02ad0007c0274001f00a10007c0024001f058b0007c0abc001f00790007c2e0c001f0bb10007c001c001f02250007c088c001f02210007c275c001f06030007c0a14001f00550007c012c001f00510007c2e9c001f00130007c003c00670033001ac0194006b0069001ac2804006b0605001ac030c082d00338087800ce0b1600338427800ce055a00338157800ce00f2003382b2800ce0f820033801a800ce025e003380b1800ce0dce003383bc800ce16b200338081800ce0292003382be800ce0dda00338375800ce0f36003380f5800ce15e2003385fd800ce148a038e800ac0024002b0005000ac2e0c002b0bb1000ac213c002b02af000ac0ab4002b0007000ac0894002b0223000ac0a1c002b00150019c01f40067011b0019401f6021e007d85d8801f60f62007d809a801f20067027f0019c162c0067084f0019c0ab4006702af0019c01e4006709d70019c0aa4006708990019c045c006701190019c1bb4006706410019c017c00670a230019c28040067002b0019c0814006700330048c127c012303d90048c13b40123057f0048c1b3416fd00338087800ce0b1600338156800ce055e0033803c800ce029a003380198024600b6009182b9802460afe009183eb80246098a009181e78024602de00918366818ca00bf027f002fc043c00bf058b002fc213c00bf02ad002fc0abc00bf0079002fc213400bf0067002fc05a400bf0935002fc231c00bf06ab002fc1b4400bf0677002fc19cc00bf066f002fc19ac00bf0667002fc00cc00bf087d002fc081400bf0bfb002fc07ac00bf0979002fc2b3c101d003380b4800ce126a00338036800ce00ce00338156800ce055e0033803c800ce0e4e003380a6800ce113e0033855d800ce014a003382bd800ce0ad6003383e0800ce17b600338020800ce0ac6003382ae800ce0d7e0812800ac0024002b0005000ac043c002b058b000ac213c002b02ad000ac0abc002b0079000ac2e0c002b0bb1000ac001c002b0225000ac088c002b021f000ac0884002b09d7000ac180c002b0285000ac0164002b0055000ac012c002b0051000ac2e9c002b000f000ac1ec4002b0125000ac00cc002b0015002fc017c012300690048c181401230091006dc030c01b70417006dc1ccc01b70385006dc07a401b7025d006dc2a3c01b70705006dc191c01b701c1006dc09d401b70761006dc09a4163100c382fc8030e167a00c380398030e037200c380f98030e0c1600c380d780dca0123096f0048c19e4012306750048c0abc012302ad0048c0894012300d70048c02440187040b0061c3104087d0091815780246055a0091811280246044600918110802460c06009180e88024601b60091832380246141a0091860a802460ed6009180e0802460c3e0091837c802460c360091838680246160e009180e48105a00d3041d0034c127c00d3038f0034c23240055005f84b78017e0cf2005f833a8017e0ce2005f84278017e055e005f81568017e00ee005f803d8017e044a005f81118017e0442005f84eb8017e0c06005f84b28017e00be00698302801a6011a00698337801a60ce60069833b801a60da2006984b1801a60d56006984b4801a614a20069854f801a61546006980c7801a60d760069817b801a60cce00698348801a60d5a0662802fc017c00d30069048d40056021e001583d88005602de0015849a800560d060015809680056024a0015815680056055e0015803c80056044a001581118005604420015830180056002a009180488030e018600e98302803a601ae00e98074803b606ee00ed821f803b600e600ed85498182a01d306030074c181401d3008d0074c19bc01d306730074c19dc01d306d10074c1aac01d301d10074c036c01d306470074c1e4c01d3076b0074c09dc01d3061f0074c186c01d30b310074c188401d301030074c1d3401d3027503e44036e03a200db83028036e0c0600db815d8036e0e6600db85018036e00e600db85838203201af01eb006bc079c058900c384b78030e0cf200c3833a8030e04fe00c383598030e093e00c382238030e071e00c381678030e12f200c384648030e038200c384d68030e0df200c381208030e047600c383868030e039a00c380d681d5a012302ad0048c0abc0123007b0048c2594012308e70048c2b2401230aa30048c079c012308c90048c01a401230c150048c07440123076b0048c187c0123061b0048c2c1c012306210048c1894012303490048c06cc124d006984b7801a60cf20069833a801a605fa006981ec801a60d6600698348801a60cd600698331801a60cce06ac8019c00140067010f0019c2e0c00670bb10019c213c006709d70019c0abc006702ad0019c001c006702210019c088c006702250019c01e40067058b0019c0024006700550019c012c006700510019c0a1400670ba70019c003c006707b10019c05bc0067012f0019c0494006700590019c09fc006700130019c0054006700330034c019400d30a010034c107400d302c10034c07ac17f5) (ReplayFast.packedGroup 3 0x13802d8004e0ae6001382c18004e143e0013856e8004e0dca001380708004e02e60013808c8004e02de0013851e8004e0c66001383ef8004e021207e28007c0364001f00c10007c043c001f00fb0007c04d4001f01690007c18ec001f07b10007c05cc155d000980048003e000a000f85c18003e1762000f80038003e050e000f84278003e13ae000f81568003e0552000f800a8003e051a000f80508003e013a000f80628003e016e000f80078004e002600338019800d6006a005f803e8017e00be0065845c80196151603c4802fc035c00bf084f002fc0abc00bf02ad002fc089400bf0223002fc275c00bf005f0032c081400cb00650048c2fec0123025d0219401f6021e007d82c5801f600d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66f0009c0fec0027084f0009c275c002706030009c0a14002700530009c01540027004b0009c0144002708790009c13bc00270605004640026109e0009815780026055a000980028002600ee0009803c800261706000985d880026000e00098143800260552000982c580026021e000980048004e01820013806c8004e00fe001380078004e109a) (ReplayFast.packedGroup 0 0x27067f0009c2334002706ab0009c1b44002706770009c19cc0027))))
def a17 : List (Nat × Nat) := [(4,0x7f03f01f20f006082480fe07d0388104060020), (7,0x14104001fc0fa0710308134060020), (9,0xfc07c83901c00d4060824810807f03e018008203f), (52,0x28208003e81c40b804d02080c005a00c), (62,0x2000fa07102e013408203e01800b404000c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67f004ac2334012b0711004ac19e4012b0675004ac0bfc012b087d004ac1acc012b03db004ac19cc012b066b004ac19dc012b0667004ac25ac012b06ad004ac198c0d21006585fc8019617f6044a801ec19fc007b08cd001ec1c44007b0603001ec1a9c007b0463001ec13a4007b0673001ec181c007b066f0046400ee109e003b84eb800ee0c06003b810a800ee03ce003b8225800ee06f6003b85a08110a002f067f000bc223c002f0bf1000bc2dd4002f0677000bc19cc002f066f000bc21f4002f0979005f4005600a20015802980056050a00158060800560cfe00158466800560e220015833c800560cea0015833880056109e0015815680056055e0015803c80056111e0015803b8005613ae0015824d800561796001581e58005610f2001585c4800561722001585cb800560d0a0015833780056152600158339800560c160015833b800560526001585c9800560da200158430800560352001580d18005606360015809d8242a00270bb10009c213c002702af0009c0ab4002702250009c088c002702210009c275c002706030009c0fec00270013000ac0054002f0017001dc0a34007700a1001dc02740077009f001dc0314007700b7001dc0bac0077053b001dc0254007700b9001dc01940869001784278005e055e001781568005e0442001781118005e044a001780098005e07f6001784eb8005e0c060017801d8005e086a001780f48005e002e003d82c4800f60b0a003d82c3800f606c6003d8277800f601020466800bc213c002f09d7000bc0abc002f02ad000bc0884002f0223000bc0894002f0013000bc00ec002f0435000bc01e4002f067f000bc151c002f0685000bc035c002f03fb000bc21cc002f0ab1000bc01ec002f0017001ec119c007b0113001ec1ec4007b0135001ec04bc007b005b001ec15bc007b057f001ec247c007b04c7001ec0bac007b064700154005e04ba001780f48005e0cfe001784278005e13ae001782a38005e0d0a001782a88005e055e001781568005e044a0017852d8005e0bea0017813b8005e038e001780e58005e0392001784948005e098e001783508005e0cc20017819b8005e0afe0017809f8005e002e003d802d800f600d6003c801dc213c007702ad001dc0abc00770079001dc19fc00770547001dc1a14007700d7001dc0fec00770225001dc088c00770581001dc00ec01d302eb0074c07ac01d300db0074c04d401d3005b0074c162401d305870074c0d8c01d3001902334036e0dce00db83d88036e020600db80868224a01af0117006bc0464112500c3812b8030e109e00c381578030e055a00c381128030e0c8e00c380f58030e044600c385fc8030e042209ac801dc16040077027f001dc19fc007708cd001dc1aac007706d1001dc19dc00770673001dc19bc00770547001dc1a14007703fb001dc2ac40077084f001dc0ab4007702af001dc01e40077007b001dc00ec018701350061c04940187005b0061c1614018705870061c13bc018709790061c0814018700bf0061c239c110900bf8321802fe0c820c14801dc247400770893001dc046400770103037340056109e0015815780056055a00158110800560446001581128005600260015833f80056119a00158355800560da20015833b800560ce600158337800560cd6001581fd8005615620015803c80056111e0015803d8005617620015810f800560c06001585e580056092a0015800a800ee051a003b8050800ee013a003b804f800ee018a003b805b800ee05d6003b829d800ee0d8e003b804a800ee00ca003b821a800ee04ba003b8547800ee0e0a003b80f8800ee0fd6003b8018800ee04ea003b83c2800ee0382003b855a800ee04ee003b81d9800ee007600bf839881f4a012b03fb004ac213c012b02af004ac0ab4012b0225004ac1624012b0587004ac0d8c012b0467004ac070c012b01ef0019401960b020065802d8019600c2006580338019600ca00958233802560aca07c08032c0bac00cb067f0032c233400cb06ab0032c1b4400cb06770032c19cc00cb066f0032c19ac00cb06670032c0fec00cb084f0032c0abc00cb02ad0032c089400cb01ef0032c00cc00cb021d0032c084400cb01c50032c2ebc00cb03370032c15840f350015824a80056109e0015815780056055a00158110800560446001581128005600260015833f80056119a00158355800560da20015833b800560ce600158337800560cd6001584eb800560a8e001583428005615620015803d80056043e0015830180056002a0065821a8019604ba006580488019605d600658018801960e0a006580f8801960b0e00658089801960f0a006580328025604ee00958442802560d9e0a408048c12540123084f0048c0ab4012302af0048c01e40123007b0048c237c012300350048c119c012301130048c278c0123013103d840196086a0065833f80196119a00658355801960da20065833b801960ce600658337801960cd6006581fd8019605d600658018801960d8e0065812b80196151e006583828019603e2006580898019604ea006583b68019604d20b18802fc125400bf067f002fc233400bf06ab002fc1b4400bf0677002fc19cc00bf066f002fc213c00bf02ad002fc0abc00bf0079002fc01ec00bf08df002fc00d400bf0467002fc261400bf0113002fc278c00bf000d002fc00ec0ed1003580f6800d614b6003582fa800d60f060035813b800d604ce09d4800ac1254002b067f000ac2334002b06ab000ac1b44002b0677000ac19cc002b066f000ac0fec002b0ab1000ac213c002b02af000ac0ab4002b0077000ac01e4002b0225000ac09e4002b0581000ac0054006b0135001ac062c006b0125001ac04c4006b005b001ac23dc006b0283001ac1624006b0585001ac161c006b02eb001ac0d8c006b04ef001ac119c006b01c3001ac07bc006b019d001ac00cc006b06f9001ac2214006b026b001ac27e4006b07d3001ac03cc17a500338363800ce04ae09ac800ac1ec4002b0ad9000ac04341125) (ReplayFast.packedGroup 3 0x13b0050c18ec01430bb90050c026c014300d30050c02cc0143059b04304027e0726009f81698027e0946009f82258027e1192009f80e08027e135a009f837c8027e0482009f811d8027e0e1a009f80e68027e035a0756804ec0144013b004b004ec0154013b0285004ec213c013b02af004ec0ab4013b0077004ec01ec013b09d7004ec180c013b0095004ec0274013f0605004fc0234013f0677004fc19cc0cdd009d8071802760182009d833f80276119a009d8388802760cf2009d833a802760ce2009d8336802760cd2009d84688027611ae009d85848027612d6009d8357802760276009d8555802760d22009d831d802760ffe009d8590802760d4a009d835180276052a009d80d98197a012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x223004ec0054013b0051004ec012c013b0055004ec014c013b0285004ec0304013b067f004ec2334013b0077004ec01e4013b0225004ec275c013b0603004ec005c013b003b004ec0194013b003d004ec038c013b009d0050c027c014306050050c02340143066f0050c19cc014306770050c1b44014308cf0050c1a14014301a30050c04e40143) (ReplayFast.packedGroup 0 0x13b084f004ec0abc013b02ad004ec0884013b))))
def a18 : List (Nat × Nat) := [(9,0x3f81f80f9070032418209203f81f00e20600268104060020), (10,0x3f81f80f907203501820ae04902000fe07c038818409a04101f80c0052020), (11,0x1fc0fc07903901820be057828812408403f81f00e206f03200e805c02c), (25,0xcf06482c015a0a20500248122084), (26,0xe806082e015a0a9037014007c030017808002200e), (29,0x7e03e41c80d406082f81620af05102480f804101d00d805801e), (30,0x1f80f907903901a80ce06082f815e0a204902100f804e01d00d805801e), (47,0x7402aa03f01d00e006082e015c0a903e01c40dc060028013408203e01d80c0040011), (50,0x1f80f2072033c1820be05802bc14409204201f007402c), (72,0x7402aa03f01d00e006082e015c0a904001f00e206e030014009a04101f00c0040011), (74,0x1f80ba051024810807f03e01c40c2054027813408a03a0180080022004), (78,0x3f81f80f9064830414409204001fc0f8071030813408203f01800b0052020), (79,0x7e032418a0c105d02c015e0a204902100f803a01b00b003c010), (95,0x1e40e406782f81760b00578288124084), (97,0x1e40cf064830415e0ad0510248122041), (109,0x3a005c01c008003881b80c80600280134060029)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bc801ec0024007b084f001ec0ab4007b02af001ec0014007b0079001ec001c007b0223001ec223c007b0bcb001ec0054007b0b83001ec004c007b067f001ec01dc007b0bb1001ec0894007b0221001ec0a1c007b09d7001ec1604007b003b001ec016c007b0587001ec012c007b0677001ec19cc007b066f001ec19ac007b0889001ec00f400a30a8b045c400f6109e003d84eb800f61762003d8156800f6055e003d803c800f600ee003d833f800f60096003d833b800f60ce6003d8337800f60cd6003d8333800f610f2003d82c0800f60076003d802d800f60b0a003d843e800f60aea003d813c800f600f6003d801e801460406005181038014610f6005185e98014600a60a54801ec1604007b0bb1001ec213c007b02ad001ec0abc007b0079001ec01dc007b067f001ec00ec007b005b001ec1624007b09d7001ec012c007b0677001ec19cc007b066f001ec19ac007b0667001ec29ec007b0879001ec15d4007b0279001ec0304007b007b001ec00f400a3064d0028c262400a300530028c295400a30a450028c221400a300e30028c014400ab018b002ac04b400ab0131002ac04cc00ab06d5002ac26e400ab07c3002ac211c00ab06dd002ac26bc00ab07f1002ac239400ab0553002ac28cc0d85005380608014e0cfe005380738014e00a2005380958014e0316005380968014e0262005384a38014e0daa005384dc8014e0f860053836e8014e135e005384c58014e0fe2005382a98014e146606c28028c030400a307b10028c2b6400a300a30028c043400a30a6b0028c18ec00a301890028c03d400a300f90028c1b5400a307c30028c1b7400a309af0028c1fc400a3055303614012e119a004b84ac80142007b0581001ec213c007b02ad001ec0abc007b0079001ec01dc007b067f001ec00ec007b005b001ec1614007b0283001ec275c007b0603001ec00f4009700e30025c0144009700530025c19dc00970673043e400f60b02003d8427800f6055a003d8157800f600f2003d803b800f60cfe003d801d800f600b6003d82c2800f60b12003d8141800f6119a003d84eb800f60c06003d8154800f6007a004b80258015600a60055806f8015601c2005580738015612b200558484801560cee00558385801560ce600558522801560cde0055852a801560cd606668029c030400a702af0029c0ab400a700770029c01e400a700510029c19dc00a706730029c19bc00a7087b0029c03cc00a701890029c062c00a7063b0029c028c0f610051806080146119a0051836880146119e00518342801460346005180c5801460276005183de801460c76005183e78014601a6005182ce821820097067f0025c2334009702af0025c0ab4009700770025c1244009708850025c1304009709590025c032401e5003d82c0800f6109e003d8156800f6055e003d803c800f600ee003d833f800f60076003d802d800f60b0a003d8060800f6119a003d8388800f60cf2003d833a800f600f6003d8239800f605fe003d85b5800f610fa003d8359800f607b6003d827c800f609d2003d8522800f60ce6003d8335800f60d0a003d81c9800f60cee003d8333800f601ce003d8368800f60d5a003d8064800f60346003d8331800f60276003d8348800f61642003d8080800f60e620a3e801dc030400770135001dc061400770b1b001dc1b9c007707b1001dc1b54007700df001dc038400770103001dc043411810015800280056170600158003800560012001580098005601820015833f80056119a0015838880056109e0015815780056055a0015803b8005600f2001585d880056044a0015811180056043e001581108005613ae001581428005600a60015802a8005600960015802880056002a003b802b800ee174e003b8046800ee0ce6003b833b800ee0da2003b834b800ee16ea003b84ac800ee119e003b834e800ee0d0a003b801d800f604fa003d8089800f60e96003d83d8800f60c96003d80c5800f6025e003d809c800f60276003d831d800f60136003d8052800f601a6003d83b4800f610c2003d834d800f604f6003d82ce800f60b36003d83ee800f60556003d82e7800f61036003d8345800f602ae003d840c800f60ab2003d805a800f60d4e003d8321800f6048a077e801dc00240077067f001dc213c007709d7001dc2334007702af001dc0ab400770007001dc088400770223001dc089400770285001dc01540077004b001dc014400770015001dc015c00770ba7001dc023400770673001dc19dc007708cf001dc1a1400770551001dc2e0c00770005001dc004c00770077001dc256400770079001dc2dd400770711001dc19e400770675001dc2ec40077021f001dc00ec007b0065001ec00f4013b009d004fc027c0143040d0050c31040885009f83028027e055a009f81578027e00f2009f83688027e0d3a009f85d38027e0182009f833f8027e119a009f803b8027e013e00a18150802860ea200a183d8802860c3200a1831080286027200a1809d802860d4200a183c9802860c7600a18135823f2013f01d1004fc19fc013f08cd004fc1c44013f0679004fc19d4013f0671004fc19b4013f093d004fc2044013f0b2d004fc2954013f0b07020c40276055e009d81568027600ee009d803d80276044a009d804a8027a00af0051002bc014c00af0285002bc19fc00af08cd002bc1c4400af0679002bc19d400af0671002bc213c00af09d7002bc0f2c00af0b89002bc2e4400af0b97002bc104c00af05f9002bc314400af061b002bc2c1c18a5001580288005600960015802a8005600ae0015814280056000a001585c180056000e0015800480056002600158060800560cfe0015846680056109e0015815780056055a0015803b8005600f2001585d880056044a00158111800560442001584eb80056002a009d85d380276013a00a18089802860aca00a18046802860ce600a1833b8028616ea00a184ac802860f6200a1858c80286027600a18052818ea011b06030046c19bc011b087d0046c18140119) (ReplayFast.packedGroup 3 0x9b83028026e17ca009b82378026e0d76009b83338026e0d5a009b83318026e0d22009b83988026e147e009b84768026e021a009b85198026e0f62009b809881eb200af067f002bc235c00af08cd002bc234400af0711002bc19e400af0675002bc11cc00af06b3002bc19ac00af0667002bc1ab400af0663002bc1a4400af0731002bc28fc00af08ed002bc043400af0a33002bc1ec400af013103d640156054e00558301801560b0a0055802d801560b06005585f5801560cee00558339801560cde00558335801560cce0055844380156126e0055812e8015604b6005583be801560ef60055830080156043609288029c030400a701890029c062c00a7063b0029c028c0f61005183dd8014617d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2af002bc0ab400af0077002bc01e400af007b002bc089400af09d7002bc180c00af00e7002bc2c6c00af0053002bc1b5400af07bb002bc1ef400af0685002bc015400af0057004dc19dc01370673004dc19bc0137087d004dc21ec0137060505f24015e0cfe005784668015e0e220057833c8015e0cea005783388015e11a20057846b8015e00ae) (ReplayFast.packedGroup 0 0xaf00c1002bc19fc00af08cd002bc213c00af))))
def a19 : List (Nat × Nat) := [(10,0x7f03f01f20f006082480fe07102080fc060020), (29,0x1da828208003f81c40dc064030815009a04501f00c0052020), (30,0xfe07e03e41e00c105702480fe07102080c0052020), (37,0x1da8d5e0f204001fc0e206e03201840a804d01f00c0052020), (40,0x3a01c08d5e17e04001fc0dc06402f015007c03b), (41,0x2fe08003881b80c205e0268114060020), (42,0x1d00e0414007c83241820a204001fc0f6077032015008203e01d80c0050020), (43,0x1f80f9064830417c0ae051024810007f03e01c40dc061026810407c03601800a004001f), (70,0xcb80f907903901a80c105f02bc14409204200e806c01e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x790008c0894002302230008c005c0023003b0008c012c002306550008c19dc002302830008c1624002305850008c161c002306730008c21f40023066f0008c08140023066b0008c25e4002308af0008c199c002308890008c019400230a7b0008c0744002308850008c0064002300e30008c295c002300530008c1eec002302ab0008c07ec002301ff0008c09bc002301b30008c17ec00230a550008c1bdc00230011000fc200c003f0269000fc007c0f4d001784278005e055e001781568005e04460017803c8005e111e0017800b8010610c608aa800bc19fc002f084f000bc0ab4002f02af000bc01e4002f0b75000bc19dc002f0673000bc19bc002f066b000bc199c002f0223000bc223c002f0bf1000bc09fc002f0225000bc0104002f087d000bc0814002f0bfb000bc005c008701eb0021c161c008701130021c295c008706550021c019c159d0041842780106055e0041815680106044a00418320801060cfe0041803c8010616ea0041833b801060ce600418337801060cd6004183338010602320041808b8010605460041803b80106044200418393801060b0a0041832a8010600da0041801e8010601be004180708010601ce004180b98010611820041852a801060bae00418106801060086004180208015e04f6005781378015e0e060057810c82c5a007b0185001ec03ec007b005d001ec19fc007b0b75001ec19dc007b0673001ec19bc007b066b001ec199c007b0119001ec045c007b00c1001ec18ec007b07ff001ec1f3c007b089d001ec0294007b00d3001ec29ec007b0291001ec2304007b090b001ec24dc007b0859001ec1d24007b0a57001ec099c0f310029800a800a6170600298003800a6000a00298004800a6002600298427800a6055e00298156800a604460029803c800a6111e002985d8800a6043e00298110800a617960029801e800a60052005782f88015e0be60057845c8015e07820057838282a020053067f0014c23340053084f0014c0abc005302ad0014c01dc005300570014c00a4013b006b004ec039c013b0959004ec19dc013b0673004ec19bc013b087d004ec19ac013b0207004ec199c14a9006b8109801ae041e006b8427801ae055e006b8156801ae0c06006b8029801ae007e006b83de801ae054e006b8030801ae083e006b81018106200c3025d0030c276c00c3024303bd400a6119a00298427800a6055e00298156800a600ee0029804d800a60052006180738018612b20061833b801860ce600618337801860cd60061843d801860cce006181058295200af00c1002bc19fc00af08cd002bc213c00af02af002bc0ab400af0077002bc089400af0221002bc275c00af00570030c00a400c3003f0030c0a5c00c300e70030c038c00c309590030c221400c306770030c19cc00c3066f0030c21f400c3066b0030c199c00c30a550030c291400c3071b0030c028400c30a7b0030c05c400c300610035c04d400d705890035c25ec00d707b10035c158400d700a70479400fe0afe003f833f800fe119a003f8427800fe055e003f8156800fe00ee003f803c800fe044a003f84eb800fe0c06003f858d800fe00a6003f802d800fe0daa003f83dd800fe0f7a003f82c4800fe0b0e003f8342800fe0246003f833b800fe0ce6003f8337800fe10fa003f8335800fe0cce003f8443800fe1112003f853d800fe03da00808014c19340053057f0014c0304005308cd0014c213c005302af0014c0ab4005300770014c01e4005309d70014c16140053009b0014c159c0053005b0014c2ed4005309590014c01ac005301350014c0614005306770014c1b9c005307b10014c1b54005306730014c0434005306850014c19bc005307130014c21e4005305bb0014c00a4007d0057833f8015e119a005784278015e055e005781568015e00ee005781118015e0442005784eb8015e00ae009d804e8027e013e00a384ac8028e0cee00a383398028e0cde00a3843e8028e0cd600a3843d8028e0cce00a384438028e0bf200a3852a8028e18a200a3830d8028e160e0c52804fc015c013f009d004fc213c013f02af004fc0ab4013f0225004fc180c013f0053004fc027c014706770051c19cc0147066f0051c21f40147087b0051c181417c9009f833f8027e109e009f84eb8027e055a009f80298027e0daa009f83428027e0aa2009f83de8027e054e009f858d8027e00ae009f804e8027e119a009f83888027e0cf2009f833a8027e0ce2009f81578027e00ee009f803d8027e044a009f81108027e0c06009f84688027e11ae009f804f8028e0c0a00a385f28028e083200a3835d8028e071200a3812e8028e0cce00a383568028e0cc600a383488028e014200a382608028e12d600a3852b8028e151e00a383908028e038200a383008028e0fd600a3811f81df201430a450050c18e40143071b0050c29ec014301710050c16240143097b0050c160c00b5009f84278027e055a009f81578027e00f2009f81118027e0da2009f834e8027e0cfe009f846b8027e119a009f84688027e0182009f83888027e0cf2009f833a8027e00ee009f803d8027e044a009f81108027e13ae009f82398027e10fa009f83598027e083e009f82518027e0726009f83398027e0cd6009f812e8027e0cce009f83568027e0cc6009f83488027e013e00a1835380286012a00a183678028605a600a1851f80286151e00a18350802860bf60c50804fc2914013f0c09004fc2dac013f097b004fc160c00b5009d833f80276119a009d842780276055e009d81568027600ee009d8112802760442009d84eb802760b0a009d804d8027601c6009d84ac80276110a009d833b802760ce6009d8337802760cd6009d843d802760cce009d852a80276148a009d86048027614f6009d80e08027612f6009d852b802760b06009d82b0802760016009d802d8027600c208f2804dc23340137084f004dc0abc013702ad004dc01dc01370079004dc275c01370b1b004dc014c013706d5004dc1eec013707bd004dc1a1400a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b8029800ee0f7a003b8153800ee0136003b8035800ee007e003b8388800ee0cf2003b833a800ee0ce2003b803d800ee043e003b8110800ee0c06003b833b800ee11a2003b846b800ee0076003d8302800f601e6003d820c800f60d76003d80f4800f604ba003d8500800f600c2003d8333800f60982003d810e800f60d5a003d8331800f60d22003d84b5800f614ae003d8323800f60e0a003d83b2800f6151e003d811f800f60c02077c801dc19fc007708cd001dc1c4400770679001dc19d40077084f001dc0abc007702ad001dc01dc0077007b001dc275c007706b3001dc107c007704a3001dc19ac00770a01001dc00ac00770667001dc1a9c00770647001dc025414ad001f80738007e01c6001f84ac8007e110a001f833b8007e0ce6001f83378007e0cd6001f83338007e110e001f852a8007e041a0a00800bc213c002f09d7000bc0044002f067f000bc0abc002f02ad000bc088c002f0079000bc223c002f0bf1000bc2dd4002f0677000bc19cc002f066f000bc19ac002f0887000bc005c003f086304554005e0cfe001784278005e055a001781578005e00f2001785ba8005e0cee001783398005e0cde001783358005e0cce0017803b8005e044a001781118005e13ae001783208005e1402001780158005e041a001781028005e10f60017852a8005e10fa001782bf8005e01ce001782c28005e007a005a8008c09fc002300c10008c19fc0023084f0008c0abc002302ad0008c01dc0023) (ReplayFast.packedGroup 1 0x3b8427800ee055a003b84eb800ee055e003b8111800ee044a003b803b800ee0cfe003b8466800ee003e))))
def a20 : List (Nat × Nat) := [(8,0x1fc0fc07903241820af04902000fe07c038818409a04101f00c0052020), (11,0x1fc0fc07c83241820af04902000fe07c03881bc0c204d02080f8060020), (15,0x70207903901820af051024810807f030817c0a8028), (20,0x7f03f01f20f006082b812407f0388104060020), (29,0x34383f01f20c906082bc14409204001fc0f8071037018409a04101f00c0050020), (31,0xfc07c83241820a204902000fe07c03881b80c205e026810407c03a01b80c0050020), (48,0x8003e41ec0c906282e01600a9), (77,0xed40f9064830414408003f81c40dc06102f013408203e01d80c0050020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b8026800ee14ce003b81a2800ee063a003b857a80b2a0053084f0014c0abc005302ad0014c0894005302230014c0884005309d70014c180c005305f90014c302400530a9b0014c08740053060b0014c285c00530245030d4008e0182002380878008e0b16002383408008e119a002386058008e0cde002383398008e0cee002380638008e16de002383198008e0702002380818008e1522002384768008e0b920800800dc11d40037087d000dc2dbc00370677033940046050a0011834080046119a00118388800460cf20011833a800460ce200118427800460e4e00118023800460092001185bc8004617360011835c8004614ce001185228004618120011833380046068a001180e08004612f60011857a80b2a001302850004c162c001306810004c2334001307110004c213c001309d70004c12340013093b0004c2cdc00130b350004c2a5400130b330004c0134001300470004c19bc001306050004c12ec0013066b0004c17e400130a930004c199c0013060b0004c286400130b930004c06ec001301ad0004c07f40013062d0004c1854001305eb0004c075c001307590004c1174001301c10004c2604001305650004c265c05c900018142800060b160001842780006055e0001815680006044a0001811180006043e000181108000613ae000183018000607fa0001829680006152e0001803c80006021e0001800080026086e0009812e800260006000980048004603d200118500800460a7a0011805b800460c620011809280046025e001180088006e09e2001b83028006e002a001b82648006e009e001b81da8006e1192001b800b8006e12ca001b848d8006e11e2001b81b28006e0672001b81348006e036606d2800bc10dc002f0681000bc2334002f06ab000bc1b44002f0677000bc19cc002f066f000bc19ac002f02ed000bc00c4002f01c1000bc1be4002f0a8f000bc09a4002f027503e040056167a01b88008c0ff4002300450008c0124002304c90008c0ed4002308c90015400260d0200098466800260d5600098368800260cee00098339800260cde000981fe80026050a000984278002613ae000985cc80026171a00098605800260e6a000982fc8002618a20009830d80026160e0c528001c1a04000708cd0001c1aac000706d10001c19dc000706730001c19bc000705490001c1a14000703fd0001c3014000709e10001c21e400070a01029e40006109e0001815780006055a0001811180006043e000182968000600f20001843980006021e0001803d8000607fa00018142800060b1600018112800060442000184eb800060c06000180008000e0022000380048000e09e2000383028000e00060015802780056076a0015846480056002a0017829e8005e017e0017831c8005e04320170800ac0ff4002b08c9000ac1a04002b08cd000ac1aac002b06d1000ac19dc002b0673000ac19bc002b066b000ac043c002b0a97000ac02dc002b0631000ac0494002b012f000ac04dc002b08e7000ac0bb4002b01eb000ac0704002b06f9000ac09a4002b0013000ac2224002b0019000ac066c002b0365000ac1a24002b00dd000ac025c0f7d000382788000e0d02000384668000e0d56000383688000e0cee000383398000e0cde000382a48000e0d0a000382a88000e07fa0003854b8000e0992000380398000e0bf20003859e8000e0c16000380fa8000e13b20003813b8000e039a000380e78000e0356000383308000e0d420003819c8000e000600158081800560dce0015809681dc2001306810004c2334001306ab0004c1b44001306770004c19cc0013066f0004c19ac0013084f0004c0abc001302ad0004c087c0013052d0004c043c0013007b0004c0ff400130a970004c162c001302250004c0884001300490004c0024002b03b5000ac14f4002b08c9000ac18c4002b0129000ac0494002b012f000ac239c002b02ed000ac07ac002b01c1000ac1be4002b0269000ac004c002b0889000ac0064002b019b000ac0d94002b0689000ac0374002b001b03d44004e0aca07c08008c1a04002308cd0008c1aac002306d10008c19dc002306730008c19bc002303fd0008c2a5c002300590008c0a140023058b0008c213c002309d70008c2e64002304970008c2e3400230c0b0008c1cd4002305f90008c2a4c002300470008c18140023060b0008c286400230b930008c06ec0023026d0008c06a4002301ad0008c07f4002303390008c18b4002306610008c0aac002306150008c17ac002300230008c000c002307590008c291c002307a10008c06f413290001834080006119a00018355800060da20001833b800060ce60001833780006109e000184eb800060a920001834280006055e0001815680006043e0001829680006021e0001803c8000600f6000181fe80006152e00018142800060b160001811280006044600018110800060c060001815180006180a000184f08000610f20001829e800060c82000180048000609e20001860a8000604320001810d8000603d6000184bc8000605da000182b2800061622000185ab80006018a0001848f8000604ce0001800080046067200118097800460cc20011812d8004616aa0011831980046046e0011814e81d9a001306810004c2334001306ab0004c1b44001306770004c19cc0013066f0004c19ac001306670004c0ff400130a970004c0a14001300450004c0124001304c90004c0ed400130a450004c3024001303650004c07040013097b0004c2bd405d9000585c18001617620005842780016055e0005815680016000e0005811180016043e000581108001613ae000580028002600120011800980046002a001180148004600220017800b800ee0076003d82f8800f60be6003d845c800f60782003d838282a020077067f001dc23340077084f001dc0abc007702ad001dc01dc00770225001dc088c007709d7001dc180c0077001f001dc014c0077009b001dc00fc0077003b001ec19cc007b066f001ec21f4007b087b001ec181401e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x84f0004c0abc001302ad0004c0894001302230004c087c001302210004c0a1c001309d70004c0024004700770011c043c004700c10011c036400470023001dc2b74007707b1001dc0a940077013b001dc031c007707cb001dc19dc00770291001dc19cc0077066f001dc304c00770879001dc302c00770a99001dc011c0077061b001dc21f400770b0706294008e109e002381578008e055a002381438008e04420023810f8008e0446002381128008e00120023803b8008e00f2002381428008e13ae002381518008e180e002381588008e00220023800d8008e0046003b838d800ee0c72003b8522800ee0132003b811f800ee0472003b8125800ee0052003b80b8800ee04ae003b85d6800ee037e) (ReplayFast.packedGroup 2 0x7705ab001dc0a8c0077088b001dc1b440077027f001dc0a1400770525001dc2d74007700bd001dc271c00770b0f001dc25e40c9d002381518008e1116002385ad8008e125e0023854d8008e0c72002384a28008e0c160023804c8008e0c360023811c8008e048a024a8004c162c001306810004c23340013))))
def a21 : List (Nat × Nat) := [(0,0x3f81f20e0064830412408003f01f40e206002080fc060020), (1,0x1fc0f207203801820be054824810807e03881bc0c8060), (2,0x3f81f80f9078030412407f0388104060020), (4,0xfe07c83241820ae051024810007e03e81c40c204101f80c0052020), (8,0xfe079035019e0c1057028812408403f01f40e204d02080fc076030), (9,0x4b00d803c01800b405200c), (10,0x7141f20f2072035017c0bc05d82e016e0af054828812403a), (11,0x9603f81d00e0064830416009f04701f80d806001e00c0050010), (13,0x7f02e815c07e03881bc0c803a), (17,0xed40fe07c83c81c80d4066032416e0af051027c12408e03881bc0c804c), (20,0xf906c033c1960c906082f81760b7051027c124041), (29,0xe586342aa03f81c80ce066030416e0af04702000fc07d03881bc0d8068032818409803f01e00e0060029)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4585ce8011614aa004585528011606de0045835880116017e004583c9801160d6e004583318011603d6004584c180116159e004580068011615ee00458588801160156004583df801160f4e004582ad825b200770641001dc0a8c007700c1001dc1a04007708cd001dc1c4400770679001dc19d400770671001dc00ec008b00450024c1294009306bb0024c0bec009303d50024c02fc009307930024c199c009308890024c1ab4009301eb0024c198c009307330024c1a44009307430024c003400930af703d3401160c820045815180116119a0045830180116128a0045830d80116053e0045802280126008e0049833b801260ce60049843e801260c0a00498039801260bf2004980ef80126167a004983058012603fe004984ec801260c1a00498119801260c4e024a8023c0304008f010f0023c2334008f00c70023c23b4008f05b90319401160e220045833c801160cea00458337801160d6600458339801160c0a004582fc8011603be0045833b8011603fe0045854880116055608008021c00f40087084f0021c0abc008702ad0021c01dc008700790021c0024008700590021c0a140087058b0021c0894008702230021c0884008709d70021c010c008b004f0022c2954008b03af0022c199c008b0b650022c19ac008b06770022c19cc0cdd0043801d8010e00860045843d801160986004583378011616ca0045833b819ca008700d90021c043c008706030021c010c008b0b650022c0394008b06490022c19dc008b0a1f0022c04ec008b06730022c0a94008b07f50022c21f4008b029d0022c1814008b00730022c2cf4008b060b0022c09640ef90043806c8010e0182004380878010e0d02004384668010e0c06004382758010e110a004382a18010e0c0a004382fc8010e0da2004380638010e1522004383428010e167a004383198010e0c76004382a88010e03ea004380818010e01ea09c6801ec0a8c007b00d9001ec0304007b010f001ec213c007b02af001ec0ab4007b0077001ec01e4007b0009001ec0a14007b058b001ec1a04007b08cd001ec0894007b0223001ec0884007b09d7001ec0114007b0049001ec00ec007b08c9001ec00f4008702b10021c2914008706390021c0264008702390021c095c0087024b0021c0a24008700410021c21ec0087034b0021c1ccc0087066f0021c002c00870b0b0021c19cc008707bf0021c19dc008700a90021c03f40087016b00ad401061536004184a2801060c16004181228186a007b084f001ec0ab4007b02af001ec01e4007b003d0020c21ec008304c30020c19bc00830b650020c19dc0ce5003d8427800f6055e003d8156800f6044a003d8464800f60546003d8087800f600f2003d82c5800f60446003d84eb800f6007a004185b2801060cee00418339801060cde0041801f801060e060041832780106039a004180e7801060c5a004180f08186a007f066b001fc199c007f027f001fc07ac007f0979001fc295c007f0b57001fc2c44007f0937001fc099c007f025b03c6400f60182003d8087800f6109e003d8157800f6055a003d803b800f600f2003d8340800f6119a003d84eb800f6110a003d82a1800f60da2003d8063800f60d0a003d834e800f60c66003d82a8800f6053a003d8081800f611da003d8350800f6053e003d80e7800f61196003d810d8193a007700c1001dc043c00770681001dc233400770711001dc0e2c00770a55001dc0ef400770667001dc1a140077066b001dc15440077066f001dc19cc00770677001dc1b44007700c7001dc24bc0077069d001dc18cc007706a7001dc040c0077094503504008e0002002380048008e050a002383408008e119a002383888008e109e002381578008e055a002381128008e04460023810f8008e0442002381438008e13ae0023849d8008e0cde00238011800ee007a003b8271800ee0076003f8464800fe007e0041829280106017e0041831c8010604320170801fc222c007f0681001fc2334007f00bd001fc3064007f013b001fc250c007f0c3b001fc306c007f0361001fc2294007f0335001fc06cc007f063b001fc0a540cbd003b8271800ee0c0a003b8445800ee050a003b8340800ee119a003b8427800ee13ae003b8301800ee0752003b85bb800ee0076003f8027800fe0c86003f825d800fe00e6003f8292800fe0bf2003f8305800fe017a003f84ec800fe1832003f80d5800fe0276003f860d80cd2007b02af001ec0ab4007b0225001ec088c007b021f001ec0884007b09d7001ec1c9c007b0045001ec2d14007b04bb001ec2324007b003d001fc1494007f0643001fc2a6c007f0639001fc2514007f0099001fc182c007f061b001fc08e4007f02450125400f61116003d8340800f6119a003d805e800f61832003d809d800f61286003d860d800f606c2003d853980cd2004702870011c1a04004708cd0011c1c440047084f0011c24ec0047066f0011c0abc004702ad0011c087c00470a950011c0024004700590011c0a140047058b0011c0894004702230011c0884004709d70011c0a8c00470023001ec138c007b003b001ec09c4007b08c9001ec1e4c007b0c15001ec1174007b01eb001ec1594007b02e5001ec0334007b0997001ec2c3c007b015105ad400ee09c6003b8302800ee152a003b813f800ee050a003b82c5800ee0c06003b81d4800ee16ee003b8027800ee0976003b82fc800ee03ea003b80e6800ee0c5a003b80ee800ee0402003b80da800ee0e46003b81b0800ee03d6003b84bc800ee05ca003b82b28265a004706810011c213c004709d70011c0abc004702ad0011c087c004705370011c1a14004705510011c0a1c004708cd0011c1c440047093b0011c19bc00470a950011c0024004700590011c0a140047058b0011c0894004702230011c0884004707270011c011400470b450011c12ec004708c90011c008c007705b3001dc16dc007705b1001dc00ec007b0a45001ec3024007b0361001ec0864007b01c1001ec2574007b02e5001ec265c08b9) (ReplayFast.packedGroup 3 0xd85b2800360cee000d8339800360cde000d843e800360cd6000d83c980036182a000d8333800361112000d80f58003614ae000d856780036001a0045857b8011601ee004583d380116015e063a8021c0a8c0087010f0021c1a04008704eb0021c2214008707930021c011c008704650021c1724008705cd0021c159400870aaf0021c058c0f8d003b801e800ee0546003b806c800ee0182003b8087800ee109e003b8157800ee055a003b803b800ee00f2003b803d800ee0012003b8142800ee0b16003b8340800ee119a003b8388800ee0cf2003b833a800ee0ce2003b8336800ee0cd2003b8112800ee0446003b8110800ee13ae003b8021800ee0562003b8320800ee00760045832680116009e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb801d8002e1192000b80068002e0086000b85228002e0c72000b804c8002e0472000b812b8002e0496000b81448002e008a000b843e8002e06a2000b816a8002e0ce6000b8005801260cee004983df801261616004980548012601fa004980b58056a008b06390022c2324008b00bf0022c086402e1000d81518003601b2000d806080036021e) (ReplayFast.packedGroup 1 0xb84278002e055e000b81568002e00ee000b803c8002e0012000b81428002e0b16000b83408002e119a000b81128002e0446000b81108002e13ae000b81518002e007a))))
def a22 : List (Nat × Nat) := [(5,0xfe07c83241820a204902000fc07d03881bc0d806102e014009a04101f80c0052020), (17,0xfe07c83801920c1051024810007e03e81c409804101f80c0052020), (31,0x18d01f20c906082dc1620af051027c0e206c02680f0052020), (32,0x7c83c81c80d4067832c1920b7057828813e092), (34,0xf2072035019e0c105f02ec15e0a204f8248108041), (35,0x76a35782000fa07103781a80c806102a0134060020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1585 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1585 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1585 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1585 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1585 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1585 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1585 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1585 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1585 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1585 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1585 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1585 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1585 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1585 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1585 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1585 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1585 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1585 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1585 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1585 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1585 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1585 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1585 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1585 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1585 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1585 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1585 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1585 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1585 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1585 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1585 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1585 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1585 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1585 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1585 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1585 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1585 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1585 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1585 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1585 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1585 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1585 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1585 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1585 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1585 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1585 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1585 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1585 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1585 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1585 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1585 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1585 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1585 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1585 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1585 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1585 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1585 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1585 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1585 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1585 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1585 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1585 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1585 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1585 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1585 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1585 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1585 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1585 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1585 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1585 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1585 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1585 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1585 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1585 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1585 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1585 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1585 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1585 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1585 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1585 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1585 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1585 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1585 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1585 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1585 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1585 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1585 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1585 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1585 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1585 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1585 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1585 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1585 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1585 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1585 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1585 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1585 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1585 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1585 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1585 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1585 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1585 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1585 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1585 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1585 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1585 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1585 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1585 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1585 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1585 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1585 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1585 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1585 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1585 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1585 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1585 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1585 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1585 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1585 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1585 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1585 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1585 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1585 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1585 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1585 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1585 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1585 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1585 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1585 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1585 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1585 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1585 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1585 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1585 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1585 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1585 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 13, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1585 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8717) : outRef i%2≠0 → outRef i/2<1585 ∧ newAt (outRef i/2)=i := by
  by_cases he0_68 : i<4352
  · by_cases he0_34 : i<2176
    · by_cases he0_17 : i<1088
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
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_25 : i<1600
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
            · by_cases he17_18 : i<1152
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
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
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
        · by_cases he25_29 : i<1856
          · by_cases he25_27 : i<1728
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
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
          · by_cases he29_31 : i<1984
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · by_cases he32_33 : i<2112
                · have h := routePg32 ⟨i-2048,by omega⟩
                  rw [show 2048+(i-2048)=i by omega] at h
                  exact h
                · have h := routePg33 ⟨i-2112,by omega⟩
                  rw [show 2112+(i-2112)=i by omega] at h
                  exact h
    · by_cases he34_51 : i<3264
      · by_cases he34_42 : i<2688
        · by_cases he34_38 : i<2432
          · by_cases he34_36 : i<2304
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
          · by_cases he38_40 : i<2560
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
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
        · by_cases he42_46 : i<2944
          · by_cases he42_44 : i<2816
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
      · by_cases he51_59 : i<3776
        · by_cases he51_55 : i<3520
          · by_cases he51_53 : i<3392
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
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
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
        · by_cases he59_63 : i<4032
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · by_cases he66_67 : i<4288
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
  · by_cases he68_102 : i<6528
    · by_cases he68_85 : i<5440
      · by_cases he68_76 : i<4864
        · by_cases he68_72 : i<4608
          · by_cases he68_70 : i<4480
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
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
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
      · by_cases he85_93 : i<5952
        · by_cases he85_89 : i<5696
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
        · by_cases he93_97 : i<6208
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
    · by_cases he102_119 : i<7616
      · by_cases he102_110 : i<7040
        · by_cases he102_106 : i<6784
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
        · by_cases he110_114 : i<7296
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
          · by_cases he114_116 : i<7424
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
            · by_cases he116_117 : i<7488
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
      · by_cases he119_128 : i<8192
        · by_cases he119_123 : i<7872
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
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
        · by_cases he128_132 : i<8448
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
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8717 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8717 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8717 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8717 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8717 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8717 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8717 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8717 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8717 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8717 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8717 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8717 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8717 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8717 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8717 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8717 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8717 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8717 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8717 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8717 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8717 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8717 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8717 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8717 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 49, newAt (1536+i.val)<8717 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1585) : newAt i<8717 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
  · by_cases he0_6 : i<384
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
      · by_cases he3_4 : i<256
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
