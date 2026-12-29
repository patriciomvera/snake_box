import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x35b416435981623590161358c8ab1448a3621ccb4514e053722188851408a1528505232192127844a0f70eda11109d0913244827083d472b1cb015a056471e1c7415607c43b5051814509642580e9c3a00e7c13f094c3070be82f40bcc24f0934248083020007e41f804e013704d4134 else (if page < 2 then 0x4254b512d58b4e2d4cb5e4088b5045fcb55405125e406616e84b08f22498ea3247d26085b61381bc0d4a1bd073035c509b162856f393856e15f0f5215ece381584e37160100838fce3e3ce8f3938ae161854a13784aa11583ea15184a611483e4e9b0a102833a4ce9284d611383e0165 else 0x539a18d85c613d0e503950e703990e5d4a20f3d550863031450083134ffd3fe0c493fc4fe82900a3d49f0a31497525a15608713f8086d3f54fd021a4fb53ec05b142c05a542303e80f850040f54fe53f785be164855613a84b611883f4b9e2e7d0552f28ba130a10a0305cc1d4bf4c1f)) else (if page < 4 then 0x40b556f40b957140bd04755ccf653d90f7053e8f633db94f8398ce6239ad48b3984e675ac61b886ce1a5863a184856213e84c211b8404c382da4b782d98b7a2d9d5612964a4f53c0a5753b88c823448c7520c8cd233c8ce520459d165d47d16694ea167059b553459551e547816614e7 else (if page < 5 then 0x4e753a359c539e4e916724ea16755c3539f4e956734ea56765c393ac5c3d74987821df87761d386f219285da16c857214284d211f4c4a1dc874a19149fd6104a0d6125b421db874619085fa174856a103462d191464119357ad6b787421b9863e17d85ce15984fe11c84095a15af5030 else 0x48e9ca472a1ee7451114b45151466bb5ad57875ad36b89e686b85ace7829ae67a41ae57845e617981e8e78f9db776cdde27769dd67755ab27171a827325a9570e9cfe6a89cbb686dc5d6ff98d6635599d633da1c6811a0b681c001616192966899aa668d7eb647d8e263758dc613539c))) else (if page < 9 then (if page < 7 then 0x7f6dafb6bea0076bf1af67f62000680953f54c1582563200867199c57ebdfad7eb1faa7fb5fdc63f5fa863edfa57e85fa07ef141874c937b4e313804df13d34f393d74f793d075413d84f7d3d175453d9752d3db7c553dd7d59d4f7af9f6b7b95d1d7a69ee67451e93745de977b91234 else (if page < 8 then 0x7e4e0847e45f948215f967e49f958219f9782d1f9882d5f6f81f2080820608281ca07681d5f3d7d1df4a82a60a082f5eec7bc9eeb7bd209b82aa09c7a9209879e5e787a060178059e7f80560a478b5e2c78cdfe978ade327fa1fe782560708091ce6803604571fdc867f85fdf6be1af7 else 0x27449ba26809912610973213c846210883b20c482320407ec1f707c81ee47644e49f9d4fa977f5dc57685d4d74f5cd57305c596eb5b756d15b156b859e5636588560257b55a853ed48d4c592c847490bf413cf723aa4e6c35ecd333108b7e296c8d519a45a20f4c3190a442237e3df90)) else (if page < 11 then (if page < 10 then 0x25c096d24c492e210c76f5bf56f9594964d548551a545950451b14695199462515944c48912214875219485120a47f91f547b11dc44d913244b911944350f84384ff53fc4fec3fa0fe13f58fc43eb4f923e08f2e3ca4f251840f113c14ef13b58eca3ae4caa32549fc27dc9f327a09db else 0x292cf5b29112bf2924f5a49388c039588b747008bf395516c22ece5345a86d434c86cb4b186d034b50d41b38d2b43450ce348cc9831e86c21888277057413604c80c388a22225bc550f53211133c78f183becef93b1cec33ad4eb037a4d88545d4633fa4c843c88b172a40a8e27649d6) else (if page < 12 then 0x7b85c6f787dee06f11be2770df5c76fdf1d7c51ed476d9d7575d1b9b6d49b436d0992464857f26da994764dd8665fe972e5c7d71b5c68ea7529cea65b316ca35e94345ad54325ac96b0502569a5b3d6b624ac92724a960e24a56091cfc73c50c473e1cf55e350bd5e1501561157a95d4 else 0x44f8bcc2d059da6d25b697f5dd67401100541e4bfe3510bfa4b7507c4e9dbe969c538b51de04a82f9e4e7949ff979460a77941ff782960a377b1fcc77ae09977aa09682520907ed9d71767209781a204f7ed1b396ec9bad6eb1bab81017d34f9dcd87d5dcd779bdf2971d9f1771d5e23)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x54f9f274925ede459576f5d9a218885e2168852213884a211884220f883a20d883220b4b5d37a49600e50a5c54571b4b876115add7fe9d706cec34f71b1ac7796d9f862751404df93b67bfdb516eb9ba76ebdb586db93b38051fe66e1d89e4ed13b74ec8e1c2eb9a696d55b67635c6df else (if page < 15 then 0x2231af25e5d7962f9cbd03d71f544149dd940f10734a95686311556a6d5d6bc3dae21a55ad6ed40cd370759502c75bd85f73cdabd64619178130012316c6a14580ffb3cd124631a4c6859bd5b357815465a5d696581c3d517296ef5c316c900d94705d097485c617175c653917de1334 else 0x2150fd35a05bb06ea0a03428570959f574359fdb59234900b4688f4d75ac34d3d75b3a75a0b954b25f4c4b61d5f4a491b53d81d696c757d55ea4e494ea8c0f4bfdb5a5dd837465a5a325dece6a78b94f55a1621c7b8941b5f60e2860c48596385dcd67e59fd67d80375e3201882eddc8)) else (if page < 17 then 0x62801ce57c1cb272cd88d67d5ebb80bdcf40b91d4163258a2624d88f750deb57ae1eb67c2d7816295a387d91f657d9d9df67818b57685dfa5e0198b76b17935e49a6369b1b5e69c19127e3598d81bd76e7bd9f086fc9aad5d797386ed41e71000418888d5f5463c153293488d6b253ca else (if page < 18 then 0x33bcd060b5c1c90b711ae46d02ed05e52de4b7c33d0d103500db507b564d08241f907f0cf036b0df418f7ac82cc0a681a119c819e06018986b6df497c093837d0982c73a9bf4751602e7091f7965b1e867d45a4862fd99878e59957c4df0e7c316147d8e0787da9f557d49c25708dc22 else 0x61f5f7e49e19656b2dae462ed36c06a989f08bda6769ada667bcd1e47c71f8965ada6a7b6d83f6101841643990f644d8425f45eda7c91f2380fcb9d2f3cba975a8a302284a456d1068619bd1ac6ba1e660530b630a020046e618ca67453867d341e146c52e64ac02ad0dc8bfd2ffcbfb))) else (if page < 22 then (if page < 20 then 0x3ff5472365d7875c95d9f220d5b64aa5b5d6de913d5dac8fe3f2566a58d5142079503d6de406f6d35a6444fdb4a47b9e8d4df58264f80cff79c4b8b6b5c2796fb81ab71e195a21ec1ac0af868a0364cee46a8d533548d5a241090d049071304b0bf64b55e2579edf117511b476b59829 else (if page < 21 then 0x418058977d4b745a45bb451114452155be615612cf888417a6c8de1940754f75a0c67015203896c45b62098d727054222475cd2d22e8114913d967b36fd5ab56c0299084417f76755387bc03517509d7c07f582756c555680f4e235a61471551d4e45394f36388554857296084921162 else 0x2fb0b396e6418d0729d384649df15ee56685ee97944505ae30e0106440c80932aa87cd5aa81da6a68f4a3d3914d54a418a69d5d0c7c0dd66034d040707c26b5c2c0e269d10015a103790b7c8b06739dd328f81ec8874ceb19b0bf75ab06826ad06d82814e2935d4ea428a4ebe59b52cd)) else (if page < 24 then (if page < 23 then 0x4ab8cfa33e526241f50290d2c15e7ac5ac36d7d1c74e6ce2e48a2027219dbe50745adc4dad7043fd0ff856b0e0c6a11b4877120115d6c4e75c20b322819a6e061005916b8f324b4c37b1c0cd015f40d050d8438a0d241752f64bce07611760128b993a7d2d445f429428cc88f0d5035e else 0x6aad1634be53d440e9d317b5d9ff4bf923240e50367f4db756bbd2ab77d08964f041885a2031b0c841960735d620c7c3410988bbf0b681ba0dd418934f01860b4c113060413d226ccf333d0bc860d429d0b545330cb5b4f2269b774eacbf541741ad15586f52fc853015a856452dcd5d) else (if page < 25 then 0x418539421d93966d919010d892d1626503f4c1d6a50da1afe0db9ac201380fd5a501a96b105ab7c013754dbd3f02ef007f2ecd6952ec84192db4b402fb43325ee032b2e41aa6016032e4c095410e0d0c12fbc1c30b899d21a50d020b8d06750ed037782530a4c04e4c34e0d7c389c0ef else 0x88a5398)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4f980fb46c45718ad434b0cc22b58ad4a7106d5acb6ff4b92513db5d70996ef8ad4e8430362b56a5832e4fa5738485a2b50dbe2b50ddc37602640960cd91888ad62b539f16d08ad406f01d22b50f0d5a42dac412019d2ef8ad5fd38ad496d010a2b52309a970aa22b54f9c0002e1c054 else (if page < 2 then 0x4d352236fc05d284122b50fc93ed8ad5c170e1dadc5071bdd8ad4e6d7c99dbb027051c6abcba339c188f0cc9db6497a2b58ad4bfe8ad62b50b6e2b54399fab4c4a2b516de2b548122b54541c198ad50988ad51840d9e2b58ad42b36d840da8ad508058cdc0e8ad508147cdca88ad62b5 else 0x46162b58ad62b58ad62b58ad62b58ad62b56c4a2b58ad62b56c722b58ad62b58ad62b58ad62b58ad62b50df22b58ad41e1319917e8ad62b58ad62b565962b58ad62b58ad62b52ddd18a46183654981c1a8ad62b58ad62b58ad62b58ad62b58ad5baa8ad62b58ad5bef3b8e2b58ad62b5)) else (if page < 4 then 0x50122b51f422b58ad62b58ad62b58ad62b58ad436c36c22b58ad62b58ad62b57f9a2b58ad62b58ad54228ad5b25657e2b58ad62b58ad42b06f3e2b58ad62b52e55bbf8ad62b58ad62b58ad50528ad62b58ad415f23e22b58ad62b58ad62b58ad62b542862b54f4e2b5460976f8ad43a1 else (if page < 5 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad51c28ad62b58ad62b58ad62b58ad62b56d4e2b50e5e2b58ad62b58ad62b50b962b50aaa2b58ad62b58ad62b58ad41e28ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad5ac98ad62b5 else 0x8451b340bc62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad60998ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b55e322b545f1ac3671a2b522a62b527722b56a662b5067107a8ad5bf86b851b860ba2b56bbe2b56b0a2b5))) else (if page < 9 then (if page < 7 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b546b1df18ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad51f48ad62b58ad62b58ad62b58ad62b58ad62b58ad62b571262b58ad62b58ad62b58ad47948ad62b58ad62b58ad495a8ad62b52d322b58ad62b58ad62b5 else (if page < 8 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad5966417a2b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad4a428ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b55c062b58ad62b58ad55f78ad62b58ad62b58ad62b5 else 0x8ad62b5265e2b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5)) else (if page < 11 then (if page < 10 then 0x8ad62b58ad62b54f962b58ad62b58ad62b541fa2b56f6a2b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b54c462b58ad62b5 else 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad4ee50dfe2b58ad62b58ad62b58ad62b5) else (if page < 12 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b541b59648ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad4001 else 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else (if page < 15 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5)) else (if page < 17 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else (if page < 18 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5))) else (if page < 22 then (if page < 20 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else (if page < 21 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5)) else (if page < 24 then (if page < 23 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5) else (if page < 25 then 0x8ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b58ad62b5 else 0x8ad62b5)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x19c06e02f013ee02f013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013e1020808403304042019008e1020808403b0404201d00ce1020808403f8404201f008c1010807c0238404201f00cc1010807c0330807c032011c202100f80760808403e01d8403e01d008c201f00e80663e11d8f84663e111be03f00f803e3a119b601f00d802ed807c03a01bec03e01d00dfc03a01b005c64223f80dc03e017ae03700f805eb807c02e007dc03e017003d700f806402fb807c032017f806402e0078402200f004cf017807c01f3c03e00f003de01f007801e7807c01e00bbc03e00f005cf017804401f3c03e011007de01f008803fe011007801fe011007802e680b403a00d9a02d00880366807402200db403a011006cd01680340173403a00d005cd008803401724052019004c9014804401324032011004d2019008802648064012007a4032009003c9008802400f48044012007,0xaed0abf0a920a640a370a0909dc09af09810953092508f708c9089b086d083f081107e407b60788075b072e0718070206ec06be06a8067a064c061f05f305dd05b005820554052704f904cc04a004730445041703ea03bc038f03610333030602da02ae02800252022401f701c9019b016d013f011100e300b60088005b002d0000) else (if page < 2 then (0xc102080fc063fc07e02f00fff01f80dc03ff80dc05e01ffc07603700fff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03f0407e037017ff02080fc0770407e03b017cec25f3b08ece817403e01e00ec06402a00d5d81ec07601bbb03d80ec0577603b015806eec0f603f01dcdc25f3708fcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e02600b7701b809c02fdc07e037013c081c4082031e20410188047880c4052011e204101880a6080c4052011e203101680478810406202d820310168047880c405a029c405a029008c101880b4053c406202f008f102080c405fc406202f014c101880bc053c406202f016c101880bc05b880bc05a0299784b65e12997847e5e11d9784665e1119684a65a11d9684665a111d603b01780afb01780ac017ac05a02b005eb01780b4057d80bc05a02b94847e52119948447380bc04e007,0xac00a910a630a350a0809db09ad097f0951092308f508c70899086b0855083f07db07ac077d074e071f070906f3068f062b05c70599056b053c050e04e004b204840456042803fa03cc039f03710343031502e702b9028b025d0230021a020401ee01d801c201ac01960180016a0154012600f900cb009d0070005a0044002e0000) else (0x61028813c09b4f0a0d3c25f4f08fd380dc05e028013c09404600753819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e04600753819c06e02f013c0940460076781bc09e04bcf028813c01f9e06f028813e9a141ba04d02280376817409a045a204d02280376814409a045ba05102681166812c08a00dda04d025811688134096045d604f025802ed813c09600bd605b027812e7813409600bd604f026812ed813c09a04ba484a6c812408a009d205902481168812408a009d20510248116c81440920459204702280274812408e045b20490238116b813c08e007ce057027811e7812408e007ce04f024811f140aa045002e2813408a005c502a813408b8a0490228017140ca049022e28154092045a084be8212da084a68211fa0847682119a084468008002080f80780380180082800c002080f80780380180082800c0040010407c03c01c00c2800c0040010407c03c01c0082800c00400104078038018008304102041010e08204082031c102080c40438204101e80870410204101fe0810407e021,0xc8b0c5d0c470c310c1b0bb70b530aef0a8b0a2709f809c9099a09840956092808fa08cc089e08700842081407e607b8078a075c072e070006ea06bc068e06600632060405d605a8057a054c051e04f004c2049304640435040603d703a80392037c03660350033a0324030e02aa024601e2017e011a00eb00bc008d005e002f0000))) else (if page < 4 then (0xde06702780bff81bc0ce04fde06b02780bff81bc0d604fe206f02780bff81c40de02ffe071037813fe81b409a02de206d02680b7e81c40da02dfa0710368137681ac09a02de206d03580b7881b40d604df206902480a7881a4092029f207103480a7c81c40d2049d206702480a7881a40ce029f2071034819ec214fb08536c2149b08506c213bb084a6c211fb08476c2119b08447081740a2021fe05f027807ff817c0ae01fbe057027807ff817c0b601fbe05b027807ff81840be04ffa06102e80770817409a01dfa06102e8137081740b601dc205d02d8137c8164092019f206102c806708164092019f206102c8127c81640aa019f205902b8067081640ae019c205902b8127881840a2011e20510248047881840a2049e20510268047881840a204de205102780470814409e011e2061028813e8813c092011e205102781270814409e049a204f02680478814409e04d,0xa900a620a340a0609d809aa097c094e092008f208c408960868083a080c07de07b007820754072606f806ca06b4069e06880672065c06460630061a060405ee05c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 5 then (0x2040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d038c081fc0fa079bf85f6fe179bf85c6fe161bf853efe141bf84befe12dbf84a6fe11fbf8476fe119fe07b03b80fefa171be8586fa141fe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f2141bc84def212fbc84a6f2111fe07702b80dff81dc0ce037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88506e2137b884bee2129b8847ee2119b88447881b40d2051e206f03681a7f81bc09e02f,0x8aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba058b055c05460530051a050404ee04d804c204ac04960480046a04540426041003fa03e403b60388035a032c02fe02e802d202bc02a60290027a02640236020801da01ac017e0150013a0124010e00f800e200cc00b600a0008a005c002e0000) else (0x7d02f81780bb0590268075f60bb055826fec17e0bb04dff83dc17e0b7be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b7059029812c036f106082c4123e20b10548247c41820b1054e082c4152091f105882b4123e20c105882b7041620ad048d882b4152091c105882b4153e20b10578247c41820b1057e082c415e091c105882bc153e20b105782b7041620af056e082fc1620afeb05782b4157d20b10548296c41520a7052f382dc15e0a7e705b82a414fce0af054829edc15e0a9053f08304142091e10608284133820a104c8247841820a104ee0828413a091c10508274133c20c1050827f0414209f048e0828413e09ddf05f827c11fc20d905082675c16e09904be8824411e089b1048823c1136209104782364411e08d044ef833c13e08fa104f824411f9e0af048823f3c13e091047d7827c12208f9f048823c10f3e091047822e8413a091046e682b412208dad04e824411b5a0910468216b412208d045e482a4122089c904c8244113520990488226a4122089043c081c40c2041,0xc830c2d0bfe0bcf0ba00b4a0af40a9e0a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x7883841a20c9f10688334123c20d10668247c41c20d1066f0834419e091d10678324123c20d10678327841a20cf066f703781a00cf065031811ddc0de068033c1940c602777034019e0ca063023809dbe0cf047813f7c19e0cb027f883b41a20cded066831411bba0cd0628237b41ba0cd062f6834419a0c5dd068833418bba0cd0658317ac19e0cd065f883a41a20c9e90648314113d20d90648317441920c5044ec83441920c5e9064831c18bb20c906383179c19e0c9063ea833418a04580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f01700b00500102020c10508107041620a1020e082e416204180830417a041c105e82840830106082f4143820bd0588106020c105f81070417e0a1020c041820bf050e082fc162041c105f82c4143820bf05c8106020c105f82e70417e0bd020c041820bf05ee082fc17a0a1c105f82f41630107f830417ffe0bf05d82dffc1820bf04fff830417e0afff06082fc16f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82def81780bb05902a813403a,0xd2b0cfc0ccd0c9e0c6f0c400c110be20bb30b5d0b070ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c107920763073406dd0687063005d905820552052304f404c4049504650436040603d703a703780349031a02ea02bb028b025c022d01fd01ce019f01700141011200e300b4008500560000) else (if page < 8 then (0x4041f20f1060c041f20f1070c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9060c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0f9078c041fe0fd060c041fe0fd078ff83dc1be0bfff07b83bc1bffe0fb07b837e020ff07b837e020ff07d837ff41ea0ed06ec041fa0f506efe83ec1ea0ddfd07d836c177fa0fb07582effc1fa0fb05dff83f41f60ebf907b83d41d30107c83dc1ebfe0f706b82dffc1ee0e705bfc83dc1ae0b7ff07c83dc16ffe0f907b839e020f107783b7c41de0ed074ff83bc19e0afff07883bc1cffa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bfa0ed0758337c41da0eb056f883b41d60cdfd07883b41d7f20e906482a7c41d20c9054fc83c41d20a9f907883a4193d20e706482a7e41d20e7054fc83a41ce0c9f1074839c193f20f1074839e020e106f8377fc1c20df067fe83841ba09dfd070837419bfa0e106e8357e41b20c904cfc83841b2099f90708364193c20d906b8327c41a20c9048f08344192091,0xbd30ba30b730b430b130ae30ab30a830a530a2309f309c3099309630934090508d608a608760847081707e807b9078a075b072c06fd06cd069e066f0640061105e205b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d601a701780149011a00eb00bc008d005e002f0000) else (0x3381380930270073201380930240072e813809301d0072d813809301b0072b81380930170072b01380930160073f813009303f0063e013009303c00626012607300c78026012607000c70026012606000c67026012604e00c64026012604800c5d026012603a00c5b026012603600c57026012602e00c56026012602c00c4e026012601c00c67831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e1030ef817f740bbb2059d702be881473409b92049bf01fde80f6e407362031af017d680b6ac05752029a7013d28096840433e01f9d00ecc80664c027220118f007c680362c017120098083c41c20c18083e41c20c1,0x85e082207e607aa076e073206f606ba067e064f061305d7059b055f052304e704ab046f043303ea03d403be03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c01470132011d010800f300de00c900b4009f008a0075006000300000))) else (if page < 11 then (if page < 10 then (0x1f00ac04e01e005801cf005602700e002c00e57027813802e00f0072a013c09c0140078039460980398062a013c0980140078031f80f004981f00e1f00f004981e00e1f00e004981e00c1c00930398183f819c09303f013be019c09303c013b381260730277003381260600277f032012607e0247e032012607c0247c032012607802464024c0e6048e0064024c0c0048ce064024c09c048fe05d024c0fc03afc05d024c0f803af805d024c0f003aba04981cc075e00ba04981c0075c00ba04981800759c0ba0498138075980ba0498130075900ba0498120075800ba0498100075fc0b604981f806df80b604981f006df00b604981e006dc00b6049818006d9c0b6049813806d900b6049812006d740b604980e806dfc0ae04981f805df80ae04981f005df00ae04981e005d5c09303980bbc015c09303800bb8015c09303000bb3815c09302700bb2015c09302400bae815c09301d00bad815c09301b00bbf815809303f00b3f015809303e00b3e015809303c00b3e0158078016004f8015809303000b33815809302700b32015809302400b2e815809301d00b2d815809301b00b2b815809301700b2e812603a011d7024c05c023fe04e024c0fc01cfc04e024c0f801cf804e024c0f001cf004e024c0e001ce004e024c0c001c,0xed90e900e470dfe0db50d860d3d0d010cc50c890c5a0c1e0be20bb30b770b3b0aff0ac30a940a580a1c09e009a40968093908fd08c108850849080d07d107950759071d06e106a50669062d05f105b50579054a050e04d20496045a041e03e203a6036a032e02f202b6027a023e020201c6018a015b012c00f000b40078003c0000) else (0x7d01e8077e80f405be80b403bf408203d8203d00ec101e80b6080f4077e4072019f2039014f202900cf902080e6080e403304072029f203901bf203700cf2037014c101c80dfa8057a8096500af501efa015f404bd4067980573012fa033ec06e033b4052025cc0475808fa01900ae60139601b005c700b801ee009003f802400f14012005ed4757e2c703f807801e00e6070fe07803380fc0700277c03c01980780380133c01c00b6038018006df00ac03c01cc059f00f005601e00e002cfe06602b00fc04c0167c033015807802600b3e016c0ac03c00d8059980b6056013006c02cf805702b00f002e0166602b815804c01700b3c01980a80380130051980ac0540130058028ce05181cc09d900a30398122b81460730177c02b00f002c011d6028c0e602cf804f01e00e601ef805602780f002c00f7802b013c070016007bf01c009c03e0180039e00e004e01c00c001c,0xa930a720a510a310a1009ef09ce09ad098c096b094b092a090908e808c708a7088708660852083e082b0817080407f107dd07ca07b707a4078407640751073e071f070c06eb06ca06ab068d066c0654063c060005b7056e052504e904a00457040e03c5037c033302ea02a10258022901fa01cb018f0160012400db009200490000)) else (if page < 12 then (0xf905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a8257d414bea0bdbd052fa82e6f4173ea0b3ad05482969c1474a0a3b3049cd824e5c1272a093ab046822e6c11a08bc504682168c1274608b93045c9821e4c10bf40f2075f6073ee073ea073de06b015ef035812f681ac057ec0da06bde06d035f7033809fb819c08fdc0de067d2067023f7034819f781a40cfb40ca045da069032f3035f3033fb02d806ed812c0377c0b601bf605f02ddd02d806ef81740b7dc0ae017ae04700bf702b811ef815c02f640ae017ee05902bd902b811ef81640af740aa045e605be6057e6055,0x730070e06ec06ca06a8065f064a06350620060b05f605e105cc05aa05950580056b05560541052c050a04e804c604b1049c04870472045d043c04280414040003df03be039d037c035b033a031902f802d702b6029502740253023f022b020a01e901c801a70186016501440123010200e100c0009f007e005d003c002800140000) else (0x2f81700b705702a0126036a002fc16208002080e00416004001840b804f026808003f7c0a004f824c11db00b80500264127f00e006c83141700a0049f1419a0c9f2077839019e0af0515c0100071034013c092030017dc0100071034018409e030017dc00f207103701a00c205001858010006102f01700a00209701b807c03001780a804d6003081780b80580280082fc07f03d01d80dc05e01f5c010007103601a00a0030f8060828c0f0041de05f028013e09a04b54828013209604a0247841820be05e02e0160040e28134093fa0f506afe83e41ebd60cb055fd83ac157f60eb065f783ac157f60ef075f683ac157da0eb065fd83b41d7de0ed075fb839c14fee0e7063f7839c14fee0ef073f4839c14fee0e9073f783a41cfea0ed072f4839418be40ea0730390145e60a3eb073fd83741b7ee0d906bee835418be40da06b0350125e6093db049eb824f54127ae0d5e406a03301900c50427203501980c50420113f417a09dfd06082f70417a09dc105e82b70417a0bbf905c8267e41820b9c105c8267041720a9,0xc4e0bf80ba10b3d0b010ac50a6f0a4c0a03099f093b08d70880082907d2077b072406e8069f0656060005dd05bb0599057705550533051104ef04cd04ab0489046704450423040103df03bd039b03790357033502f902e402cf02ad028b0269022d0218020301ee01d901c4017b0132011000ee00cc00aa00880066004400220000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x71418004ee202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315fefc08003f81e80ec04f01f4001820ad05482800817e04001fc0fa06e02f00f80771c02280f004001d00d00162007102680bc040011007003280080038810407c03c01c008002300070830417c0bc058026680071030810407c03c0148083981ac0c8063821bc419e0be05782a81230007e03841bc0da06c03501a00ccff07903bc1c80cf0517e83c81c20dd06b024a000c205e02c014007c02000f806801de20e106082f81780b004cf7033c17c0af0548298123f80ed0738330159dc0be05802bc14c08ef806402e01320930447382f81700b704980da000c105f02f016e0a00207f03e01e00930408106000f907a039c1c20c905c7c8384182099049ff83c41de0e4049c001f00e106f03701a00c8049fe03e01ea0e4049ee02f014009d049f202b01500a5049ff03e01c009304081078a0e5066f141ca0c9ea05702b0156093e105c0264126088fe07e0380126081020ff03f01f00930408107f01f00e004982040835009301450018008002080f8060020dc05e0274126091fd070827c13a093ff070830413e093c8054024c120089b082000f207602c0080032016,0xee70ec40eae0e980e820e6c0e470e220e0a0df20dda0dc20daa0d920d7a0d620d4a0d320d1a0d020cea0c930c490be50b8e0b2a0ab90a6209fe09c20979090808bf087607f907a3074d071106c8067f063605df0596053f050304c70463042703eb03af03660343032002e402a8025f021601cd01ab0154011800dc00a000640000) else (if page < 15 then (0x2000f207603081780a003700f8067cc182091cc056027011e08d0426803201600a8050026012208c04258010006102f01700920450104001e40ec07403081780b805801c00833807a02d8003f41e60ec05e50018008002080f80760380187903a81c80b7054829fab1c0c0e206f03200bee008003881b80d004d0185f010007d03a01b00b803ceac70303501980c9f80e406f03501980c804e017008bab1c0c0e206f032013f341780a004e824fab1c0c1c807903881a80d3d58e060e403881b40cc02ddd86afeac70307201fc0de064027f4108083c818207e03901c3a01c5c0de04f017c001820be05e02e0122040f2076839819a0ad05175638183900de06402780bfc81e20ef072033c145700b0054829011e087e006f83681ac0ce04f66830415a0a3048f5036819c0cb0457503681980cb0457f03e01ee0e606b7203501980c8022009002800c0049581c80d4066032008a3a07401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b0059978c6a0ba01d5d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809dcb0e060e403271637683900c9c08db20da02d5802aa824812001200857e2aa8248025da8e7e0f207801c80e1d58e820f003875639683a80d55f8114086042002800c004d1065d0640123b483f81f007e03c76b07c01e3b51d041e4072ed073f07901cbab83c80e5c506701038a0ce06071409c040,0x10aa103a10180fcf0f5f0efb0e7e0e5c0e1f0dbb0d720d260ccf0c780c390bca0b7e0b420ae90a900a780a1f09c60987093008e7088e084507fc07b30777073b06ff06c30654060a05b30581054f051d04eb04b904870455040903d703a503730341030f02c302910245021301e101880156011700f200c0008e0069004600230000) else (0xba009804980637c15c09f04981f80c002ed5e09303501980c9f20f107503a4127e20ea074832412774013809300e634057024c120041018f41078024c0e1f009303c01a80cc064e820f804981e3f812607e03501980c9f80e005e028013a093e0064024c0f205900cf802b012604101880bf8a0b701bdc00e206b034014009e030016c001f20f207883b81c80d006682c014574023c0a204f015c09e03e011008003200eeac7030b803901000710370140092041016ff83c81c20df06a024bc81e20ef07202bc1454003f818408203c01c00c005e0208003f81f40dc06c02f016c09a03e8003f41f40f406683141790007f03d01c40dc06c03401780a003eeac72d07b03c81dc0ea074039018c0a605171417603bbc02000fa07903b01a0071d58e06071036819808a02dff07903bc1c80af0517903841be0d404f824bf41ea0cc06403141094409f049024411e084eac7030b802000e20640278134060029c004982040f2041ac04e02601260410160086e816c0ae049810407ffa0e106602b013a093fd07883901a00cf058024c1032e01f00dc06002f01500a401df80cc05e027412608ce105b82a01400990498243f81f80f0070024c103d58e060e403c81a80d20298003c41dc0ec06802a78a065026f4037681a80cc064e046b1ff077039c1bc0da05f02e816fc40628117c41c80d4068833c18a0849701b807c03701800bc054029ad051024812208d0435a604c0063901a80cc06282a4122089ed07582f81600af0537683ac1600af053023bb817c0b005782a811ddc0be05782a814c08eaa800a0030013401980a004e024411c08a0440213f81c00df06d035819dac41e79e0be05802bc1540a6,0x135c132a12d412951259121d11eb119f116d112410f210a9106010170fce0fab0f470ec90e3c0daf0d660d1d0cac0c3c0be50b680adb0ab80a610a0809bf0976092d08e40864082807d20789074006dd0679063005da0591053804ee04cb048c0474041103ee0398033402eb02c60270022701de0195014c011a00aa006100490000))) else (if page < 17 then (0x5c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139f80dd06d035019809cd0058024411c08c0447702c015e0aa053023a000f107703b01d00b08003c41dc0ec0740343f81be0da06b033813d2c03600c005a02a0064001c20dc06c0340141d00d8068032418c088d805c026412c0940446802c01400910470223401600a004882301110007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee07403401610007c83d01d00d805c6402601200890430213601700a004c8250111800a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02faf814009f04d025811dbc0a004f826812c08eb805802a414c0a40447402e01600a90530293e01d20e6072032015150098048022410c084ec05e02c015a0a40467602f01600ad05502933015809c0468228109980ac0480234114084d805c0264126091fd0708274126091fd070830413a093e1067827c126091ea05d02b015608afd07d03e41b80c1ec06082b415208c8003f41f40ec06e76b08003e81ec0ee06f01fa000f9074035418a0b88003fc1f20f40738360171c507f839c17c0b805b82c812d0007883841b80d80500247a083f012607ce82101060824c0f8078d62093afc09300c8044014009ba00c1050824c030010ba00c1050824c038010e80703d5e0e004981e40b4059bc02000f2074038819c06f2e01f00dc06002f015004400fabc12605d02b013403bfc0f206102800dc03e019f106782f815e0a6048f10126041,0x11d7118e114410fa10b11068101f0fd60f8c0f420ef90eaf0e650e1c0dd30d8a0d410cf70cad0c630c190bcf0b860b3d0af40aaa0a600a1609cd0984093b08f208a90860081707ce0785073c070006c40688064c061005d40598055b050204b8046103fd03a603740328031002c40278022c021401c80171010d00c1006c00230000) else (if page < 18 then (0x12803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112c03600f006002d0120032f008003c81d00d005801c5e010007903b01d00d0038a601b00b8050026812801910028008002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03e01780a804c00eb801c40dc06c03401400617004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c03e01800bc0540260074b80dc03e01800bc05400e88014006002000880380110007e83c41dc0cf06682c23805c01e008003a01a0064400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c0140044400a00300100044018008b705782a41480910447883341820ad0550246000fd07d03d01d80bb8003e41ec0f406482e3841820be05682a40810007e83e81e80dc05de702b812008f045021bf817e0ba05b02b813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d0f807003641a80c804c4041f80f80780380181780a004e826812808cfe07783a81cc0ce0574001fa0f40760370179e00b105702b0150090e805c02c01520a60447603701a00cd0620233e81dc0ec0758328155b80d0066832818808c8003e41ec0f407402e2000f907b03d01b00b88003e41ec0e806c02e2f808003e81e80d805cff07d03d81dc0de05f4001fe0fa07b03b81bd0007f83e81ec0ee05f4001fa0fa07a03b01790007e83e81e80dc05e7c03801b20d60640263e01b20d606a0320131c00d906b0350190098,0x140113aa135312fc12a5124e11f711a0114910f2109b10440fed0f960f3f0ee80e910e3a0de30d8c0d350cde0c870c300bd90b820b2b0ad40a7d0a2609cf0978092f08e6089c0852080907bf0776072d06e4069a0650060705bd0574052b04e10498044f040603bd0374032a02e00296024c020301b9016f012500db009200490000) else (0x1d00b805802a4148087fd07c83a01c20c9060df00fe07d03c8170077d80bc05682a412208ccd05e02b41540a9048c001e20ee06682b4123ce0b805802a4148088c105f02a413a0910204600b004100e80640118209f04c82581280889501a807402c015802b0415a09d0498247f419a09d0498246b414009d0498247fc1fa0f907402dee812604c02400ea000fd07d03b0173fa0f90740360183fa0e104e824c119c20cd04e824c123fc0f7073035816d6c0ae054029c10dcc0ae054029c10dcc0b6054029c10d740ae05602ac115d40ae05602ac115d40ba05702ac115cc0b6057029c10dc80ac0540294109f00f7073035816dfc0fb0750368175f80fb0750368175f80f807a83901a90007f03d01b80bc04101f00f00700300104001e40ec07403081780b005001c00830010006102f01700a004101f00c00410007c83c41d00d806802e01600a2b002000e206102f013404001db002000c205e02781240400199d02e80fe05b01f00ec06401d8003fc1f20f407002dc1300938c01a409204501c00800320148c012407002000c80580297804001e40e805f02b80e3fc1c20c105e02e015e091ff07e83c41dc0d005802b6300370100064028011003d800fa061027813408201f9701b807c03001780980170007e83c41dc0e80678337e41e20e106482e0160093f907383601a00cf0648223401920c1054828012208ee106082f81700af0568102000fd07a03c41b80cd05e5200d0058028012408c008bc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e4700b802000e806802800c9701b807c030017809801d6004001840bc0580280082c008003081780b805801058010006102e01600a0020,0x13ad1364131b12d11288123f11f511ac1163111910d01086104a100e0fd20f960f5a0f1d0ee10ea50e690e2d0df10db50d790d3d0d010cc50c890c4d0c110bd50b990b5d0ad30a5609d90968090408a0083c07d80774071d06c60670061a05c3056c051504be0468041203bc0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 22 then (if page < 20 then (0x31a02b805da18190048bf40ac05400b00515501140860426af05181cf81828e3005802a80dc04001f00cf02357835c0b4054be02000fa07a03c8170079c20cd0608274127f20f406082b4152093c680f605c0298126036e820fe04981fb8a13a03d00f807803b01b806b8a0ae049815405dabc1c0093030687070033812607f02fdf9073830417c09301b57e049811401e00a004eaf04981fc0de064017fc83d01780ad054824e4c12004f00f803c009c20c90548264127c20c904c824c1237c0b705782a4126036c90608280132093fd05d027412604901d4001e20ec068033c1600af80030417c0b005001038a0cd042f101820419401c40ce03701800a40490007883b81a00cd06082b68007d038810407c0290104001e20eb0740384152091a080ec06002d0100074017c506082dc1640af053025a30079030810403a0190044001c20de0680324182099e106782c01320910470233e81e40c204902280740331802c00dc04001f00c80223805c01e007c03a01900647009a03c01000740340149600f006002d015004400b2802480e00600290130092f008003c81d80e804901c4bc0ec06e034019c08c0269481d80dc068033811804d7103b01b80d0067023009a5e07a02f01700b604a00d5fc0f405e02e016c09401a8c811804c016007002000f6103b01780b0057023005ac2046013005801c008003d800fe071030816009e020bf01fc0ec071030813c07df20f107703b01820a98003c41dc0e806802b7f41f20f607883a0171f20e106f03701a00a0f807002a4140099049c001e20ee06482a4123900c50540240112086,0x127e1259123411f511c3119e1186112f10f01099105d10140fc80f960f320ef50ec30e770e2b0ddf0d930d4a0d010cc50c890c400c040bbb0b640b1a0af70ad40a7d0a2609cf0978092108ca0873081c07c60771071a06c3066c061505be0567051004b90462040b03b4035d030602af0258020101b8016e012500dc009300490000) else (if page < 21 then (0x3ab1c0c2220fe03f81f40e205e028013c07c030b802000fe071036013c0600118003e41e80f007203601900b805470235781fc0be05400ff5638181fc0e206f032702357824f58197438a04c0246ae0e2813009174014409800c7c838413a09904b4b00d804d01e00c005a024008df810007f03e81b80b604f01f73e376ec02800f005a02900880380180088003e41e40e106e034019e0a00497c83c41c20cf05782a6fc08003f81f40dc05e01d80bfab1c0c0fa06d0330137b51abc0d40660324001840bc05802800e004001900b00535785801a809303f81f40c205e02a0140092020008f030bf04b81fc0e404001fc0fa06402f013c07c030017803be41e40da06c8264125c20cf057828013e09388014009e030016808002200be046af039c400a004f01800a4040011003f6a381fc83c81e20ea074828b8185f81fc0e404001fc0fa066032017809e03ea003000fe04101e00e0060020f907382dc1640af04b00da3c05e02780f804001f00b00478183900e406a03301931a03e41e20ee06802bc06c028ed407203501980c805a02b01535881680ac0548003081780b8050018008002200e0064001c40dc061028013c092045018008003e00988013c0600200088030011c4051ff83781a00cf06502bc12204eff07e83e41b00b78f01fc0c203e010007c03400efd07083781b00d00507c03c01700b0054828efc03c41b00d00648318032011004eae0e282177601680ac054d5e09303f817c0a804fdd80da06b0352fc03a01ce0b805b82c015a028e280e403265f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04ed840d402a6db06d016b2e02e80758d016c036,0x134a12b0124c11db118f1143111e10df10ad107b103f0fdb0f770f5f0ef00e7f0e360dd20d860d470cca0c230b620b190ad00a6c0a4709e309cb098208e80884082e07ca077e071806b206800603056c051504ff049c046003fc03b3036a02f702d202a00254022201bc01970172014d0128010300de00b90094006f004a00250000) else (0x58010007f030816009e04901050010007102080dc05a02000ffe83e41e20d0067831416009388014005a02000880380112803c81240600290120022000e106f036019a0c50505e010007f03c81d00d00378003f81f20f407803981c80d606402e016c0a8f9079038419a0c806082b41500920488213e41e40e106a034019a0c104f82480c1c20cd06402c015a0a80500260122084e106683201820ba05802b815a0a004c0244114084c680ff07c82f817009301b4001c20c105f02e015a091e060fe07202b810007f03e81c40c805e028013c07c03001780b401d7004001c40dc06c0248114061cf8e2a06f02780bebf022810c08404001fc09204101e00c005a02000f8074032004b804001f20f2070835019a0c8060824812008003f81c40d8060027812006001eb804001f20f207083341900c1049024010007f03881b009e04801800639f1c540d40668c02b8138098049816008202e0044001820be05c02c013a091e285c01f809304001c40dc04f02480c005b7004001f40e206802780c005b8d01ec0be05c02c812c036fb07903b81cc0e406f03581a00cf064028810c04edc05001f00c005e026010004401c008e106682f013a094048c001c20c105e02e01600af04fff83f41f20f606482e3f41e40ed07302b41451801c00800320160088017a01bb40fe06f03200be000f907b03d01c00df06a02e01311c01d80b404001d00c802f5883c00e12808e00f0070030014809804001d00d00177017809d04d0250123c0c3880fe07901f40e204101800bf5881a80cc0649701c40dc03e01b80bc05200edc06c01f00c005e02d0150098019fc0ce04f02480dc05202400ce803241600ad05102801240910476382b81500a78003e81e80d804d01e00c005a02400ed540148064014009eae6b1d62023d62013b002000e206102e016c09e020eac70303e81c40da0668003081780ae05001b8080032014f207303341780ad0548288123a20cba11808003e41700b005480dc04001d00c805ae8028813801c9701c40dc03e01b80bc054029c680ae05400dc04f8d015c0ac01d80aef811c04001f40b603b01000771a030416202e0166b107001838185f81fc0e404001fc0fa06402f015c09e03e,0x194b18e71883182017c91772171b16c4162c15a2152514a8140413ab13541279121511d6110810080f220ef00e7f0e280d9d0d390ce00c3c0bc00b770b130aca0a810a2a09de096d091608f10866081d07aa0778071406a5064305d305a4052704e804d004b804a0043c03f00380031d0276024401e001a1016200fe00bf009a0000))) else (if page < 24 then (if page < 23 then (0x17c03f81f40e807103580f25006801b80c005e0290124a009203701800bc052024bf01fc0fa06e02f01040777003e81c40dc06802800c2e007f03881b00d0041017c780bc04101b807c03200e8c015c09202000c801fe41e20ee0708324161d00c906082a4148091fd07a03c41c209d049da607c832412604101cde00fa07903b01600832803400dc05e02d014f282e814408a04300ebfc1e20ec074038419f1802c00dc03e01d00ce4831418209d04c825a5003701780b4052008fd066830415a0aa048e082f815a09904881039f83f81e007e03855507e02b80f802eaaa0fe05701f805dabc12605a02b0153a083c01500700145802a4146099048e482e0140099049f4030415a0a90537e83e81e20e1066c041e20c104981f2e80288120010d5e0f004981c2e8028813c01eba00a204e00737817c09f04982478012006102f01600a004d022808003201600880380112e05701c80dc06401f00dc06002f016804801c004bf01fc0fa07903901b80cc06402f015007c0220094001e40f107603901a00cd06082b414408c01675638185f810007f03e81a40c805e02780fb0010006e02080f807803801800bc05400eb604001fc0ec06e02f00f8070037019005a5e08003881b809204501c00c00520248003c81e20e806a033c18a0b00510213881b80d806802800f006002d01500930010006e02080f806002f013008001d0007f038819c0bc05001f00c005e00eb602f016007c037013008003e01900770030014809804802000880380180088003e81e80e806102e01600a003c0104001e40e806803081780b005001c0082f012804001e40ec06801800a4011fc0fa07a03c817009e03e01e00df901a80c8037017809c02400a00279038813c09204101f00f005e0208003f81c40d605e02800f806002bbf02000fe07d035817809e03ebf01fc0f2071037017807c0378801c40c203000f804401c00cb002000fa06102f016004001dbf82000f207603080dc03e0198f017807c03b010007c03a00e9701b806e03001780a403e00e,0x175516fe16a7165015f915a2154b14f414aa1461141813cf1383133912ef12a6125d121311ca1180113710ee10af107010310ff20fb30f770f3b0eff0ec30e860e540e220df00dbe0d820cd10c2c0b870aef0a6209d8094e08d0085207d6075906dc065f05e4056704ea0479040a039b032c02bc025801f40190012c00c800640000) else (0x4001820be05c02b41400918003e41d00d906b82f81700b701b7f03f017c0bc057024c0fe04101ffb83d41d00c105f82e015c0a9020eaf07f01c40de064017c001820be05c02b41520a08003f81f20f407083581920b805b7703ac1820be05782b411d8d01fe0f905f02e013c09302080fff81f80c105f02ec12603afe06702b80e206f03200bf3812607103781a80c802f8003fc1f80e106d03601a80cf06603278a0be05c02dc15c0a8049c001c20de06c0324182091eac6b10be04001f20e4070832417007f03e81c40cc06401e4001f20f407803601900c505c02a2a0130080034016009204101f00f006002901000679f83f81f80f207802040830007102c014008203e01800800320110070023ab1c0c1cc0e40330192200c104e826813209601800800300110074801b80a003e01b80bc05202000c804401d4009e03801b80c003e01900a00440113609402d80ec03e01b80c00520260044001e40f107703901a00cd05802a41455006802800c0052024010006402200edc05e01f00c005e026010007c02c00eae037014007c03001780b4040011005d0410007103701840bc04d02280c00410007103701b00a003c01800b404800c8003c81a00c205e02800e00400190045701a007603801b80c005e02d014803a4007002d014809804001d00880380117809402000f207603880e00600290136102780f806001f00b004401c008fa07103081780a004d010007401955023803b0100074034019008801be81c40d003801800b405200c0044c01600a002000f806402200c003c001e40c205e028012405202000cc001e40ec07403400c00520260124a40d603e01e00c005e02d0130092000f207403081780b805701b8083a01760b805682a4148092048821b700f807603001780b404800e00640010407603801780b404802000644009e04901800a404001f008c4009e04902080a40400110077e83901c20de06783041320938003c81c40920300148080033f00f107683ac1780b8054024ff419a0c105e02b413a07c020fd03881b80d006102f0134041f40e8071037018409a03c0184bc0b003001480980400190044a00e204901c00a40480119b02d808203b01b809802d6003f81f40c204f02680825806c01800b404801d008ca00e204901b80bc0520119601b009a03c01680a4023e00cc03801680ac0540265c40ec071033813c092026,0x1b2b1ad41a6319f31983193718e0186f181917a6175016fa16a4162615cf157814b7144613a2134912b2126611db115110d510570fd90f5c0ee00e630de50d680ceb0c6e0bf10b730b040a950a2209b3094308d3086307f20782071206a3063305cf056b050804a5044203df037d031b02b70260020901b2015b010400ad00570000)) else (if page < 25 then (0x2d403341520a304f824411e06102781300920410186402a014609f048823c098041f204902080c005202400e80673019009f048823c098041e283041760aa04f824f041740ae056829012208c045634094830417c0b8057028012206e02080ec0520200077030bf04001f20e807202e010007f03701980c805e02780fba01820a90520244111ac40fe06f03200bf1a04001820bc05802b814004101fcf824411e065d003e01b80c005e02a014809001df00e907303901c20d1048cb807c03b01800bc05a0260077203501980c506082c01520a60520246aa047807c037017808003e01a005001357071400bc0c1e40f007201c00c98005802080f806002000e8064011f20c906082a4148091bf03f810007f03e81b80c805e02a00dc04401f0094001f20f607383841920b88003841820be05c027408100070830417c0af04881032f8314098048022fe03e41e00c102080c00415f825c08a04302100dc03e01800bc04c0110027e03e41e00c10260104060020d5e0930398193f01f20f006082b80e204c02080c00417401f80e0060824c038010d5e093030817c0a801fd5e16004982000fa06102a014009202000feaf0b0024c10007d03081780a805002480833810006e030817809e04902280c00400110076783341600ad0510280124091042504100061028013c09a045018008003e0110074001c40dc050026810407c03801800b40410006082f81700ad04f8246b810007203881b80c805002680f806e03001780b402400e0024400e204d01780b404001100763405b028813c04101ff703981bc0d6068033c1940c802775638184b80e206e03200f807603701800bc01d3605b01bc0ce03e01c00dc0657402c00cd060824c10007d03081780a004901063407f02e012608003f81f40e206e03401900bc05402080f806002901100800112c03e813407803001680a4019b20c906282c014009104758410007d03a018409a04501e008003a0149401bc0ce03801800a40492c03600f006002d0148032e008003881b80ca04501871415c07f03881bc0c804c0247803380fe070037819005ff80f907903c01c80cd06082bc15a0a9c680b6057010407f8d015c0a204f010407fd58e0617004001f40e206e02800c0053280328114070030014809b1a02d815c0a8013cb00fa07101e00c005a02a014ca008a03801800a404c005,0x1aea1a4319e0197e192818de187b17c7170616bd167e160b15dc156d151714b3143613b61391134512d5128c11e71190113910e210a3104d0fb30f500f1e0ea10e480dfc0d6f0ce20c4b0bdb0b430ab90a620997093308e7087707dd077906df05dd057905230498044103ea0393032f02d9025c021d01d1015100fa00bb00570000) else (0xeac6b00e283501a00ce06683201820b805802b01520a304f826012208f02601072e04001f00cd054828c13e091047816009e041,0x19c009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1602 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8745 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x40000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000116102010112088102800000000000000010020000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8746 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8746 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8746 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8746 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8746 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8746 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8746 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8746 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8746 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8746 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8746 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8746 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8746 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8746 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8746 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8746 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8746 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8746 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8746 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8746 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8746 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8746 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8746 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8746 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8746 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 2, refAt (1600+i.val)<8746 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1602) : refAt i<8746 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := seedPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8746, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1602) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8746, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1602
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd84e1803360d3600cd830d8033608ae00cd822c80336068a00cd830e80336143600cd8390803360d3a00cd83c280336167200cd821580336060e00cd818e80336091200cd826b8033609a600cd82658033608f600cd839880336094a00cd8100803360aee00cd82a080332091305730244c0454091301230244c073c091300e90244c13ac091308d30244c107c091300890244c25dc091304970244c2bfc094100e98254803a615fe04b48003c270c000f04570003c1164000f01290003c15a4000f03450003c186c000f05dd0003c176c000f065b0003c220c000f06010003c0ba4000f05810003c205c000f06f10003c1bb4000f06e90003c1874000f0a1b0003c1a6c000f09c50003c1394000f06850003c144c000f05a50003c1224000f048f0003c12d4000f04b10003c11dc000f07350003c122c000f07730003c06a4000f006b0003c1b7c000f072d0003c1b64000f04e70003c1294000f00e90003c0454000f01190003c26e4000f096f0003c001c0e2504e783428139e0f9604e781838139e0c1204e785f68139e07f603428244c270c0913069b0244c186c091304570244c1164091303450244c187409130a1b0244c1604091304e50244c1694091305dd0244c176c0913065b0244c220c091306850244c144c091301250244c281c0913077d0244c15a4091304e70244c13b4091306010244c0ba4091307210244c13ac091305330244c04040913006b0244c1ee40913047f0244c1214091307f50244c12240a1706df0285c1b8c0a1706e70285c1bac0a1706ef0285c28740a17050b02dbc11ec0b6f030702dbc18240b6f0bed02dbc0fec0685050b80448142e11a6050b81278142e11d6050b84768142e0476050b810c8142a09d705a70275c282409d709d902754169e040205a784f381d4a0a6709c30299c1a6c0a67061b0299c115c0a6704590299c0d140a67061d0299c286c0a6705810299c13940a6705a50299c17740a6705db0299c196c0a6708830299c1a140a6705130299c04940a670a070299c1df40a6705690299c139c0a6704ed0299c18040a6702e90299c16140a670a750299c14cc0b4f06ef02d3c28240b4f050b02d3c1bac0b4f044102d3c1b9c0b4f06e302d3c1b7c0b4f0a8f02d3c15dc0b4f094d02d3c28340b4f0c7702d3c022c0b4f0a0302d3c039c0b4f011502d3c048c11a505a58342816960bba05a582ed816960cb605a5817481696138a05a581488169615d205a58414816960f9605a5818381696076e0bec82c2c270c0b0b045702c2c11640b0b034502c2c186c0b0b05dd02c2c176c0b0b065b02c2c220c0b0b068502c2c144c0b0b060102c2c16040b0b080f02c2c1fb40b0b058502d2c15e40b4b057702d2c15cc0b4b057502d2c206c0b4b047b02d2c11d40b4b03fb02d2c0c1c17e90585834281616101e058584f38161601e6058584e18161608ae0585822c81616024a058582ee816160bb60585832d8161605d20585840b816160d36058584e281616022a058580918161604a20585846981616083e0585863b8161615d205858288816160dd605858377816160e4a0585850e8161616220585852a8161611d60585859f8161610360585822782d120a2306e70288c2a24140504e583be813960ad204e58273813960c0204e5817481396138604e5822b81396095604e584f081396090204e58277813960fce04e583958139609ca05118377814460aee051182a08144600d605118407814460e9a05118375814460dce051182c18144607be051180668144608aa0511834e814460622034281efc180407bf02e901efc10ac07bf00f301efc144407bf0c6b01efc2ce407bf03df04f3403360ad200cd808a80336023200cd809180336045a00cd849680336125600cd84838033610f600cd820d80336089600cd8066827a20b0706e702c1c18240b07060b02c1c183c0b070a0302c1c1a3c0b070a8902c1c039c0b0708d302c1c048c02290581830681d7a0a67043d0299c15a40a67061b0299c270c0a6704570299c11640a6703450299c18740a670a1b0299c29d40a67072b0299c1bbc0a6706850299c27b40a6706eb0299c1cfc0a6706e70299c1b8c0a6706df0299c2a3c0a6705770299c01ac0a6705110299c144c0a6701150299c048c0a6709070299c106c0a67007f04f44144e08aa051383488144e0d5a051381c7820720a2305e10288c17740a23042b0288c03ac0a2302f506064143e022a050f80918143e045a050f84838143e0b6e087a8285c15a40a17061b0285c270c0a1704570285c11640a1703450285c18740a170a1b0285c1a6c0a1707fb0285c28f40a1707ef0285c1e8c0a1706ef0285c1cac0a1701a90285c1bac0a1706850285c27b40a17037b0285c1b9c0a1707eb0285c1b8c0a1702670285c03cc0a1706df0285c2a3c0a1705770285c01ac0a170b110285c04540a1707f10285c04640a1704030285c25bc0a17081d0285c10140a1703610430413b60c3a04ed830d813b60b4e04ed82d2813b60b0604ed82c2813b60eca04ed838f81c9a09cf05330273c1c1c09cf070d0273c169c09cf05a50273c170c09cf05c50273c171c09cf04ed0273c12bc09cf04e70285c1a140a1707eb0285c099c0a1700f30285c1b5c0a17025904d1413de18f204f7814d813de053204f782e9813de0bc604f782f2813de0c5604f784fa813de145e04f7822b813de08b204f78381813de068a04f783a2813de18fa04f78174813de0c0204f78422813de169604f78154813de190604f78383813de0b0204f782c1813de0b0a04f78288813de0a1604f78289813de13ee04f78287813de09ee065f850f8197e0152065f83778197e0dd6065f83738197e0dc6065f836f8197e0dba065f863f8197e0e56065f85768197e0cbe0a2585128320603520c818201832021907029b0641c28bc190707030641c31f4190706010641c1794190705e30641c0ba4190708450641c0aa419070b4b0641c31e4190707450641c115c190704590641c0d14190709f50641c1e841905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1fb80ea807ee042e01fb80e2807ee030a01fb80d2807ee0ad201fb8174807ee138601fb834d807ee0c3601fb822b807ee08b201fb81a2807ee0c3a01fb850d807ee0e4201fb83be807ee0a8201fb84b7807ee125a01fb809e807ee0cde01fb80b8807ee088a01fb80ff807ee03f604d383a98134e0fde04d383f88134e135e04d381be8134e16860bcc81f0c178407c305dd01f0c177c07c304bb01f0c132c07c302f501f0c182407c303e1017f4122600e2048980d2812260232048980e7812261266048984828122609d20489823f81226028609b48243c10a4090f05790243c15dc090f03430243c0fa4090d00cd803880336034a00cd821d803360ad200cd830080336102e00cd8378803360dda) (ReplayFast.packedGroup 2 0x7fe08aa01ff8347807fe0c1e034280fdc160403f702e900fdc180403f7048700fdc10e403f7007100fdc15a403f705e100fdc177c03f709c300fdc115c03f7048900fdc045403f700eb00fdc039c03f703e100fdc07ec03ff047b00ffc182403ff02ff00ffc0f74068501fb8038807ee1266))))
def a0 : List (Nat × Nat) := [(3,0xf806703341900c105702a41440a004f824c12208a04301900c004902080c003200e), (102,0x1fc0f806703341820ae054827c13809304881900c204902080c003200e), (116,0x5801fc0ce057024c10006102c012405c020), (253,0xff07c037c19c0cd06082f81520a2050024c122080032018409204101800bc03200e), (255,0x1f00e006082f81700b0050024c102041), (495,0x74131a03041780ae054828013e093048810407e02f), (579,0x1fe0c105f02e01600a004e024c08203d), (627,0x1c507083041760b8058028013e093), (629,0x1c5c1fc0ce04981bc0c802f), (635,0x32014609f048823c098041), (647,0x10007903701a00ce05802080f807803801800bc04000e), (648,0x65c05d02b815802b), (649,0x1fc0f8070836019a0a00498244102041), (704,0xcd060828013a093), (705,0x19701f00e006082f415c093037010407803801800bc04000e), (706,0x1c0c1f00e106703341900c105702a414009f049824411406e032012408203801800bc04000e), (722,0x1c507083341900c105702b41520a004f824c12208a), (723,0xe2e0fe04981bc09e02f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8830042c1604010b069b0042c1874010b0a1b0042c1c84010b077d0042c021402770685009dc144c027704eb009dc241c0277024f009dc028c0277017b009dc06a40277000f009dc21f402770141009dc04ec039701e300e5c05c409d101a9826f806a609c601a9810e823b2010b05670042c0214035304df00d4c29c4035304dd00d4c13640353047d00d4c136c03530a7500d4c1c1c0353057700d4c01ac0353027f00d4c1d340353011500d4c048c120d0085800780216010a01a98274806a60fda01a98242806a609de01a983a9806a600d601a980d2806a6172209068042c003c010b01e30042c06a4010b087d0042c0214039701cb017fc25bc05ff047f017fc120405ff0071017fc09fc1265023b84e1808ee0d36023b811d80bfe061602ff82fc819fa04770411011dc1a3404770817011dc1bc4047706ed011dc1ba4047704b9011dc1cdc04770a01011dc12fc04770479011dc12ec047706e7011dc078c047701a9011dc15dc0477006b011dc31ec047706eb011dc2f7404770b11011dc151c047706ef011dc115404770267011dc2cfc04770a0d011dc130c047706a704ba4039e102e00e783788039e0dda00e783748039e0bc200e782ef8039e138600e7822c8039e08ae00e782158039e01d600e780798039e01ce023b8084808ee0972023b83db808ee0e6e023b8261808ee097e023b823c808ee0c12023b817f808ee0dbe023b8342808ee036a023b81e8808ee097a023b83ff808ee135e04c080dac180c036b0675033b404260bf20be48003c0a7c000f0c790003c13dc000f09c30003c2714000f07bf0003c1604000f05e10003c1774000f05db0003c177c000f069b0003c1164000f04570003c1df4000f0c690003c0a54000f029b0003c0a64000f040b0003c0ba4000f06010003c196c000f00e90003c001c0213045f0084c119c021307ff0084c11c40213045d0084c11a4021304610084c11bc021307730084c02a4021301250084c1b7c021307070084c1b8c021306e70084c1bac021306ef0084c29d40213074d0084c06d4021301fb0084c04240477042b011dc03ac047700e7011dc277404770465011dc18b404770609011dc31dc0477064f017f40426021208d280fdc107c03f7008900fdc31dc08c901b5853a806d60ad601b58085806d604fe01b582c2827820213024f0084c048c021307ff0084c1b7c021306e30084c1b9c021306eb0084c1bbc0213056b0084c270c021301150084c01b4021309e10084c1a14021304e70084c11cc021304650084c2874021308eb0084c23b4021302190084c08ec0ff50007863c8001e13860007834d8001e09ee000784e28001e0f7e000780748001e053e000782c08001e102e000783be8001e18d20007814d8001e0532000782058001e0ad2000780038042608fa010985398042609be010985388042609ba0109826c80426094e010982bb8042600d6010983738042614ea0109838380426101e010983a680426092a0109805480426020e01098084806d60c1201b58307806d6063a01b582c1806d612c201b58270806d6167201b58342806d601ce01b58139806d6087201b58271806d6046e093c8084c1804021302e90084c0f7c021308d30084c048c021301150084c1154021302670084c0d0c0213031104f34041e083e0107863b8144201d306010074c178401d305db0074c182c01d302910074c179c01d308290074c17dc01d303b703514001e18f2000784e18001e08ae0007822c8001e068a0007827b8001e138a000783df8001e0c36000782ee8001e053e000782ed8001e0cb6000784418001e0c02000786348001e0d360007830e8001e1436000783908001e0bc2000782ef8001e052e0007814a8001e05360007814c8001e081600078003803a601d20107808380426167201098084806d60c1601b582d2806d617ea01b581f0806d60f0a01b581ee806d60f9602fe8084c1784021305df0084c270c0213010900dac1f2c036b060900dac31dc036b02ff00dac193c0d2d0109859c8042608720109807f80426021201b58300806d605d201b584e1806d60d3601b583be806d6036a01fb84ff807ee096201fb8255807ee0ffa01fb8252807ee091e01fb8373807ee06f601fb805e807ee0dd601fb8256807ee0dde01fb8201807ee179a01fb853a807ee068601fb840e807ee088a01fb8407807ee0c1e01fb821b807ee103601fb8369807ee04b6097a80dac0424036b00a900dac1f94036b049900dac124c036b049700dac1274036b040300dac1a14036b081d00dac169c036b04a100dac10dc036b038f00dac127c036b0a5f00dac096c12f5010784e18041e08b20107814a8041e05320107814f8041e0656010781838041e055e010781f08041e15ea0107824c8041e015204aa8074c041c01d300ff0074c042401d305690074c0ba401d3029f0074c160401d30c690074c270c01d3069b0074c186c01d304570074c116401d303450074c187401d30a1b0074c1c8401d302950074c0a6c01d302990074c069401d301fb0074c2ce401d303110074c0c2c01d303070074c0f8401d301b50074c12d401d304b10074c11dc01d300e90241c128c090705410241c07140907022f0241c08740907092d043d406d609d601b58054806d6092201b58250806d6092e01b580da8120e15fe0483812a8120e093a0483810e823b207c3029101f0c179c18e901fb821d807ee0c0201fb830e807ee0c3601fb84e1807ee08ae01fb8157807ee0f0a01fb8066807ee03f603e1805880f86015203e181f08120e08f6048384d78120e093e048382798120e16860bf4823dc180408f70483023dc11d408f703f105fa40f860c0203e1824e80f8609e203e181f882fd203f704b100fdc11dc03f709af0259403360c1e00cd81f480d0a000f06010003c0ba4000f05810003c270c000f09c50003c27e4000f04570003c001c019b043b0066c033403f7031100fdc2ce403f701ff00fdc07ec07c304b101f0c11dc07c309af01f0c2d4c07c3060f01f0c0fa40685) (ReplayFast.packedGroup 3 0x13b83f1804ee08b2013b826f804ee14e2013b826e804ee09b2013b8233804ee14ea013b8383804ee0c06013b8359804ee036a013b8407804ee0e9a013b8202804ee0d0a013b84f3804ee120e013b810e804ee0146013b806b82f3a010b05810042c039c010b068d0042c270c010b069b0042c186c010b04570042c1164010b03450042c1874010b0a1b0042c1c84010b04110042c220c010b023b0042c01cc010b0085009dc10e402770b39009dc0c440277032b009dc13ac02770af5009dc241c0277009d009dc028c0277013b00a2c27f4028b09df0271404ee001e013b843e804ee028a013b80f1804ee12de04848042c01cc010b09c30042c115c010b04590042c0d14010b061b0042c1044010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x145820c805160a9a014582ad805160a8e0145806880516028a01a980f1806a6035201cb843e8072e0d0a01cb80a38072e036a01cb82358072e04fe08f480a2c1164028b047100a2c0514036901a980f1806a6043a01a9843e806a608e601a98202806a60c0606b280a2c11c4028b049d00a2c180c028b02e300a2c0a44028b04e7063a404ee00e6) (ReplayFast.packedGroup 1 0x5161386014583f1805160ace0145822c8051608ae014580518051601ae0145811480516134a))))
def a1 : List (Nat × Nat) := [(3,0xf8064030415209f048823c098041), (66,0x1f00ce06683201820ae054028013e093048819009804101800bc03200e), (102,0x3fc1fa0c105f02e01600a0), (115,0x7c03201820ae054028013e09c049810407e02f), (116,0x7c039019a0c105682a4126091), (131,0x32e07141820ae056027c12602b), (132,0x7141820be05b82b8150093), (157,0xe283e01e40e406703201820a004f824c0c804c02400f806e03001780a403000e), (162,0x4bc1f00cd064030415c0a004f824c12208a024810407c03701800a404c018), (218,0x3e01c00c50608280132093), (253,0x1c5060827c13009301780b4056018), (496,0x6683041740ae05682a412208a), (573,0x1fe0c105f02a414009c04981c005801c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26100e5c2de40397024700e5c09140397025b00e5c2a1c03970ab900e5c2d3c03970b7103894051e06f6014784578051e10be014781c78051e06c20147821a8051e0966014784308051e16f2014782028051e048a0ad4809dc160402770477009dc205c027706f1009dc1bb4027706e9009dc1cd4027706df009dc1774027705db009dc196c027707ff009dc15040277006b009dc27fc027706e7009dc1bac027706ef009dc270c027709e3009dc129c027704a9009dc186c02770457009dc116402770345009dc12ac02770881009dc06140277013b00a3c10ac028f031100a3c0c2c028f030700a3c12d4028f04a300a3c1cc4028f0a1d00a3c09b4028f0a9500a3c1524028f093300a3c2d3c028f01cd0498404ee102e013b8378804ee0dda013b8374804ee0e6a013b836f804ee0bba013b82ed804ee0cb6013b83ff804ee0956013b80d2804ee0952013b80c2804ee0b02013b823b804ee00d6013b8174804ee13fe013b8373804ee0dd6013b8377804ee14ea013b83be804ee095e013b8383804ee01ce013b8302804ee0c3a013b830d804ee1386013b834d804ee1672013b81a1804ee0872013b83c2804ee0bde013b82f8804ee0c1e013b8410804ee125e013b842b804ee0966013b84a4804ee17ae013b821f804ee04f2013b8611804ee108a013b8098804ee03a2013b82028244201cf061d0073c186c01cf032b0073c0fb401cf04010073c1e1416710085814c8021618f20085827b802161386008584e2802160f7e00858003802160d1a008580428039e053e00e782c08039e08ee00e783028039e0c3600e782ee8039e0bb600e7822b8039e08b200e781a28039e01ce013b8154804ee06f6013b81be804ee12da013b8255804ee1102013b8256804ee00da013b85ef804ee0ca60c428073c0a6401cf0c790073c13dc01cf09c30073c271401cf07bf0073c001c01cf068d0073c021401cf05670073c039c027709ff009dc1b9c027706eb009dc1bbc02770a75009dc1df4027704af009dc1c1c02770817009dc1bc4027706ed009dc1ba402770735009dc1b7c0277029f009dc160402770477009dc15dc027704a7009dc0a6c027704a9009dc1814027705e1009dc176c0277069b009dc116402770c69009dc04ec028f094700a3c2834028f054700a3c072c028f07ff00a3c01ac028f022900a3c1de4028f036100a3c0d8c028f0147011bc0d0c046f060f011bc312c046f07df011bc2174046f06a7011bc18cc046f04b5011bc2aa417ad014784ff8051e0dce014783758051e0dde014781578051e028e0237845782782045306050114c0bbc0453032d0114c311c0453065302fb4072e053201cb84e18072e138a01cb83df8072e010a01cb82b38072e0efa01cb82578072e0e0e01cb814f8072e0b0201cb823b8072e0aee01cb814d8072e095201cb83028072e0c3a01cb830d8072e0bba01cb82ed8072e0d3601cb86348072e0d5201cb84b68072e095601cb81538072e00da01cb80a38072e167201cb81a18072e0f0a01cb83078072e189601cb835381f7a028f09ff00a3c1b9c028f06eb00a3c1bbc028f0a7500a3c270c028f09e300a3c1814028f081700a3c1bc4028f06ed00a3c1784028f05db00a3c10ac028f031100a3c0c1c028f031d00a3c12d4028f073100a3c17dc028f075700a3c2874028f026d00a3c24f4028f065300a3c08dc0965013b8346804ee0ace013b82c0804ee08ee013b82bb804ee094e013b8302804ee1386013b84e2804ee05c6013b8148804ee1862013b83bc804ee0856013b8188804ee0d52013b833b804ee096a013b8255804ee086a013b8036804ee04da013b857f804ee039e01148042c270c010b069b0042c1df4010b00c30042c02d4010b04ad0042c123c010b037d0042c0ffc010b02910042c0ed416610007827b8001e18f2000784e18001e138a000783df8001e0d360007822c8001e0efa0007814c8001e053e00078003802160d1a00858042804ee084a013b8056804ee0186013b805a804ee095a013b8247804ee06fa013b8305804ee0522013b81da804ee0ef2013b8598804ee036a013b819581aea010b04f70042c31e4010b09c30042c2714010b07bf0042c001c010b068d0042c0a7c010b05810042c205c010b06f10042c1bb4010b06e90042c0a5c010b02950042c27e4010b069b0042c1164010b04570042c1df4010b0c690042c0a6c010b02990042c0214027704a9009dc27fc027704a7009dc12c402770477009dc1cd4027704af009dc278c027706e7009dc1b7c02770707009dc1bac027706ef009dc039c0277013b00a3c2d44028f068500a3c0c44028f04ab00a3c06d4028f0b3900a3c09fc028f018500a3c01b4028f07ff00a3c10e4175d013b853a804ee03c6013b810e804ee0eae013b8133804ee143a013b8077804ee11da013b8125804ee04b2013b858b804ee028e087a8073c051409450085827b8021618f2008584e180216138a008583df80216000e00858346802160ace0085814f802160b0200858634802160d360085830d8021608ae0085822c80216068a0085830e8021614360085839080216052a0085814d802160532008582058021601ce00858042804ee027601cb80a28072e097201cb85008072e097e01cb825d8072e08c601cb80928072e0dce01cb80f18072e0c0601cb833b8072e0d6601cb80da8072e0dd601cb821a8072e054e01cb81548072e0d0a01cb83778072e09ce01cb82758072e098601cb850e8072e096e01cb81338072e035201cb82608072e0c1e01cb81fd8072e071e01cb81a18072e055e06a480d4c172403530a5f00d4c096411e901458185805160bf2067e809dc205c027706f1009dc1bb4027706e9009dc1b94027709c3009dc1a6c0277061b009dc115c02770459009dc0d140277061d009dc286c02770721009dc1df402770073009dc04ec028b014500d4c241c035308d500d4c1114035304eb00d4c17040353068500d4c2fa4035301b500d4c11b4035307ff00d4c07ec035303f100d4c25d40e65) (ReplayFast.packedGroup 3 0x13b831d804ee0eda09568042c0a6c010b04f70042c31e4010b09c30042c2714010b07bf0042c001c010b00e70042c1814010b029f0042c1604010b08170042c1bc4010b06ed0042c1ba4010b05dd0042c176c010b069b0042c1164010b04570042c1df4010b0c690042c0a5c010b02950042c0a64010b04a90042c27fc010b04a70042c11dc010b07350042c12bc010b048b0042c278c010b06e70042c04a4010b06df0042c1c1c010b06eb0042c1cb4010b06ef0042c1b64010b0a750042c0214027702e9009dc196c027707ff009dc01ac0277013b00a3c1a14028f05a500a3c139c028f04b500a3c2834028f073100a3c1d5c028f0a1d00a3c051c039702af00e5c0d0c0397060f00e5c12cc0397))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13b83be804ee0c1e013b809d8072e0fca01cb85ed8072e189601cb83dc8072e028e01cb80808072e0dbe01cb83718072e0dce01cb83988072e0dd601cb83888072e011201cb83778072e11a601cb859f8072e041e01cb856881c92028f0a8f00a3c01ac0ffd013b82f8804ee0bde013b81bd804ee0746013b85e6804ee1086013b844b804ee1376) (ReplayFast.packedGroup 1 0x13b8174804ee0c0a013b840b804ee0de2013b8376804ee0c36013b84e1804ee08ae013b822c804ee068a013b830e804ee1436013b8533804ee0d36))))
def a2 : List (Nat × Nat) := [(3,0x7c032018209f048823c098041), (66,0x64030413e091047813008202e), (115,0x8083e419c0c104f824c122041), (157,0x10007f03e41c20ce06683201820bd05d02b01520a204e0260126091037010405e00e), (162,0x30416e0ae054027c126036), (163,0x174014409c04c024c082021), (212,0x2000fe07d03c81b80d005e02c00ec07002f), (276,0x3e41820b205882901280910260104060020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47900edc2ca4155901cb82108072e0c0a01cb83a78072e16620af08075c1bbc01d70a710075c1bac01d706e70075c280401d70c050075c2dec01d700a30483402460d1a0091805680246012200eb823e803ae08fe00eb8240803ae0fea00eb823c803ae08ea00eb80c2803ae0dbe00eb80758072e00e601cb83b98072e0a8e01cb85ad8072e029201cb83718072e175601cb83738072e0ff601cb837781baa0123068d0048c02b4012308170048c1bc4012309c30048c1a6c012305770048c072c012306e70048c1bac012307110048c1bbc012307250048c311401230a750048c2784012307070048c06140123006d0048c1d34012301490048c1fec01230bd70048c11040123009100edc253418ed00918373802460dd6009183778024614ea0091840780246015a009182b380246102e00918378802460dda009183db802460e62009180488076e11a601db80918076e0faa01db83648076e13ce01db859f8076e077207de80a4c04c40293007700a4c076c0293087d00a4c0524122101cb83468072e015a01cb84e18072e0d3601cb83718072e181a01cb85008072e180a01cb85068072e16b601cb82a38072e014601cb85d58072e120e01cb86318072e0f6201cb82228072e17d201cb820f8072e0fbe01cb863b8133a011300850044c13dc01130c790044c270c011309c50044c1efc0113007f0044c1a34011300ad0044c159c0113029b0044c001c011300e70044c18140113029f0044c1604011308170044c1bc4011306ed0044c31a40113069b0044c186c011304570044c1164011303450044c187401130a1b0044c1c8401130a670044c1df4011302950044c0a640113040b0044c08a40113008900e5c1a140397037b00e5c139c03970aeb00e5c13ac0397077900e5c10240397036100e5c0d8c0397098700e5c21a4039702af00e5c10d40397010900e5c0d0c039707b700e5c183c039701cb014bc08dc052f085d014bc10fc052f07f9014bc1104052f0247014bc2a3c052f07ff014bc1504052f0297017fc1b9c05ff0a03017fc1b8c05ff0c73017fc280405ff0b65050640a5e102e0297837880a5e0dd60297838880a5e0dde0297800780a5e0ff60297846480a5e00ee0297804e8241a048f06e90123c1b94048f06df0123c1ccc048f06e30123c1cdc048f0bbf0398408a60d1a02298056808a60ace0229840b808a60de202298376808a60dd2022982f0808a60bb6022984e1808a60efa02298171808a6064a022984a3808a60212022981148091e0202024783dc8091e028e024782a38091e0dbe024783718091e0e6e024783738091e00e6024783758091e0e22024784d28091e0dde024783928091e0146024786228091e14ea024784838091e0e0e074c8044c270c011304570044c1164011303450044c186c011308810044c039c011306050044c1a6c0113061d0044c286c011307210044c0a5c0113042b0044c0c440113030b0044c0c1c011302470044c13ac01130089042b40a5e0c360297844080a5e0c0a0297830e80a5e0efa0297859c80a5e0686029783c280a5e0be20297855d80a5e14f6029781f180a5e06fa07de8123c270c048f04570123c1164048f03450123c186c048f08810123c039c048f06050123c1a6c048f061d0123c286c048f07210123c10ac048f03110123c0c2c048f03070123c13ac048f00890123c29ec048f08950123c0e5c12ad0089834680226015a008982b3802260b020089840b802260de200898376802260c36008984e18022608ae0089822c80226068a0089830e8022614360089853380226138a008983be802260be600898329802260d260089809d802260396008981be802260ef20089820480226046e0089811d80226151e008982bb80226022a0089809180226120e0089846980226180a00898039802260e62008980448124204770567011dc1ba4047706e5011dc1b7c04770733011dc1b8c04770547011dc2e8c0e6102378056808de102e02378378808de0dda023783dc808de028e023782a3808de0dbe023785d2808de0e6206e2809dc0a4418e9007f8042801fe0536007f827b801fe18f2007f84e1801fe138a007f83df801fe000e007f8073801fe0c0a007f814f801fe0b02007f8634801fe0d36007f830d801fe08ae007f822c801fe068a007f830e801fe1436007f8390801fe14ce007f82ee801fe0bb6007f83be801fe052a007f814c801fe0816007f8174801fe0cb6007f809d801fe1102007f80e6801fe03a2007f821f801fe073a007f8316801fe0882007f803f808de085602378188808de061602378183808de09d6023784ab808de07c2023780e5808de0ca60894803fc039c00ff0605003fc205c00ff06f1003fc1bb400ff06e9003fc187400ff061b003fc1df400ff0b39003fc2ffc00ff0343003fc1e1400ff07e5003fc17c400ff0609003fc183c00ff0c4b003fc24bc00ff0abb003fc040400ff0147003fc112c00ff06df003fc1b8c00ff0737003fc1b9c00ff0731003fc1bac00ff0711003fc1bbc00ff0725003fc311400ff0a75003fc2cfc00ff07fb003fc1c1c00ff074d003fc309c00ff0131003fc01fc134101d183028074610ae01d18449807460be201d185fc80d0a039b03a300e6c0df4126d013b827b804ee18f2013b84e1804ee138a013b83df804ee0bba013b814f804ee0bb6013b832d804ee05d2013b8042804ee0536013b8003804ee01ce013b8302804ee0b02013b8634804ee0d36013b830d804ee08ae013b822c804ee068a013b830e804ee1436013b8390804ee14ce013b83be804ee052a013b814c804ee0816013b8342804ee06f6013b82d2804ee09ce013b8275804ee027601cd81a180736085601cd815780736115e01cd81c78073606be01cd80e5807360746085c80e5c205c039706f100e5c1bb4039709c300e5c1f9403970bdb00e5c312c039707b900e5c051c039706df00e5c1b8c039706e700e5c1cc4039706eb00e5c1c440397008900e5c1bbc0397072500e5c234c03970b3f00e5c083c15a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f814f801fe0816007f84e1801fe138a007f83df801fe0bb6007f82ee801fe0b02007f8003801fe0c0a007f8042801fe00fe00898044802460d520091833b8024612da0091821a80246080a009181538024605460091815480246012201cb83f18072e0616067e8048c1a34012300ad0048c159c012300e70048c1814012309c30048c1a6c0123061b0048c115c012304590048c0d140123061d0048c286c012307210048c1df40123009100e5c30c40397042b00e5c0c440397030700e5c13ac03970c7500e5c17cc0397041900e5c03ac03970a7500e5c27840397080f00e5c279c0397026d00e5c072c03b7062900edc252c03b70b5900edc22fc03b70b3f00edc311c03b7006d00edc11f403b7) (ReplayFast.packedGroup 2 0x22982af808a6015a02298039808a60ede0229808f821f203b7084b00edc223c03b703bf04544072e113201cb844e8072e0c8a07428048c2fac01230c110048c022401230adf02964022617d60089860882d52010b08ab0042c185c1109007f827b801fe18f2007f8634801fe052a007f814d801fe0532))))
def a3 : List (Nat × Nat) := [(63,0x32018209f048823c098041), (66,0xf80700364190098), (68,0x39f83f81e00ce05701bc0c802f), (72,0x38a83f81e00ce05701bc0c802f), (117,0x6ae0e282d815c0a8037013007c03001780a404800e), (157,0x6683041740ae056829012208a), (164,0x6702c014009e04901800bc052008), (229,0x6e03681a00ce066831011808a), (230,0x2000f9078836019a0b805802a4144091), (232,0x2000f907403601820b005702a4140041), (237,0x1fe0fc07d03e01ec0ed07003781800be), (276,0x180080034010407c03b01b80bc052008), (283,0x1740ac0510270130093037010407c02f014808401c00c), (285,0xcbc5d105d02b010004101780a404000c), (291,0x32f17441740b605702b00d003801800bc05200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d01cfc1b8c073f01e901cfc1b9c073f07a301cfc1bac073f0759037740bf6073e0b6c817dc029c05f70547017dc1e6405f700a5047d4079e05f601e785078079e05fa01e780f380ed60b7a03b582dc80ed60a4603b5828e80ed60a3203b5813180ed6043a03b5848680ed6049e03b5812c80ed6151a03b5857980ed60a2a03b5821f82db205fb042d017ec2abc05fb0a5b017ec29cc05fb06f5017ec1b9c05fb0263017ec304c05fb06e3017ec280405fb021d017ec243405fb0259017ec2bcc05fb043f017ec077c05fb0b6d050540bee03de02fb80f280bee141a02fb855780bee0dc602fb837880bee0dce02fb837680bee0dd602fb837480bee0dde02fb837280bee0e6e02fb839a80bee14b602fb85fb80bee0dea02fb813180bee043a02fb848680bee04b202fb857980bee087e02fb80ef80bee16da09fa80fac16ac03eb079d00fac0bec03eb02fd00fac0ed403eb012b00fac04b403eb01ef00fac058c03eb01e500fac056403eb04ff00fac147c03eb051b00fac141c03eb049b00fac143403eb052700fac1c3403eb070900fac1c3c03eb0a3900fac1cec03eb01b900fac012403eb099b00fac2c4c03eb01f501dcc1cf40773096b01dcc00b411c503b5838680ed6141e03b5829080ed603ce0a5a817ec299c05fb0ad7017ec1d6405fb01e5053840bee0e1a02fb829580bee0a5e02fb829280bee03d202fb838c82b5a052303830148c0e6410b9028f856980a3e05f60ab28146c1764051b064f0146c20e4051b08370146c20b4051b02fd055940a2e0c2a028b83e080a2e0c4608a28141c0b04050705e70141c1804050709790141c0a34050707970141c0a2c0507028f0141c0a0c052307490148c25fc052309730148c1e1c0523062f06324092e071e024b81488092e1146024b82f9820f2040b02c10102c1df4040b03810102c2f8c040b08af0102c0e140d7d002783718009e0dbe0027801380816004a020585428081613fe0205856282cf20383006f00e0c00241185016b8171805ae06ea016b815982a9a0223060f0088c1dc4022306530088c18140223095d0088c228c022308890088c22ec022306250088c189c0c41006d82bb801b600da01148079c1c0c01e7016b037f400ce0ace0033812b800ce049e00338125800ce04a2003380fa800ce01e600338058800ce0f42003384fa800ce153e0033854e800ce15360033840b800ce0f0600338135800ce08a6003382bc800ce1562003384de800ce181200338088800ce08ae0033860a800ce076a003381df800ce07720033836f800ce0dd200338371800ce0dca00338373800ce0dc200338399800ce0e5e00338305800ce0db6003380e0800ce11ba003381dd800ce08860033854b800ce00ee00338483800ce0cce0033847f800ce10fa0033801980816083e0205820c808160e3a02058171820ea0383043100e0c105c0383045900e0c115c0383041d00e0c096c0383025700e0c1e8403830a4900e0c205c0383078300e0c09ac0383043f00e0c077c038301d900e0c07840383020500e0c1c3403830aaf00e0c18140383023300e0c22440383043700e0c0704078b015d01e2c2a0c078b040101e2c298c078b086901e2c208c078b038701e2c1c44078b0a1101e2c284c078b09c501e2c2bbc078b0adb01e2c018415b103bf83d080efe04ae03bf813580efe153e03bf805880efe03ea03bf860480efe086203bf812880efe01e603bf84de80efe082e03bf83c180efe08a603bf855880efe08b203bf822b80efe0ace03bf82bc80efe022203bf812d80efe149203bf84fa80efe153a03bf854d80efe102e03bf839680efe0db203bf838d80efe077603bf821f80efe03be03bf80ec80efe040a03bf838680efe155e03bf830280efe046603bf844880efe086e03bf80e080efe150603bf820080efe115e03bf843480efe104603bf83e180efe071203bf859e80efe00c2079481ddc095c0777024f01ddc092c07770a9f01ddc1e84077708dd01ddc2a5c0777007701ddc30040777090701ddc247c0777087d01ddc14dc0f1103b9822c80ee608ae03b983d080ee604ae03b9854f80ee603ea03b9860480ee604b603b9812580ee6071a03b9854180ee6077203bb846e80eee0ed203bb854b80eee189a03bb803b80eee0286087c81dcc1e8407730a4901dcc2a7c077301df01dcc0764077301e101dcc1c3407730a1501dcc18140773040101dcc1a6417c103b5812b80ed6049a03b5805880ed60af203b580f680ed6180603b585ba80ed6011603b580ec82aba072f045901cbc115c072f012701cbc1e941899038d822c80e3608ae038d80ca80e3603220c4c81b1c0f1406c70bfd044940aae0c4202ab852980aae05560363844a80d8e1162036382f480d8e154a02f281b0c258c06c303cf052340d160b92034582bc80d16045a0345811e80d1616ce0345847a80d160ece034584f780d160b5e034582dd80d160b520aae80d0c231c0343053904644067e033e01a180d0828da065705fb0195c179c0bed031d82fd80c760bfa04f48188c13ec062300ad027c40c2e0a12030b838681c2a05ff0817017fc1e0c05ff06fd017fc1be405ff0313017fc0bfc0617038d0185c1afc061707d90185c0f24109502ff840b80bfe0f0602ff837e80bfe0df202ff818980bfe145e02ff841380bfe116e02ff832a80bfe0c6202ff83ec80bfe01ee02ff842580bfe0c8202ff81e3818b205c3038f041340abe089202af82e480abe117a06f2806fc0e4c01bf03bb007b403760dfa00dd837c80376062600dd84e1803760bf200dd83048037607e6033c804ac2afc012b009504d3403660df600d9837e8036601ba00d9806f8036601b202af837b80abe009a02af804e80abe10120bb4807bc1bf401ef06f9007bc0c4c109900db837d8036e0dee00db807b8036e0dfa00db80478036e01b60c5e8154c0b840553097f05d340a9e076e09788151c068413e5029f828080a7e04ee05028035c01ac18b10297803980a5e16b6029780518318a052b0c6d014ac08040e49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b5004bc15ec012f0547004bc15bc012f033b004bc3074012f00b5004bc0a1c012f0a6f004bc26ac012f009701dcc046c077308fb01dcc0454077305bd01dcc099c07730b55056b40a1e0bea028782f680a1e050e085281dac105c076b005b019d407a6156e01e98378807a60dda01e98374807a60b5601e983ce807a60dc601e9839b807a60e6a01e98373807a60dd601e98539807a60dde01e98095807a602c601e980ac807a60eb201e98526807a613e201e98533807a60e0e01e985aa807a60e2e01e9810e807a60f4601e9855e807a603d203b5827e80ed60a0a03b5853c80ed6009203b584cc8198a073f0ab701cfc1bc4073f06ed01cfc1ba4073f06e501cfc27ec073f0a0b01cfc145c073f) (ReplayFast.packedGroup 2 0x4d82f680136076a004d82bd801360a8e004d82b7801360892004d804b80136057a004d81608013614de004d82a0801361356004d802680ee60e7203b9829f80ee60a8a03b9839680ee60db203b9838d80ee6154203b9846480ee6118a03b980d380ee6006e0528804bc17b4012f))))
def a4 : List (Nat × Nat) := [(19,0x18d02000e106082f01700a202780b002200f), (25,0x35885fc0fe07d038810405e029), (38,0x38a97402000fe07a83c01920c506082f016c0b0051024812208e03c81c00da06602e00f805a02900f807401800a), (53,0x60016008203e0180074032008), (54,0xa002000c204101f00e006001d), (74,0x7803801800b405402000c8058022005), (108,0xaa81c408c81ec06002f0100074032011), (109,0x2aa071023c02f015808003e004), (110,0x1c407f83841820a0), (111,0x7102000ff07d038419e0af), (121,0xe283000a200f), (123,0x38810007f83e81dc0de), (136,0x10007e83e41d80e806a0324182092), (181,0xcf064830415a0a204f824812208e), (207,0x6b103c81680b2019), (208,0x4600b00380100064028007), (224,0x880140082030014806402200c), (243,0x38a0fe06603241820b605702b014809103d01e40e807103681980c803e), (244,0x38117e41fc0f2078035c18a0b605702b013c09c03d01e40e006d033012008a03e), (250,0xe2a0fe07c03c81e00cc06282d815c0ac04f02700f407803681980ac04802280f807400a), (258,0x8003f41c20de0648304124091), (293,0x10007e83b01c20cd05e02c015a091), (321,0xf807603841980c506082f01600ad0548288124091), (323,0x1ea0d80648280132091), (325,0x10007e83b01c80cc0640314178084), (326,0xfb06e03301780ac055825011a084), (327,0x4001f60dc06082f01760b80580274128091), (328,0x4001e20ec0738324160091), (330,0xd0e0ce03f81bc0c802f), (331,0x3e01d80dc06002f01680a401c008), (335,0x7e03c01c009c040818008201c), (337,0x4600f205501b808003e019), (339,0x3f419a0bc05682a412208c), (340,0x7402ec1700ad0548290124091), (341,0x2000f907b03c81bc0da06a02e016e0ae0540264124036), (343,0x1dac2000fa07602ec0f2075), (368,0x2000fd07d03b01c20cd), (381,0x6e01f00f006e02f01680a805200c), (382,0x1ce0c906082a4148091), (383,0x1ac438810007f83f41f40e1), (389,0xe820f807902780f001e), (392,0x5702a013c09c02080c403c01c), (398,0x1720b704f00a003c018), (405,0x3d01780b705902b4152094), (418,0x6b10a082000fa07902e0160082038), (432,0x7f83f41f60f907903c416e0a2), (433,0x8003e41d00d705f02e016e036), (454,0x65f0e281c40c2051), (459,0x197c38a065), (463,0xf006602b015007003681980c8028), (474,0x8003041780b8058008403e01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d700f1c1fb403c701f300f1c06fc03c7021d00f1c172403c7056500f1c23b403c7025900f1c096c03c707c900f1c2dfc0eb9012b8262804ae102e012b8378804ae0dda012b8398804ae0856012b80958078e05ae01e380508078e138e01e3807d8078e07e604d68095c10ac025704c50095c1bec025707010095c205c025706f10095c1bb4025707310095c1b8c025706df0095c186c025705e10095c17740257012b00f1c280403c705f900f1c26dc03c702c900f1c245403c702f500f1c106c03c70a0d00f1c04bc03c70c4f00f1c0fcc03c70401039f404be0d1a012f82a3804be0bb6012f82ef804be0ba6012f85a0804be0f5a012f8012804be016e012f8537804be00be012f82b6804be0012012f85de804be163a012f859d804be0812012f83068229a0257042b0095c1314025706fb0095c1c04025704230095c280c025706eb0095c1bbc025708170095c1bc4025706ed0095c1cc4025706e30095c1b7c025704590095c1734025705d30095c03ec025704d70095c0fcc02570c4f0095c271c02570b410095c109402570a850095c0b6c02570b3f0095c0494025704650095c180c025706950095c2d241301012580c7804960d1a012582a380496004a012582b080496140601258375804960dde0125853a804960c3e01258268804960e0e012582e6804960ba6012582e78049616c60125802f804960012012585e58049615f2012585e88049603c2012580ec804960126012582aa8049612c2012583ad82e1201cb02b5052840286139e0a008034c131400d306030034c1a5400d304050034c280c00d306eb0034c1bbc00d30a750034c203c00d306a90034c1fb400d302bf0034c1bec00d307050034c10ac00d308170034c1bc400d306ed0034c1cc400d306e30034c177400d305db0034c196c00d30b570034c1a3400d30a0d0034c15bc00d301e30034c019400d30c4f0034c0a7400d302d90034c0fec00d304030034c26c400d304d50034c2cfc00d304090034c02e41765006582158019613fe006580848019601f20a008030c0dec00c303930030c0a7400c3035701b74016e102e005b83788016e0dda005b83988016e0dc6005b836f8016e0b9a005b82e98016e0b9e005b85b18016e1002005b822c8016e0b96005b830c8016e082e005b80328016e00b600618030801a600d200a1805080396168200e5859d8039608ca00e58266803960bd600e584ac80396169206148071c280c01c706eb0071c1bbc01c70a750071c292401c708170071c1bc401c706ed0071c1cc401c706e30071c1b7c01c7008f0071c173401c705d30071c173c01c70b630071c116401c7061f0071c187401c706190071c239401c708d70071c027c01c704390071c164401c70c3f0071c135c01c70b4f0071c133401c701b70071c1bfc01c704cb0071c0fcc01c706c10071c038c01cb06730072c0dcc01cb09b30072c29bc01cb00370072c280401cb030d0072c1e7c01cb084d0072c18b401cb064d0072c0f3c01cb036d0072c0d2417cd00e3830f8038e0ba600e383608038e07e600e383718038e0dbe00e3830e8038e0c3600e382e68038e0b9600e3830c8038e0c2a00e381b88038e01c200e385378038e006e00e385008038e061a00e383cf8038e1596084c8070c186401c305cb0070c185401c303710070c187401c3061b0070c1aa401c30b9d0070c1a9401c303590070c30a401c3036d0070c18a401c3063d0070c2504104900a1840b802860de200a18376802860e6200a18371802860dbe00a182e6802860ba600a182e78028616c600a184008028608b200a182ed802860b9600a1830c8028600ca00a1802d8028600c200a1803480286168200a1859d8028608ca00a182668028613a200a1856381852013f08e5004fc235c013f0591004fc06e4169d008f822c8023e08ae008f80958023e024a0a728023c01cc008f00ad0023c1bf4008f07e30023c157c008f005b0023c15dc008f00f10023c115c008f05cf0023c1734008f05cb0023c174c008f00470047c027c011f08d50047c150c011f008f0050c1cb4014306d90050c0384014308d70050c028401c7003b0071c279401c707130071c038c0da100e18023803860abe00e1802d803860aee00e182e7803860b9a00e182e58038600aa00e180438038601aa00e1855a80386171a00e1801d81c4a014300470050c1164014304570050c18740143061b0050c173c014305cd0050c172c014306190050c2c0c014308d70050c1674014305910050c00ec01430a050050c1c4c01430c5d0050c04bc0e51009f80238027e0a92009f80398027e0b9e009f82e68027e0b96009f82e98027e013e00a1805080386014600e1807280386156a00e1846b8038601c2028d801d80a360a86028d804780a360e5a028d836c81c4a03eb008700fac028403eb0c0700fac1d34120d01e9822c807a608ae01e9830e807a60c3601e982e7807a60b9a01e982e5807a60c3201e98472807a611ce01e98024807a6008a01e9801d807a6007e01e98502807a60e2601e9809781ca203cf05e100f3c177403cf041b00f3c301403cf0a8b00f3c0c4c05ed016b8171805ae1442016b8377805ae0536016b8159805ae0cf2016b80b58079e186e01e784fe8079e0cae0a0e80b1c0e0410d1009781c18216a009b060f0026c1754009b08270026c228c009b05f50026c0a34009b06550026c184c009b05ab0026c285c009b079d0026c113c009b06530026c1124009b05e90026c17b4009b028b0026c10b4009b07710026c1024009b07cb0026c0f44009b03d30026c0f54009b028f0026c20e4009b077b0026c1744009b04070026c173c009b05d70026c18b4009b06210026c0c04009b043d0026c10cc009b042b0026c0c14009b03070026c0c0c009b02910026c07d4009b01e70026c316c009b02fd0026c0e7c009b01e90026c1b7c009b0a0d0026c2a3c009b0b3d0026c0134012f0163004bc161c012f0a0f004bc2e0c012f0759004bc06b4012f072b004bc0b04012f0381004bc0e1410d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28d840780a360c3e028d826880a360e0e028d840b80a360de2028d837680a360e62028d837180a360b9a028d82e980a360b9e028d85b180a360bc2028d82ed80a360c32028d822a80a3607f6028d820180a360802028d818d80a3609aa028d849f80a36167e028d83f680a360bee028d80f980a361616028d82e480a360aca028d810e80a360bce028d812c80a3604b6028d850680a360f92028d82be80a3616fe075c80f1c131403c706fb00f1c1c0403c70a0300f1c1bac03c706ef00f1c29d403c7080f00f1c187c03c704d100f1c1c1c03c705cd00f1c174c03c705cf00f1c2d8c03c7065900f1c271c03c7042900f1c183c03c7045500f1c100c03c703f300f1c100403c704d500f1c2cfc03c7) (ReplayFast.packedGroup 2 0xa460c3e029182e580a460c32029182e980a46164e029183cd80a46179a029181d28185204bb025d0148c0874052305650148c1724052301f30148c2c2c052302590148c096c052307c90148c2dfc0eb9028d826280a360c02028d837d80a360e02028d850180a360dd6028d837780a3614ea))))
def a5 : List (Nat × Nat) := [(35,0x174017409302080ec06e02f014807c03a00e), (38,0x4001fa0ec07203701980c506082ec1600ac052024411a06d), (45,0x17409302080e804201f), (48,0xff07703ac1c20cf066831815e091), (50,0x31a07141820ae054024c07e01f), (52,0x1c20ba04c824c12204902000fc07401f), (71,0x358197438a055), (75,0x4001e20ee0760324160091), (79,0xd5e11e04981fc0a803e010007c03400e), (80,0xc680be05782a4126036), (112,0x1dac2000ee07203841bc0cf06403141820ba04c824c0fc04e), (113,0x38a11e05d024c07c03a010007c03400e), (114,0x1c20cf06082bc13e093), (146,0x5d02a012607102780e806e030016807c032011), (149,0xe105d02bc14009302000fc07401f), (151,0x2e803841820b7054028012609002780b404c01f), (177,0x4001c20dc06c0324140091), (181,0x6ae0e2833c1820be056828813e091), (241,0x7082f81740b8058028012604001f00e806e01f), (243,0x31a03fc1760b805702a0126027), (244,0x35795f838a11e049817807c037010007c03a00e), (250,0x756381847c1c804f02280f807003001780a404c00e), (302,0x3ab1c0c1c807f03e81e40e205e02780f8078037), (326,0x80838417e0ba054824c0fe05e02000f8074037), (328,0x10007883b81c80cf06282c0152093)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40d00f1c280c03c706eb00f1c1bbc03c709e100f1c180403c70a7500f1c203c03c70b3b00f1c310403c7060d00f1c25c403c7045100f1c0cec03c7031500f1c206403c70805026b402fe035a00bf8024802fe153200bf80e4823a2004b06fb0012c1c04004b0a030012c1bac004b06ef0012c205c004b008f0012c06dc004b012b0012c2784004b018b0012c1314004b048d0012c174c004b06f10012c1bb4004b07310012c1b8c004b06df0012c1cb4004b06d90012c2d04004b00670012c0094017f01e3005fc1094017f02df005fc0b5c017f0a0d005fc27fc017f00f9005fc02fc03e7024500f9c1834167501e3837d8078e0e0201e382e98078e102e01e383788078e0dda01e383988078e0dc601e3836f8078e168201e380128078e140601e383758078e0dde01e380478078e036e01e380958078e13c201e380338078e00fa01e385a78078e031601e382628078e0c0201e3853a8078e101e01e382468078e0e5a01e3836c8078e0bc201e382ed8078e037601e380f98078e068201e3819d8078e085601e3805f8078e0bce01e382fb8078e037e01e385478078e035a01e380f48078e03920a9880dfc1a84037f03d903f4402fe0ba600bf836f802fe168200bf8506802fe053600bf805f806fe048a0a8e803ec1bec00fb0701003ec280c00fb06eb003ec1bbc00fb0817003ec023c00fb01b7003ec04ac00fb09e1003ec062c00fb04c5003ec180400fb0a75003ec203c00fb048d003ec174c00fb06f1003ec1bb400fb0731003ec1b8c00fb06df003ec1cb400fb06d9003ec115c00fb003f003ec06fc00fb0b41003ec019c00fb0025003ec078c00fb06d5003ec283400fb007d00fbc0b5c03ef01bb00fbc07cc0675007d805f801f6004a007d8033801f60316007d82e7801f60b9a007d82e5801f613fe007d807c801f603ee007d85e4801f61772007d85e3801f600fa0223829a81c4a03c706fb00f1c1c0403c705d300f1c205c03c706f100f1c1bb403c7073100f1c1b8c03c706df00f1c280c03c706eb00f1c1bbc03c70a7500f1c203c03c704c500f1c023c03c701b700f1c04ac03c709e100f1c062c03c701bf00f1c2d0403c7002500f1c019c03c7060100f1c123403c7072d00f1c1b6403c7045500f1c078c044701f30111c0d04044704250111c0b7c044702d70111c28340447029b0111c27fc04470a8f0111c03e4056901f3840b807ce0de201f38376807ce0e6201f38371807ce0dbe01f382e9807ce0c1601f38307807ce0c1a01f38506807ce09aa01f38547807ce017e01f380d9807ce002e0a3480f1c115403c7003f00f1c205c03c706fb00f1c280c03c7008f00f1c1bac03c706ef00f1c1c0403c701b700f1c131403c7042b00f1c0c5403c70a3f00f1c135c03c7024900f1c07cc03c702230476406fe007e01bf8300806fe0bba01bf82ed806fe0ba601bf8206806fe0cb601bf8174806fe14de01bf8031806fe0ac601bf80ce806fe037601bf852c806fe0aba01bf82a0806fe167601bf8620806fe0c1a01bf8350806fe08a201bf819d806fe086e01bf85d4820620377045500ddc09d40377033b00ddc183c103501b780db806ee03760b4e8095c205c025706f10095c1bb4025707310095c1b8c025704c50095c06fc025704d70095c0fcc025706d50095c28340257012b00f1c27fc03c700ab00f1c1bec03c7070500f1c0e4c03c7070100f1c00c403c700f900f1c180403c7048d00f1c174c03c706df00f1c1cb403c706d900f1c280c03c706eb00f1c1bbc03c705dd00f1c176c03c701e30159c0acc0603033b0180c183406030a8f0180c0ad406030b410180c196c060303770180c29bc0603085f0180c015c060304350180c07a40603005305af40ad6031e02b5802c80912056705d30159c0ba4056703170159c2d040567018f0159c0a6c05670a8f0159c01640489029b82e780a6e0bb6029b82e580a6e0bbe029b82c080a6e106e08a68122c005c048b01e90122c0144119501e3840b8078e0de201e383768078e0e6201e383718078e098a01e380df8078e09ae01e381f98078e0daa01e385068078e025601e384ff8078e015601e3837d8078e0e0201e380188078e01f201e383008078e091a01e382e98078e0dbe01e383968078e0db201e385018078e0dd601e383778078e03c6024586288091605d2024585478091616820245800b8091600b2024580c780916119602458028807a2037f06fb00dfc1c04037f081700dfc1bc4037f06ed00dfc1cc4037f012b00dfc27fc037f003100dfc03e4037f07e300dfc1314037f060100dfc1054037f0a0300dfc1bac037f06ef00dfc29d4037f080f00dfc1b8c037f06df00dfc187c037f04d100dfc1c1c037f05cd00dfc174c037f05cf00dfc2d8c037f045300dfc06fc048b08b30122c22e4048b01e30122c2834048b04250122c0ba4048b02eb0122c2d04048b0b3f0122c0914053703fb014dc1004053704d5014dc1fb40537057d012e409160df60245838080916031e024580df8091608a60245826280916140602458375809160dde0245853a80916102e02458378809160dda02458398809160dc60245836f809160c3e02458268809160e0e024582e980916067a02458628809160c1e024585478091609aa0245800b8091600b20245853f8232a025706fb0095c1f8c025704c50095c1804025707010095c1c1402570a030095c1bac025706ef0095c29d402570a490095c205c025706f10095c1bb4025707310095c1b8c025706df0095c187c025704d10095c1c1c0257008f0095c1234025705cd0095c174c025705cf0095c2d8c025704590095c115c0257061b0095c103c025706710095c0b5c0257012b0122c078c048b030f0122c135c048b01bf0122c0a34048b033b0122c17c4048b04290122c183c048b060d0122c1354048b0a8f0122c0a44048b0b3f0122c07cc048b025f0122c0974048b070d0122c2fcc048b06a90122c1c44048b0a6f0122c049c048b00570122c158c048b00370122c1504048b0c550122c09141255) (ReplayFast.packedGroup 3 0x6fb003ec116400fb0457003ec04a400fb012d04b040096098a0025830080096102e0025837d80096140600258047800960dd600258377800960e02002580db8009614ea0025840780096091a002582e9800960de200258376800960e6200258371800960dbe00258396800960db20025822b800960bba002582ed800960256002584f08009603160025803e80096169e00258012806ee0cb601bb8174806ee14de01bb80dd8078e00c601e382b18078e006e01e380f1807ce035a01f382a0807ce017e01f3854c807ce005601f380e2807ce13b608c480f1c174c03c7081700f1c1bc403c706ed00f1c1cc403c706e300f1c1b7c03c705dd00f1c176c03c7065b00f1c29bc03c704c500f1c0ba403c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x129801d804a6005e012980c5804a6102e01298047804a6036e01298262804a6149201298407804a608ae0129805f804a6126a012985a7804a603920129810b804a603aa0129809b804a611ce012980bb804a601f6012980ad804a6029a012980ac804a609ae012985db804a60e2a0129846f804a61036012981e7804a60eba0129841581c3200fb) (ReplayFast.packedGroup 1 0x129830f804a609a201298383804a6140601298375804a60dde0129853a804a60df601298380804a60f4a012983b0804a60b9a012982e9804a60b9e012985b1804a60e46))))
def a6 : List (Nat × Nat) := [(18,0xba054828012607102000e806e01f), (62,0x5d024c074005), (95,0x2000e206102f016c09e02000f807402c00e), (148,0x1b80ba04982000e20610268100074037010007c03a007), (219,0xd5e09302f815009e01f), (223,0x4041ea0e005e028013a093), (290,0x1abcafc1c504981780a003e01b80c005a02000f807402200e), (333,0x3041780ac0500274126090)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15840880056056e001580c680056100a0a6e8001c1314000706010001c1bec000707010001c01f4000708170001c1bc4000706ed0001c1cc4000706e30001c1b7c00070a030001c187c000705cd0001c172c000705d30001c0094000704170001c000c002b04cd000ac0b04002b02bb000ac0afc002b0b41000ac2754002b0a8f000ac29bc002b00150020c1024008300190020c005c00830a730020c1324008304930020c10b40083060b0020c179c008302df0020c20f4008308550020c25cc0e9d0015801b800560ac6001582a080056031e0015840b800560df60015850180056011e00158375800560dde001580db8005600fa00158246800560ba600158378800560dda00158398800560dc60015836f800560e5a0015836c8005614ea0015830f8005609a200158383800560026001580228005611d2001580058005600a6001580bc80056118e001584958005612c2001583d280056029e00158403800560ec2001582c5805da002705cf0009c1734002705cb0009c1c4c002708150009c248c0027004304774002e11d2000b802a802fa000700250001c105c000704c50001c1804000708170001c1bec00070a030001c023c000706eb0001c1bbc000707010001c06dc00070a750001c29240007080f0001c1bc4000706ed0001c1cc4000706e30001c1734000705d30001c173c00070b630001c187c0007018b0001c000c0017000b0009c131c002709610009c053c00270013000ac1154002b0269000ac09ec002b0275000ac135c002b070d000ac206c002b03a7000ac2b0c002b0653000ac183c002b095d000ac0f04002b09eb000ac10d4002b062d000ac2834002b03cf000ac07bc002b00150020c221c008304370020c1994008301d304784004e082e0013840b8004e0df6001385018004e011e001383758004e0dde001383808004e036e001380208004e0362001380228004e0026012b849a804ae038e00bf8466802fe0aaa09088020c187c008304d10020c1c1c00830a030020c1bac008306ef0020c29d4008306fb0020c1c04008307a50020c1d840083014f0020c062c008304170020c205c0083008f0020c06dc008304c50020c1bc4008306ed0020c1cc4008306e30020c1b7c008305d30020c2cec008308110020c1834008302b70020c004400830a6f0020c0104017f0905005fc19a4017f019d005fc06ac169d0041801b801060df600418380801060056004180c580106102e0041850180106011e00418375801060dde004180db80106098a0041853a80106101e004180e4801060386004180ea8010611ce00418474801061612004180bb8010608560041807d801060096004182128010609ae004185a780106067e004182c98010607da004183bf81fb2001700030005c0094001704170005c205c001706fb0005c280c0017008f0005c1bac001706ef0005c1c04001701b70005c13140017048d0005c174c001706f10005c1bb4001707310005c1b8c001706df0005c1cb4001706d90005c1734001705cf0005c2d8c001704590005c172c001706190005c10b4001706150005c032c001700410005c2cec001708110005c0adc00170a6f0005c002c017f01a5005fc24cc017f01c504d6401060056004180c580106036e0041822b80106008a0041809480106169e004180d680106017e004183bb801060082012b80e4807a20253003f0094c066c025308e90094c0724120900cb83008032e140600cb83758032e0dde00cb853a8032e149200cb84078032e0b9a00cb82e98032e0b9e00cb85b18032e0df600cb822c8032e0c3e00cb822a8032e04d200cb813d8032e04ea00cb826b8032e0e1a00cb840d8032e0c1e00cb83298032e0fa200cb81e78032e0c5a00cb81e08032e073a08968001c0094000704c50001c1804000706fb0001c1c040007007d0001c280c000706eb0001c1bbc00070a750001c29240007080f0001c1234000705d30001c205c000706f10001c1bb4000707310001c1b8c000706df0001c1cb4000706d90001c023c000705cd0001c173c00070b630001c11640007061f0001c172c000706190001c1c4c000701290001c10b4000706150001c04ac000700030065c1154019702690065c09ec019702750065c135c0197070d0065c206c0197060f0065c194c019707d10065c0f3c0197062d0065c0f040197039d044b4000e02660003801d8000e005e000380c58000e082e000380db8000e017e000385a78000e0336000384828000e038a000380e48000e132a000385b88000e11ce000380658000e1026000380018264a025706fb0095c1c040257018b0095c105c025708170095c280c0257008f0095c1bac025706ef0095c06dc025704c50095c1bc4025706ed0095c1cc4025706e30095c1b7c025705d30095c2cec025708110095c0adc025709cb0095c000c02570a6f0095c1354025701a50095c09d402570c3b0095c0714135901298246804a60ba60129840b804a60de201298376804a60e6201298371804a60dbe01298396804a60db2012982e5804a60b9a0129803e804a60b9e01298389804a600760129837d804a60e0201298017804a603160129821d804a6004a0129820b804a6098a01298300804a6140601298047804a60dd601298377804a6036e0129853a804a614920129822b804a6098e012984b0804a60ce601298094804ae1676012b8408804ae0c1a012b815b804ae0572012b8537804ae102a012b859b804ae086a012b80d3804ae033a012b8386804ae169e012b81d3804ae0356012b80a5804ae12ba012b826a804ae0f5e012b813a804ae03d6012b8204804ae1532012b80e9823c2025306fb0094c131c025306730094c25840253043b0094c131402530a030094c1bac025306ef0094c29d402530a490094c203c025305cd0094c174c025305cf0094c2d8c0253061f0094c1874025306190094c104c025308790094c04a4025702690095c09ec025702750095c135c0257070d0095c206c02570ac30095c0f040257082b0095c0f3c0c59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x398376800e60e6200398371800e60dbe0039821d800e6089a003984c2800e614de00398031800e6004a003980d3800e6120a00398117800e60392003980e2800e6038e003982b8800e6000600398500800e6098a0039803e800e614ea00398407800e6091a00398396800e60db20039822b800e60bc2003982e7800e60b9a003982ed800e60b960039849d800e60d020039843d800e60aae003982ae800e60892003982e4800e600720041801a80106125a0041840d80106169e004183898010612c200418307801060096004180158010606560041847280106135200418215801061676004184b880a6a004b017f0012c061414e50003840b8000e0df6000385018000e011e000383758000e0dde000383808000e036e000382628000e0e0a0003853a8000e101e000383788000e0dda000383988000e0dc60003836f8000e09a2000382e68000e0ba6000382e78000e16c60003822c8000e0c3e0003800180096167e00258175800960e96002581488009608aa002582018009607f2002585a18009607fe002583aa8009613c2002583f6800960d460025807d80096043a0025801280106130a0041853780106100a004185828010602d208ec8012c0874004b05650012c1724004b00fb0012c2784004b04550012c1804004b06df0012c1784004b05db0012c105c004b032f0012c17dc004b05e70012c2834004b057d0012c0054004b01b30012c1dd4004b0b150012c08d41019001582e9800561676) (ReplayFast.packedGroup 1 0x39840b800e60df600398501800e6011e00398375800e60dde00398380800e6036e003982e9800e60de2))))
def a7 : List (Nat × Nat) := [(1,0x2e815209302000e806e01f), (5,0x5e02e008003e01d00d005801c00c), (9,0x2bf024c0a003701000640280110070030014004), (10,0x17401820a104981fc0f206102780dc03e01c), (18,0xd6065d0e281840a204f), (28,0x2e81520a004982000f2076030810007401f), (95,0x23805c010007403400c), (101,0xcd06082e815209304081c40c203a), (148,0x2000c205e02b8140092037010007c03400e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1270017c29d4005f06b10017c2f5c005f07010017c05fc005f09ff0017c1d34005f008f0017c06dc005f080f0017c1b8c005f05db0017c1fb4005f00390017c075c005f03f30017c0fa4005f09e10017c1354005f06a30017c00bc0317041700c5c0cbc03170b9500c5c0cac03170a7300c5c283403170b8100c5c02ac159d012b8300804ae00ce012b81f8804ae07fe00388059c1314016706fb0059c1c1401670a030059c1bac016706ef0059c1734016705d30059c173c01670b630059c1164016700b30095c2cfc025700670095c100c025703270095c00bc13c100b3840b802ce0de200b38376802ce0e6200b38001802ce140200b38262802ce061a00b3826b802ce085600b38501802ce0dd600b38377802ce14ea00b3837d802ce0e0200b38093802ce0b9a00b382e9802ce0b9e00b385b1802ce0c3e00b38268802ce0e0e00b380bf802ce13fe00b383a6802ce0c0200b38246802ce0dc600b3836f802ce0e5a00b3836c802ce00fa00b38015802ce011e00b380db802ce101e00b3822c802ce0bc200b382ed802ce0b9600b3830c802ce026600b38095802ce092600b38305802ce0bce00b3816f802ce065600b380c2802ce030e00b385eb802ce164200b380598062e1682018b85498062e0c2a018b86308062e18ae018b820d8062e0fda018b849f8062e0432018b85608062e11da018b841d8062e049e018b820f8238a030f0a0100c3c1074030f06e300c3c0b1c030f0a1900c3c18d413d10185852480616101e0185812f8061604c60185840d806160ca6070c8095c1bec025707010095c04cc025708170095c1bc4025706ed0095c1cc4025700030095c2804025704c50095c0c34025704d70095c10ac02570a030095c1bac025706ef0095c29d4025701270095c1734025705d30095c173c02570b630095c187c025704d10095c1c1c0257017f0095c27fc0257074d0095c1234025706e30095c1b7c0257072d0095c1b640257007d0095c00ac0257008f0095c06dc025707050095c29240257080f0095c1164025705cb0095c02ac0257014f0095c206c025701810095c00c4025702630095c13340257070d0095c20c4025706a90095c04ac030b0a8f00c2c29bc030b041700c2c0b04030b0b4100c2c005c030b0bc700c2c232c030b071300c2c0144030b0035047340606015601818590806060eb60181851e8060611b20181858780606041e08d280bfc280402ff030900504053e04be014f82118053e01fa014f805582b8a026701870099c060412c10127837d8049e08b20127822b8049e024e013383d282582025706e30095c1004025706d50095c2834025705d30095c1b7c025706a90095c29bc025706010095c1784025705cf0095c1734025705db0095c172c0257060f0095c20c4025706530095c0cf40257033b0095c2a3c025705f70095c10ac025703090095c1094025702e90095c0b34025700570095c27fc02570b410095c25740257018f0095c005c02570bc70095c10d402570bb103894019e0c3e006782e98019e0e960067817580a420073061b001cc1784007305dd001cc1ac40073073f017a400be102e002f8378800be0dda002f8398800be0006002f8500800be098a002f8300800be0df6002f8382800be1406002f8375800be0dde002f853a800be101e002f822c800be005e0039822a800e600620039826b800e6061a00398096800e60d5e003983f6800e60c1e0039813881352006304550018c29d400630a490018c187c006305cb0018c1864006305d30018c0994006302690018c1c3400630b3f0018c0bac006303a30593400be00ce002f840b800be0df6002f8501800be0e02002f8012800be0de2002f8376800be0e62002f8001800be1402002f8262800be0c02002f820e800be091a002f82e9800be0dc6002f836f800be0e5a002f836c800be00fa002f8015800be0e0a002f8375800be0dde002f853a800be1492002f8047800be0b9a002f82e7800be16c6002f822c800be0072002f8386800be0062002f8096800be09ae002f8095800be0856002f807e800be139e09fe8015c173c005705cd0015c172c0057002b0017c00bc0e25012d8500804b6061a0ae68095c06dc025705cb0095c1864025700430095c23b40257098f0095c1114025702010095c2cfc025709ff0095c1e6c1475004381248010e04aa004385148010e11ce004384828010e0cd2004382c78010e0b360b4e8018c019c006308170018c1bc4006306ed0018c1cc4006300030018c2804006304c50018c1804006306fb0018c1c0400630a030018c1bac006306ef0018c29d4006305310018c1784006305dd0018c112c006309e90018c0bd4006302c70018c0b0c0063042b0018c0c34006309ff0018c135c006300310021c169c00850067840b8019e0de2006783768019e0e62006783718019e0dbe006782ee8019e0bb6006782e98019e00c600678033804ae08ca012b832d82d02008708170021c1bec00870a030021c00940087008f0021c1bac008706ef0021c06dc00870a750021c1bc4008706ed0021c1cc4008706e30021c1b7c0087061f0021c1344008707070021c1734008705d30021c173c00870b630021c0104008704350021c1634008706770021c2d3c00870a6f0021c0694008709610021c1e94008701ab0021c19ec0087014b0021c2f5c008701d50021c16d402ed00418482801060d7a004180e48010604aa004184738010611d6004182cb801060b460b4e801cc205c007306fb001cc280c00730701001cc00940073043b001cc1bc4007306ed001cc1cc400730003001cc2804007304c5001cc18040073008f001cc1bac007306ef001cc06dc00730a75001cc14c4007306e3001cc1b7c007305e1001cc1774007305d3001cc113400730985001cc29bc00730063001cc069c00730905001cc072400730255001cc00e40083044b0020c27a4008302f50020c0b0c0083042b0020c0c34008309ff0020c135c008300310020c169c00830a290020c23ac0083021b0020c168c169d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f8398800be1402002f8059800be0256002f859f800be0266002f8300800be0bc2002f82ee800be05ea002f80bf800be13fe002f8246800be0dc6002f836f800be0e5a002f836c800be00fa002f8015800be011e002f80db800be024e002f853a800be101e002f80178062e089a018b80968062e0796018b840c8062e09ae018b84f58062e029e0a0c8017c1154005f0a030017c1bac005f06ef0017c1bec005f04590017c1734005f05d30017c173c005f0b630017c1c14005f04c50017c000c005f08170017c1bc4005f06ed0017c1cc4005f0a010017c02cc005f012b0017c2cfc005f05e10017c1774005f06010017c0bdc005f041b0017c0bd4005f044b0017c187c005f04d10017c1c1c005f) (ReplayFast.packedGroup 2 0x7ec03f40317061f00c5c1c1c0317074d00c5c18040317080f00c5c1784031705db00c5c053c0317018100c5c206c0317018500c5c183c031705f700c5c0b2c067d002f837d800be0e02002f8501800be0dd6002f8377800be08b2002f82e6800be0ba6002f82e7800be16c6002f8382800be098a002f8001800be102e002f8378800be0dda))))
def a8 : List (Nat × Nat) := [(21,0xafc093027807c01e004), (23,0x4041740a9049810007401f), (24,0x6af06783141820a904982040fe061), (28,0x3f81f00be05c02dc126036), (32,0x1abc12608003f81dc0dc06102f01600a805001f008003e00e), (33,0x6af0bf824c10007f03081780a805001f008003e00e), (51,0x8003c41c80cf0628304152093), (89,0x2fc1740a9049810007401f), (126,0x70308003f81c80c105f02a414e09303f81c80e206402f014009e04001780b403e00e), (147,0x5d024c0ca03a), (149,0x1e20e406783141820be05b82a4126036), (150,0x18d01fe0f906082e0126036), (153,0x174093038814409e03a), (167,0xe060fe07201fc0fa07103201780a004f01780b403e00e), (191,0xc680c105782a4126036), (192,0x1d58e060e404001fc0e407103701900bc05001f00bc05a00e), (194,0xe060f504982040fe071), (195,0x31a039c1700b005682a4126036)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61f0052c1d2c014b05470052c1234014b08170052c1bc4014b06ed0052c1cc4014b06e30052c1b7c014b072d0052c1b64014b007d0052c1c04014b002b0052c280c014b008f0052c1bac014b06ef0052c06dc014b04c50052c049c014b0a750052c1344014b07070052c115c014b043d0052c01ec014b09510052c18b4014b00ab0052c27fc014b00650052c1d34014b0b010052c028c014b00a50059c035c0167017b0059c2df4016709a50059c10fc016705af0059c16c4016709610059c21bc016700d10059c05dc0167015b0059c110c0167054b060b402ae05b600ab83c882722011b00030046c1a34011b05470046c1314011b06fb0046c1c04011b07050046c049c011b007d0046c280c011b06eb0046c1bbc011b0a750046c203c011b048d0046c174c011b08170046c1bc4011b06ed0046c1cc4011b06e30046c1b7c011b072d0046c1b64011b061f0046c1344011b07070046c1734011b05cf0046c2d8c011b00b90046c04cc011b07610046c02ac011b019b0046c02340167043d0059c27040167002f0059c18b40167020d0059c112c016702210059c2ddc016704d70059c206c016706c10059c0f3c1115008d82b0802360c3e008d8383802360ec2008d805c802360b9e008d82e6802360b96008d83ad80236147a008d8046802ce11c200b38059806760852019d82bd80676040e019d803c80676067a019d8408806760e26019d820b8293a005f00b90017c151c005f007b0017c00bc1381008d82b0802360c3e008d8383802360ec2008d805c802360a8e008d82e7802360b9a008d82e5802360eb6008d851e80236164a008d805980236011a019d803c81c4a033706fb00cdc1c040337000300cdc02ac033707e300cdc1a340337056100cdc03f40337061f00cdc13440337070700cdc049c03370a0300cdc1bac033706ef00cdc29d40337076100cdc04cc033700b900cdc151c0337048d00cdc174c0337081700cdc1bc4033706ed00cdc1cc4033706e300cdc1b7c0337072d00cdc1b640337007d00cdc00ac033704c500cdc1c14033705cd00cdc173c03370b6300cdc1c8c03370a4900cdc10fc033701e100cdc0764033701df00cdc131c0337096100cdc2f5c0337075b00cdc28f40337070d00cdc06340337044b00cdc0f04033704d700cdc03ec0337018f00cdc133403370c5100cdc25f4033706ab00cdc2a3c033704d500cdc06140337057b00cdc08cc1545018f81348063e131e018f812b82362031b062900c6c0d1c031b068d00c6c02e4031b044700c6c187c031b070700c6c103c031b05d300c6c1f34031b0c5300c6c22ec031b06c100c6c19c4031b065300c6c1eac031b09ff00c6c0194185d00fd830f803f609a200fd8383803f6024e00fd8501803f60dd600fd8377803f614ea00fd83b0803f6026600fd8346803f6017200fd82e6803f60ba600fd82e7803f616c600fd8391803f6149200fd820d803f612a200fd831f803f60c5200fd838a803f6016600fd80f0803f603be00fd8263803f612c200fd8386803f618a600fd845d803f613c200fd8224803f60ca600fd826a803f60afa0b928059c02e4016705470059c1f840167020d047f402ae0c3e00ab8268802ae0e0e00ab8093802ae140600ab8375802ae0dde00ab853a802ae0df600ab8380802ae0ec200ab8099802ae000600ab8346802ae017200ab82a3802ae098a00ab8524802ae0b9a00ab82e9802ae0b9e00ab85b1802ae102e00ab8378802ae0dda00ab8398802ae08ae00ab82f0802ae0bba00ab82ed802ae140200ab8358802ae05ea00ab817b802ae17ae00ab8225802ae083600ab80ec802ae005e00ab843e802ae11fe00ab8202802ae0ada00ab82b7802ae08ca00ab8386802ae0d5200ab843f802ae10ca00ab8096802ae13c200ab820b802ae071600ab826b802ae04d200ab851981c42005f061f0017c1344005f07070017c049c005f0a030017c1bac005f06ef0017c29d4005f07610017c04cc005f020d0017c267c005f08e10017c04c4005f01ef04b04000e091a000382e98000e102e000383788000e0dda000383988000e0dc60003836f8000e0e5a0003836c8000e00fa0003837d8000e0e02000380158000e098a000383828000e024e000385018000e0dd6000383778000e14ea000384078000e0c3e000382688000e0e0e000382e68000e0b9e000385b18000e08b2000382f08000e0bba000383008000e0006002f8500800be02fe002f84ff800be0e9a002f8059800be0d62002f817a800be05ee002f8316800be17ae002f8225800be0836002f8095800be167e002f8017802ae031600ab8506802ae129e00ab8055803f601fa018d8096806360fda018d80eb80636031a018f82148063e0c1e018f83068063e09aa018f85478063e04de018f82e48063e03da018f85678063e0482018f85c08063e133a018f83b38063e12c2018f809a8201a031b0a0300c6c1bac031b06ef00c6c29d4031b080f00c6c1fb4031b061f00c6c174c031b06fb00c6c1c14031b05cd00c6c173c031b0b6300c6c1b04031b081700c6c1bc4031b06ed00c6c1cc4031b06e300c6c1314031b018b00c6c2834031b00ab00c6c1804031b070100c6c1b7c031b05e100c6c176c031b061900c6c0cf4031b075100c6c0cfc031b041700c6c2d04031b02cb00c6c17dc031b093f00c6c0f3c031b084d00c6c0e4c031b036700c6c2784031b089b00c6c09ec031b066d00c6c0ebc031b020700c6c30b4099100fd840b803f60de200fd8376803f60e6200fd8371803f6098a00fd8059803f6005e00fd80c5803f6141a00fd837d803f60e0200fd8501803f60dd600fd8377803f608b200fd82e6803f60ba600fd82e7803f616c600fd8382803f6000600fd8500803f6025600fd859f803f6026600fd82f0803f60bba00fd8300803f605ee00fd80bf803f613fe00fd8246803f60dbe00fd8396803f60db200fd803e803f6005600fd8047803f6036e00fd8093803f614ea00fd8268803f601fa04d680c5c18040317060b00c5c0b7c067d) (ReplayFast.packedGroup 3 0x7382e5801ce0df600738382801ce0c32007382e6801ce0ba6007382e7801ce16c60073822c801ce0f360073830f801ce0e96007382a3801ce091a0073840b801ce0de200738376801ce0e6200738371801ce0dbe00738396801ce0db20073803e801ce0e0200738015801ce098a00738093801ce140600738375801ce0dde0073853a801ce09a200738383801ce01f200738039802ae0e9a00ab8045802ae120e00ab8633802ae014600ab821f802ae134a00ab8593802ae10de00ab84b0802ae05de00ab8221802ae168200ab800d82aaa014b00030052c1a34014b05610052c1bec014b07e30052c172c014b07050052c1864014b05cd0052c174c014b05cf0052c2d8c014b04590052c1e6c014b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cf0052c2d8c014b04590052c1e6c014b061f0052c1d2c014b04210052c1314014b01270052c280c014b06eb0052c1bbc014b0a750052c1344014b07070052c205c014b06f10052c1bb4014b07310052c029401570bd70055c28f4015706290055c20b4015700730055c27fc015702db0055c1e0401570637042c401ce000600738346801ce0ac2) (ReplayFast.packedGroup 0 0x14b05cb0052c1bec014b07050052c1864014b05cd0052c174c014b))))
def a9 : List (Nat × Nat) := [(1,0x1740a9049810007401f), (23,0x2e812607603881a00ce04f01d00dc05a029), (57,0x8003c4174093035810007403701800bc05a01f), (70,0x2000be05d02e012607102000e805a01f), (82,0x8003c417c0ba049814008003a01b80c005a01f), (126,0x8002e81700b6054029c12607102780e807002d), (197,0x2000c105f02b4152040), (198,0x1cb4c681c508003e41ec0e8073839019e0c906082e01500a604981c80e206e032014009a037016807c01c004), (199,0xfe07603881b80d8061028013c07c030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4e8017c000c005f048d0017c174c005f08170017c1bc4005f06ed0017c1cc4005f06e30017c1b7c005f072d0017c1b64005f007d0017c1bec005f07010017c00ac005f0a030017c023c005f06eb0017c1bbc005f01b70017c1314005f07050017c049c005f0a750017c203c005f061f0017c1344005f07070017c1734005f05cf0017c2d8c005f05e10017c176c005f04210017c1a7c005f008d0017c10ac005f00730017c2cfc005f01330017c1d84005f00750017c00bc01f309ff007cc03e401fb0a01007ec0c3401fb04d7007ec053c01fb0181007ec206c01fb0185007ec183c0bed00f9840b803e60de200f98376803e60e6200f9837d803e60e0a00f98380803e6098a00f98001803e6011a00f98501803e60dd600f98377803e600e600f9859f803e600ea00f98017803e613fe00f9830f803e609a200f98383803e6024e00f9853a803e60ec200f98099803e60d1a00f9805c803e60a8e00f98246803e60ba600f98371803e60dbe00f98396803e60db200f9803e803e6005600f9820a803e60b9a00f982e7803e616c600f98391803e6149200f983f1803e6160200f984aa803e6116600f98051803e616fa00f984e0803e616f600f9821f803e603be00f985eb803e6098e00f984b0803e60e1a00f981e080632005f04210017c1a34005f01270017c280c005f06eb0017c1bbc005f0a750017c187c005f04d10017c1c1c005f05cd0017c174c005f05cf0017c2d8c005f08170017c1bc4005f06ed0017c1cc4005f06710017c0b44005f030f0017c0c24005f029d0017c135c005f0a010017c1584005f00fd0017c21cc005f082d0017c18a4005f0bd70017c0764005f02210017401d60c3e00758268801d60e0e00758093801d6140600758375801d60dde0075853a801d60df600758380801d600e60075859f801d60ec200758099801d6000600758346801d6017200758046801d6085600758210801d6091a007582e9801d6102e00758378801d60dda00758398801d60dc60075836f801d60e5a0075836c801d600fa00758015801d6011e007580db801d6098a007585a0801d601ae0075803a803e601f2012581848049614020125812280496024a015b859d8056e08ca015b83068056e056e029a807cc000413fd0075820b801d600b20075819d801d60c1a0b3a8000c173c000305cd0000c172c00030bc70000c1c4c000300750000c0004159100d781688228200e7008d0039c10ac00e704210039c000c00e7068d0039c123400e705d30039c205c00e706f10039c1bb400e707310039c1b8c00e706df0039c1cb400e706d90039c01f400e706fb0039c1c0400e7002b0039c131400e707050039c049c00e70a030039c1bac00e706ef0039c29d400e7061f0039c134400e707070039c173400e705cf0039c2d8c00e704590039c172c00e706190039c1e6c00e700a70039c01cc01af0b41006bc02cc01af00d7007cc0c8c01f302db007cc0c5c01f3029b007cc27fc01f30a8f007cc1d3401f30059007cc005c01f308cb007cc2f1c01f3009b007cc1c4c01f3007504834035e0df600d783808035e0ba600d7840b8035e0de200d783768035e0e6200d783718035e0dbe00d780398035e168200d780598035e0b9a00d782e78035e16c600d783828035e098a00d780018035e011a00d782e58035e0c3200d7822c8035e0f3600d780538035e0c3e00d783a58035e0d1a00d782a38035e091a00d783968035e0db200d7803e8035e005600d7842c8035e10b600d7821f8035e01ae00f983fb803e6148e00f98341803e60d6600f98537803e600be0bca806bc110c01af0817006bc1bc401af06ed006bc1cc401af06e3006bc1b7c01af05cd006bc174c01af05cf006bc2d8c01af06fb006bc116401af05dd006bc176c01af05cb006bc186401af03ab006bc0ea401af0615006bc132401af04d5006bc0d4401af034b006bc0d4c01af001b006bc15f401af0865006bc299401af0a230537401ce0b960073837d801ce0e0a0073830c801ce0b9a007382e9801ce0b9e007385b1801ce08b2007383cd801ce0c3e007383a5801ce011a00738210801ce000600738262801ce05de0073842c801ce10b6007380398035e075600d7830a8035e074200d781a98035e173200d7818c8035e0c1a00d7841c8218200e705cb0039c1bec00e707050039c186400e705cd0039c174c00e705cf0039c2d8c00e704590039c1e6c00e7061f0039c1d2c00e704c50039c0bbc00e708590039c205c00e706f10039c1bb400e707310039c000c00e7008d0039c029c00e704210039c280c00e706eb0039c1bbc00e70a750039c049c00e707230039c134400e707070039c18b400e7082d0039c1c5400e706350039c18dc00e709e90039c01cc01af09ff006bc0a7410e500a7830f8029e0ba600a783a58029e084200a783468029e0dc600a7836f8029e0b9e00a782e68029e084a00a7805b8029e014e00d7842c8035e10b600d785a08035e13fe00d781848035e053a00d780688035e0c5a00d784168035e0c6e08728068c18a401a3095103c7402360842008d8001802360d1a008d8262802360df6008d8380802360e0a008d8501802360dd6008d837780236102e008d8378802360dda008d8398802360dc6008d836f802360b9a008d82e9802360b9e008d85b18023608b2008d830f802360b96008d830c80236011a00d1859f803460e9600d183cd80346015600d180688035e014a00d782128035e016e00d780538035e10b600d785a08035e13fe00d783628035e0c8e082c8068c131401a306fb0068c1c0401a308170068c1bc401a306ed0068c1cc401a306e30068c1b7c01a30a030068c174c01a300250068c133401a300b30068c2d0401a302ef0068c0b04138d00b380c4802ce030609608055c172c015706190055c1e6c0157061f0055c174c0157074b0055c28040157067f0055c1ac4015702db0055c27240157062d0055c2164015703ab0055c190c015706470055c18540157078d0055c0e84015703690055c21340071) (ReplayFast.packedGroup 4 0xe705d30039c205c00e706f10039c1bb400e707310039c1b8c00e706df0039c2d0400e7048d0039c1cb400e706d90039c01f400e706fb0039c1c0400e7002b0039c000c00e7068d0039c280c00e706eb0039c1bbc00e70a750039c049c00e705cd0039c173c00e70b630039c187c00e704d10039c1c1c00e7074d0039c2c0400e7009b0039c023c00e701b70039c131400e705dd0039c177c00e70bd30039c07a400e704650039c2f54167500598001801660d1a00598057801660df60059838080166026600598501801660dd6005983778016614ea00598093801660b9a005982e9801660b9e005985b1801660c3e00598268801660e0e005983a680166098a005980178016609260059830580166091a0059840b801660de200598376801660e6200598371801660dbe00598396801660db20059803e8016600560059804780166036e0059852480166101e005982f0801660bb6005980398016616820059803a8016604d20059812f8016604c6005980c280166099a0059840d801660e1a005982fb80166106200598354801660832005985478016614de0059802c802361796008d821f8023603c2008d84be8131a00eb0b21003ac28f400eb0b0f003ac234c00eb024f003ac083c00eb08eb003ac16ec14f900738305801ce14ea00738171801ce06760073820b801ce0582007384f0801ce04d200738590801ce00860073851e801ce11d600738476801ce047200738020801ce0b1a))
def a10 : List (Nat × Nat) := [(0,0xafc0ae04981b80a003e01800bc05a029010004401c004), (23,0x8002e817009302000e805a01f), (44,0x4001740b804981fc0e204001f00e805e01f), (57,0x11e05d024c12005002000f807403701800bc04001f), (58,0x381839010007f03901c40dc06402f014009e03e01800bc02200e), (83,0x63408003c41c80d0067830417e0ba054024c06202d), (85,0x63408003c41c80cf062830417c0b8054024c09e036), (89,0x174093028813c074011), (104,0x7683ac16c0b005782a011c086), (107,0x3c01820bf05882b0150090)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b002cc2be400b30b3f002cc02340925003f82e9800fe1682003f8408800fe0582003f85af800fe034e09e0801dc0314007700090468400be0006002f8346800be091a002f82e9800be102e002f8378800be0dda002f8398800be0dc6002f836f800be0e5a002f836c800be00fa002f837d800be0e02002f8015800be098a002f8382800be1406002f8375800be0dde002f853a800be0c3e002f8268800be0e0e002f82e6800be0b9e002f85b1800be08b2002f822b800be005e003b8249800ee0c16003b8046800ee167e003b8099800ee0076003f819e800fe0ea2003f819f800fe082e003f8212800fe150a003f8169800fe0212003f8032800fe1402003f8602800fe00e6003f82b0807d200770a03001dc1bac007706ef001dc1bec00770459001dc1734007705d3001dc173c00770b63001dc1c14007704c5001dc00bc00770493001dc023400770b3f001dc182c00770003001dc1a3400770701001dc01f40077048d001dc205c007706f1001dc1bb400770731001dc1b8c007706df001dc1cb4007706d9001dc023c0077042b001dc0164007702d3001dc0c3c00770309001dc0cec007704d7001dc280400770417001dc1584007700cf001dc1c440077007b001dc03f400770053001dc021c007700d5001dc03e40077003b001fc034c007f054f001fc1534007f092b001fc2e3c1025003b82e7800ee0b9a003b82e5800ee007e003b801d80496169e012580a981c4a01fb0417007ec123401fb05d3007ec205c01fb06f1007ec1bb401fb0731007ec1b8c01fb06df007ec1cb401fb06d9007ec01f401fb06fb007ec1c0401fb002b007ec280c01fb008f007ec1bac01fb06ef007ec06dc01fb04c5007ec07a401fb08e7007ec2cec01fb0037007ec0adc08c9007b820b801ee0006007b8346801ee091a007b82e9801ee102e007b8378801ee0dda007b8398801ee0dc6007b836f801ee0e5a007b836c801ee00fa007b837d801ee0e02007b8015801ee1406007b8047801ee0dd6007b8377801ee036e007b8093801ee14ea007b8268801ee0b9a007b82e7801ee16c6007b82e5801ee00f2007b803d803f60e2600fd851e803f602aa00fd807c803f6013e00fd8473803f6009600fd801f82d3a01f30417007cc187c01f304d1007cc1c1c01f30127007cc280c01f306eb007cc1bbc01f30a75007cc1bec01f30701007cc1d8401f30133007cc123401f305d3007cc205c01f306f1007cc1bb401f30731007cc1b8c01f306df007cc1cb401f306d9007cc01f401f3002b007cc023c01f301b7007cc131401f30457007cc014c01f30179007cc072401f30177007cc04f401f30139007cc264401f309ad007cc133401f302bf02324033e098a00cf80178033e092600cf83058033e140600cf83758033e0dde00cf837d8033e08b200cf82e68033e0ba600cf82e78033e16c600cf83828033e011a00cf859f8033e00b200cf81698033e067600cf820b8033e102e00cf83788033e0dda00cf83988033e061200cf85008033e061e00cf826b8033e085600cf830f8033e09a200cf83838033e024e00cf853a8033e0e0200cf83b08033e000600cf83468033e091a00cf83718033e0dbe00cf83968033e0db200cf803e8033e005600cf80478033e036e00cf85248033e0c3600cf807c8033e01fa00cf81248033e019e012585858049600f6012583868049618e20125813480496030a012585f98133201fb048d007ec174c01fb0817007ec1bc401fb06ed007ec1cc401fb06e3007ec1b7c01fb072d007ec1b6401fb007d007ec1bec01fb0701007ec00ac01fb0a03007ec023c01fb06eb007ec1bbc01fb01b7007ec131401fb0459007ec177401fb01e9007ec239c01fb0b3b007ec00dc01fb0b5d02324033e0df600cf822c8033e0b9a00cf82e98033e0b9e00cf85b18033e0c3e00cf82688033e0e0e00cf840b8033e0de200cf83768033e0e6200cf83718033e0dbe00cf85018033e0dd600cf83778033e14ea00cf80938033e011e00cf83808033e036e00cf82468033e0e5a00cf836c8033e00fa00cf80158033e000600cf83468033e0e0a00cf82628033e005e00cf82498033e011a00cf859f8033e0ec200cf82158033e00b200cf81848033e061e00cf826b8033e140200cf83058033e05a600cf819d8033e082e00cf807c8033e0ac200cf80998033e149200cf82ee8033e0bb600cf80288033e01aa00cf81248033e161600cf83868033e019e00fd8232803f6102600fd81c5803f6018a00fd8468803f6080a08648067c00dc019f0b1f0067c033c01fb0435007ec112c112500f982b0803e6149200f982ee803e60bb600f982e9803e606a200f981a9803e610ca00f98537803e6006e00f98473803e601aa00f98124803e6161600f98386803e6073600f985eb803e6044200f9803d8033a011b061f0046c172c011b06190046c174c011b074b0046c1e6c011b02e50046c26fc011b08590046c216c011b06150046c0eb40fed0059840b801660de200598376801660e62005984ff8016608560059826280166005e00598249801660c1600598001801660d1a00598246801660ba600598371801660dbe00598396801660db20059803e801660df6005983808016600560059850180166011e00598375801660dde005980db8016614ea0059830f8016609a200598383801660b9a005982e78016616c60059822b80166015e0059802c8023609ae008d8186802361402008d8602802360ac2008d80fa80236011a00f98171803e612d200f9819d803e6151e00f9820b807a2011b048d0046c174c011b08170046c1bc4011b06ed0046c1cc4011b06e30046c1b7c011b072d0046c1b64011b007d0046c1bec011b07010046c00ac011b00030046c1a34011b00af0046c280c011b06eb0046c1bbc011b0a750046c049c011b05cd0046c173c011b0b630046c187c011b04d10046c1c1c011b074d0046c2c04011b00a30046c04cc011b04c50046c2d04011b0b870046c131c011b00730046c105c011b005f0046c273408c9) (ReplayFast.packedGroup 3 0x72803dc1a3400f706e3003dc023400f70a0d003dc151c00f705cb003dc186400f7079b003dc187c00f705d3003dc0bbc00f709c7003dc2c9c00f700a7003dc10fc00f708f9003dc2d9400f70405003dc27fc00f7029d0431401ce01660073800482be200b30051002cc014c00b305d3002cc205c00b306f1002cc1bb400b30731002cc1b8c00b306df002cc131400b3002f002cc180c00b30a6f002cc17e400b30a01002cc280c00b306eb002cc1bbc00b30a75002cc203c00b30605002cc1fb400b30003002cc1a3400b3048d002cc1cb400b306d9002cc01f400b306fb002cc1c0400b3002b002cc1c1400b305cd002cc173c00b30b63002cc116400b30417002cc00fc00b300b3002cc002400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73840b801ce0de200738376801ce0e6200738371801ce0dbe00738262801ce005e00738301801ce14de007382fc801ce140200738213801ce000600738346801ce091a00738396801ce0db20073803e801ce0df600738380801ce005600738382801ce0b9a007382e7801ce16c60073822c801ce011a00738506801ce00f6007385a0801ce00be) (ReplayFast.packedGroup 0 0x73802c801ce010e00738028801ce0ba6))))
def a11 : List (Nat × Nat) := [(23,0x4001740b8049810007401f), (29,0x8801c40a0029010006402200e), (31,0x1abcba0118060828412607901b807c032010), (44,0x8f84001740a1049810007401f), (57,0x8f84001e20ba049810007401f), (61,0x31a04a02000f1072033c18a0c105d02a01400930488100070037), (70,0x8003c41c80cf062830415a093), (126,0x11e05d028412604001f00e806e01f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb0008c11640023040d0008c0044007f0417001fc017c007f0465001fc180c00a50011837d800460e020011805980046005e0011822a80046102e0011850180046011e00118375800460dde001180db80046098a001180938004614ea00118407800460c3e00118268800460e0e00118246800460b9a001182e9800460b9e001185b1800460de200118376800460e620011820780046007e001180088021e167e008783aa8021e0806008781f88021e07fe008785a18021e0eae008784f08021e00f20087812a8021e18aa008785008021e0bf20038803cc1bac00f306ef003cc205c00f3008f003cc186400f30b8b003cc295c14e50011837d800460e020011805980046005e0011822a8004600060011834680046091a001182e980046102e00118378800460dda00118398800460dc60011836f800460e5a0011836c8004600fa0011801580046024e00118501800460dd6001183778004614ea0011830f8004609a200118383800460b9e001182e6800460b96001180628004600b20011810380046174200118465800461496001184b08004600220712802cc1d8400b308db002cc1ef400b301e105394014e0bba005382e68014e0bb60053843f8014e16920980801fc1bec007f0701001fc02cc007f040d001fc00bc007f0455001fc000c007f068d001fc1234007f05d3001fc205c007f06f1001fc1bb4007f0731001fc1b8c007f06df001fc1cb4007f06d9001fc01f4007f002b001fc280c007f008f001fc1bac007f06ef001fc06dc007f04c5001fc049c007f0a75001fc187c007f04d1001fc1c1c007f05cd001fc173c007f0b63001fc1164007f05dd001fc176c007f042b001fc0c7c007f0315001fc0c9c007f04d7001fc1d5c007f003f0029c2cfc00a700c50029c01d400a709ff0029c0c2400a70a010029c014400a704650029c21fc00a70b4904c040146006e0051801d8014600a20a3e801fc1154007f01b7001fc29d4007f080f001fc174c007f0403001fc0ffc007f0b43001fc2784007f01b5001fc1fb4007f0043001fc29bc007f056f001fc2cbc007f000905e0400be0006002f8346800be091a002f82e9800be102e002f8378800be0dda002f8398800be0dc6002f836f800be0e5a002f836c800be00fa002f837d800be0e02002f8015800be1406002f8047800be0dd6002f8377800be036e002f8262800be0e0a002f82e6800be0b9e002f85b1800be08b2002f8017800fe0bf2003f8301800fe1402003f8537800fe006e003f8029800fe007e0059859f80166011a005985068016600b2007985a0801e601660079802f801e6016e00798473801e6085600a4802cc1bec00b30459002cc173400b305d3002cc173c00b30b63002cc1c1400b304c5002cc280c00b306eb002cc1bbc00b3003f002cc2cfc00b3008d002cc172c00b30619002cc1e6c00b3061f002cc1d2c00b30053002cc205c00b306f1002cc1bb400b30731002cc00bc00b305f9002cc280400b306e3002cc1b7c00b30603002cc29bc00b30037002cc000c00b3048d002cc1cb400b306d9002cc01f400b30701002cc00ac00b3008f002cc06dc00b302ef002cc216c00b30059003cc239c00f3042b003cc019400f306c5003cc191c10590059826280166140600598375801660dde0059801f80166167e0059817780166102e00598378801660dda00598398801660dc60059837d8016608b2005982e6801660ba6005982e78016616c60059838280166011a00598506801660b960059830c801660f360059836f80166005e005983018016614de005982fc80166140200598213801660bda005982f580166000600598346801660bb6005982ef80166082e005980318016600ae0059803d80166138e005982668016616760059804c80166014e005984ac8016616d6005984538016609920059826a801660812005982be8307a007f0053001fc205c007f06f1001fc1bb4007f0731001fc1314007f002f001fc17e4007f0a01001fc174c007f06e3001fc1b7c007f0603001fc29bc007f0037001fc280c007f06eb001fc1bbc007f0a75001fc203c007f0605001fc1fb4007f0427001fc17ac007f0003001fc1a34007f048d001fc1cb4007f06d9001fc01f4007f06fb001fc1c04007f002b001fc023c007f01b7001fc049c007f061f001fc1344007f0707001fc176c007f05df001fc04cc007f0761001fc077c007f0073001fc2d04007f0059001fc2834007f0547001fc02e4007f003f003cc239c00f300fd003cc018c00f30057003cc133400f30b3b003cc256400f308a7003cc20c400f304c9003cc102400f304d5003cc07bc00f3057d003cc09bc1785003f82e9800fe0dc6003f836f800fe1682003f8346800fe03be003f8215800fe00ca003f816c800fe189e003f84e3800fe13c2003f801f801e60412066a8039c017c00e700090039c031400e70bcb0039c156417a10059801b801660056005980db801660b9e005982e6801660b96005982e9801661682005984b48016605c6005985478016600ae005984738016611d2005982158016600920059802280166138e005985a7801660e260059801f80166026e0059803c80166000a09968029c174c00a708170029c1bc400a706ed0029c1cc400a706e30029c1b7c00a704c50029c00bc00a706030029c29bc00a705f90029c280400a70a030029c1bac00a706ef0029c29d400a7080f0029c181400a707ed0029c000c00a7068d0029c123400a7072d0029c1b6400a7007d0029c1bec00a707010029c00ac00a7008f0029c06dc00a707050029c049c00a7061f0029c134400a707070029c115c00a70053002cc014400b30087002cc082c00b30249002cc016400e70073006ac2cfc01ab0133006ac1d8401ab01df006ac033c01ab0b41006ac034c01ab0493006ac25a401ab02e3006ac2a3c01ab09c7006ac2d7c01ab042b006ac10d401ab01a7006ac2c2c01ab04cd006ac135c01ab0393006ac0ddc10bd00d382a38034e017200d384708034e138207c68067c017c0075) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x69f02fb400fe082e003f82e9800fe102e003f8378800fe0dda003f8398800fe0dc6003f836f800fe0022003f85a0800fe005e003f822a800fe0006003f8346800fe0df6003f8501800fe011e003f8375800fe0dde003f8380800fe036e003f8262800fe024e003f853a800fe101e003f830f800fe09a2003f8383800fe0b9a003f82e7800fe16c6003f822c800fe0b96003f830c800fe106a003f84e6800fe086a003f8388800fe0c2a003f82c0800fe151e003f802e800fe099a003f81fd800fe0806003f81f9800fe0802003f8034800fe09aa003f859f800fe09ae003f83f6800fe0b92003f83b0800fe03c2003f82b7800fe11ea003f812c800fe11da003f810c82912002300030008c13140023) (ReplayFast.packedGroup 2 0x7f05d3001fc205c007f06f1001fc1bb4007f0731001fc1b8c007f06df001fc0044007f0b41001fc00bc007f0003001fc1314007f05cd001fc173c007f0b63001fc1784007f05db001fc00fc00bb0a6f002ec018c00bb0057002ec133400bb0b3b002ec0fec00bb0401002ec183400bb0969002ec1a8c00bb))))
def a12 : List (Nat × Nat) := [(8,0x17409302000e803e011), (23,0x2000ba049810007401f), (31,0x2e817009302000e804201f), (40,0x3881780a004f01f00dc05202000f806402200e), (41,0x3141700a80500264126090), (44,0x7563819ac0cba1c50b802000e2064028013c060029), (57,0x5401c40d005002780e006e02900f806402200e), (60,0x32e87142c009303f81f40c205e028013c040011), (103,0x8801c40a002900f806402200e), (105,0x3ab1c0c2e012803881b80d005002280dc05a029)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f82e9800be005e003f83b4800fe0322003f8109800fe099a003f808a800fe0af2003f82bb800fe1036003f841882cea005f06fb0017c04cc005f06ff0017c000c005f005b0017c01f4005f048d0017c174c005f08170017c1bc4005f06ed0017c1cc4005f06e30017c1b7c005f072d0017c1b64005f0a030017c1734005f05cf0017c2d8c005f05dd0017c176c005f05cb0017c29cc005f04c90017c065c005f01950017c2d04005f04cd0017c03a4005f02c10017c2564005f0a0d0017c196c005f0a8f0017c15d4005f0add0537400460c3e00118268800460e0e00118501800460dd6001183778004614ea001180938004614ee001180018004601ea001182298004604fa001182b58004600b60011840780046102e00118378800460dda00118398800460dc60011836f800460df60011804780046091a0011822b800460ba6001180618004603be00118008800be11b6002f83b4800be11ba002f8099800be14e6002f8264800be0886002f837f800be032e002f85cd800be0286002f80ca800be08ca002f8409800be099a002f8301800be0b02002f8610800be151e002f840d800be0aee002f81fd800be127a002f822780b82002301df0008c030c0023027d0008c15ac002302130008c095c0023020d0008c1a2c002301150008c2c2c002308ed0008c154c00230a010008c112c002308ff0008c17e40023041b04f44000e024e000385018000e0dd6000383778000e14ea000384078000e0c3e000382688000e0e0e0003840b8000e0df6000380478000e091a000382e68000e0ba6000382e78000e16c6000383788000e0dda000383988000e0e02000382628000e036e00038001800460d1a001180178004608aa0011802b800460022003f8266800fe07f6003f8201800fe07e6003f8200800fe09aa003f859f800fe09ae003f83f6800fe0b92003f8099800fe0ec2003f82b7800fe03be003f801f8017615e6005d83e4801761402005d810c801760072005d851e80176152e005d821580176046607ce801fc103c007f0259001fc08c4007f0c55001fc3024007f0a01001fc02bc007f0039001fc0c2413fd0011802b80046007e001182e980046102e00118378800460dda00118398800460dc60011836f800460022005d85a080176005e005d822a801760006005d834680176091a005d8396801760db2005d803e801760df6005d8380801760056005d850180176011e005d8375801760dde005d80db80176098a005d80938017614ea005d8407801760c3e005d8268801760e0e005d82e6801760b9e005d85b1801760876005d80128017600ba0063859f8018e0eaa006381ff8018e1686006381fc8018e0eae006383f68018e0b92006386208018e0ade0063802f8018e1276006382bf8018e03660063858d8018e04860040802ec205c00bb06fb002ec280c00bb0701002ec009400bb043b002ec00fc00bb05d3002ec1bc400bb06ed002ec1cc400bb06e3002ec1b7c00bb0011002ec2d0400bb002f002ec115400bb0003002ec1a3400bb008f002ec1bac00bb06ef002ec06dc00bb04c5002ec1c1400bb0127002ec29d400bb0a49002ec203c00bb061f002ec134400bb0707002ec123400bb05cd002ec173c00bb0b63002ec178400bb05dd002ec103c00bb0761002ec017400c704d70031c018c00d3070d0034c206400d303f50034c310400d301b30034c19a400d302550034c085c00d30c550034c302400d30a010034c02bc00d300b90034c27fc00d304930034c19c400d303090034c0a7400d30a410034c2fc40c59006382628018e102e0063837d8018e1406006380478018e0dd6006383778018e0e02006380db8018e0006006383468018e005e0063801f8018e004a0063830f8018e09a2006383838018e024e0063853a8018e0ec20063802e8018e09ae0063802b8018e0ba6006383788018e0dda006383988018e0dc60063836f8018e0022006385a08018e08aa006382468018e0e5a0063836c8018e00fa006380158018e0bc2006382ee8018e03be0063802f8018e120a006381178018e10f6006382258018e043a006380208018e14020063821580bd200bf0435002fc069c00bf083502324017608aa005d8501801760dd6005d83778017614ea005d8407801760df6005d840b8017607da005d81f4801760fda005d826a801760ade005d80ef801760b92005d85ca801761632005d80d1829ca00af003f002bc00bc00af0455002bc000c00af068d002bc205c00af06fb002bc280c00af008f002bc1bac00af06ef002bc1c0400af01b7002bc131400af0a75002bc203c00af06f1002bc1bb400af0731002bc1b8c00af06df002bc134400af061f002bc174c00af0427002bc181400af05f9002bc180c00af07ed002bc280400af0a6f002bc00dc00af0057002ec278400bb0025002ec069c00bb0805002ec241400bb0a59002ec1d5400bb022f002ec157400bb01df047a4015e0ba60057840b8015e0de2005783768015e0e62005783718015e0dbe005782628015e0c06005785378015e0bf2005785008015e006e005785018015e0dd6005783778015e14ea005784078015e0c0a005783f68015e084e005780178015e08aa0057837d8015e011e005783808015e036e005780938015e0c3e005782688015e0e0e005782e68015e0b9e005785b18015e07f6005782018015e07e60057826a8015e167e0057826b8015e0ec20057807d8015e043a0057812e8015e0a960b2a801fc174c007f0817001fc1bc4007f06ed001fc1cc4007f06e3001fc1b7c007f0011001fc2d04007f002f001fc1bec007f0a03001fc023c007f06eb001fc1bbc007f0701001fc06dc007f04c5001fc29d4007f080f001fc187c007f04d1001fc1c1c007f05cd001fc173c007f0b63001fc00fc00af0605002bc17e400af0603002bc1fb400af0a01002bc29bc00af0063002bc015c00bb04cd002ec2cec00bb03fb002ec100c00bb03f3002ec25a400bb04d5002ec2cfc00bb04d7002ec283400bb00fb002ec15f404b9) (ReplayFast.packedGroup 3 0x3f858f82802005f08170017c1bc4005f06ed0017c1cc4005f06e30017c0044005f0a0b0017c1bec005f01330017c1bfc005f06010017c187c005f04d10017c1c1c005f0a030017c1bac005f06ef0017c29d4005f01270017c29dc005f00030017c03d4005f027d0017c1784005f05db0017c00bc007f00b1001fc02f4007f09ff001fc124c007f017f001fc182c007f05e7001fc2c2c007f05f7001fc0964007f04490579400be0df6002f8099800be0dfe002f830f800be09a2002f8383800be1406002f8375800be0dde002f853a800be024e002f853b800be0006002f807a800be04fa002f82b5800be089a002f802d800be101e002f840b800be0de2002f8376800be0e62002f8371800be0dbe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f85b1800be0df6002f822b800be0862002f8099800be0dfe002f8265800be0c02002f8017800fe087e003f80a0800fe03ae003f8263800fe12c2003f85eb800fe0326003f80c8800fe068e003f85a0800fe099a003f8174800fe0512003f8160800fe13a6003f844f800fe10ce003f848b800fe14de003f820d800fe058e003f821a800fe0816) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f8505800be0006002f807a800be00b6002f8093800be1406002f8375800be0dde002f853a800be0dbe002f830f800be09a2002f8383800be0b9a002f82e9800be0b9e) (ReplayFast.packedGroup 0 0x2f840b800be0de2002f8376800be0e62002f8371800be0022))))))
def a13 : List (Nat × Nat) := [(1,0xba049810007401f), (8,0xba04981fc0f207102f00e805201f), (23,0xba04981fc0f207102f014407401f), (47,0x5d02e012609103c81840b203a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd7005bc0b5c016f02c5005bc1e04016f0b4704164029e102e00a783788029e0dda00a783988029e024e00a785018029e0dd600a783778029e14ea00a7830f8029e09a200a783838029e000600a7813e8029e00be00a780528029e0ed600a784ff8029e0ec200a780438029e002200a7826b8029e0ad600a7802d8029e0b9a00a782e98029e0b9e00a785b18029e0e4600a784078029e0dc600a782468029e0df600a783308029e088600a782dc8029e0ec600a7838a8029e0b6600a780578029e044e00a7805b8029e141600a780bf8029e0fc600a780768029a016f0817005bc1bc4016f06ed005bc1cc4016f09ff005bc3064016f0419005bc151c016f0493005bc2a14016f060b005bc0b3c107500af83e4802be11e600af840d802be089200af8307802be07d200af81e782222014f022d0053c08ac014f01150053c152c1849005f80438017e0022005f826b8017e0006005f813e8017e0ad6005f82268017e00b6005f85018017e0dd6005f83778017e102e005f83788017e0dda005f83988017e0dc6005f836f8017e0b9a005f82e98017e0b9e005f85b18017e0df6005f822c8017e0bc2005f82ed8017e0c32005f80588017e0186005f805e8017e018e005f84ff8017e1416005f82498017e1682005f83008017e0c16005f82f38017e01d2005f83c98017e124e005f82fb8017e18de005f84f08017e0892005f821f8017e00be0b188052c280c014b06eb0052c1bbc014b0a750052c187c014b04d10052c1c1c014b05cd0052c174c014b05cf0052c2d8c014b08db0052c2364014b075d0052c0774014b01e504b040266091a009982e980266102e00998378802660dda00998398802660dc60099836f802660e5a0099836c8026600fa009980158026600060099802d80266140600998375802660dde0099837d80266011e0099810580266042a009984738026601c60099801f805c2010f00030043c09f4010f056b0043c016c010f04150043c049c010f0a030043c1bac010f06ef0043c29d4010f061f0043c1344010f07070043c205c010f06f10043c1bb4010f07310043c1bec010f05e10043c1774010f05d30043c1bfc010f01330043c00bc010f042b0043c03b4010f0c2b0043c302c010f00a10043c1a34010f00c30043c077c010f00590043c084c010f020d0043c08c4010f010d0043c154c010f05570043c23fc010f08f30043c106c010f044b0178400be0c3e002f8268800be0e0e002f8093800be1406002f8375800be0dde002f853a800be0df6002f837f800be0ec2002f8099800be0006002f802d800be00d2002f8345800be005e0087806181a3200d3048d0034c174c00d308170034c1bc400d306ed0034c1cc400d306e30034c1b7c00d3072d0034c1b6400d3007d0034c00ac00d300030034c016c00d30a030034c1bac00d306ef0034c1bec00d3008f0034c173c00d305cd0034c172c00d3011d0034c05f400d308e70034c038c00d3003f0034c05dc00d3053d0034c168400d307130034c00f4169d006380a68018e02b2006383ae8237a007f05cf001fc1734007f05cb001fc14ec007f0595001fc1c4c007f004b05a7400be0df6002f8381800be0006002f802d800be1406002f8375800be0dde002f853a800be101e002f840b800be0de2002f8376800be0e62002f8371800be0dbe002f82e6800be0ba6002f82e7800be16c6002f822c800be0b96002f830c800be0d16002f8087800be084a002f8058800be017a002f8063800be0af2002f82bb800be13fe002f8249800be1682002f840d800be1676002f814e800be12ca002f84b3800be0526002f830a800be0f26002f81ba821d2002300030008c09f40023056b0008c016c002301270008c01f400230a030008c1bac002306ef0008c29d40023080f0008c1234002305d30008c205c002306f10008c1bb4002307310008c1b8c002306df0008c1cb4002306d90008c187c002304d10008c1c1c002306fb0008c023c002305cd0008c173c00230b630008c03d400230a770008c0044005f0a0b0017c00bc007f003f0031c1bfc00c7002b0031c017400c708ed0031c094400c700430031c1a2c00c7010f0031c133400c700c70031c15e400c705770031c2d0400c7081b0031c20cc1675005d82f0801760bba005d8225801760432005d810e8017617ae005d850080176058e005d82fd80bca00af056b002bc23b400af0251002bc096400af010f002bc155c11e5003f8017800fe102e003f8378800fe0dda003f8398800fe0dc6003f8008800fe1416003f830f800fe09a2003f8383800fe1406003f8375800fe0dde003f853a800fe024e003f853b800fe0006003f807a800fe08a6003f813e800fe0ad6003f8226800fe00b6003f82e6800fe0ba6003f82e7800fe16c6003f8300800fe007e0057802b801761402005d80bf801760072005d84ff80176064a005d80588017611b6005d81098017604ae005d808a8017611da005d82ba801760432005d824980176030e0bd6802bc00fc00af0817002bc1bc400af06ed002bc1cc400af06e3002bc004400af0a0b002bc180400af061f002bc134400af0707002bc280c00af06eb002bc1bbc00af0a75002bc049c00af0a77002bc000c00af00f5002bc09f400af005b002bc178400af05db002bc2c2c00af0251002bc096400af0afd002bc2bcc00af0493002bc112400af060b002bc179c0bed003f8017800fe102e003f8378800fe0dda003f8398800fe0dc6003f8008800fe1416003f830f800fe09a2003f8383800fe1406003f8375800fe0dde003f853a800fe024e003f853b800fe0006003f807a800fe04fa003f82b5800fe00b6003f836f800fe0b9a003f82e9800fe0b9e003f85b1800fe087e003f83ae800fe03ba003f8220800fe098e003f84b0800fe03ca003f801f8015e1616005781288015e04ae0057857e8015e11b2005782498015e018e005782f38015e16da0b40801fc1b8c007f061f001fc2804007f017f001fc1db4007f09ff001fc2d1c007f00b1001fc30cc1419) (ReplayFast.packedGroup 3 0xb782e9802de102e00b78378802de0dda00b78398802de0dc600b7836f802de0e5a00b7836c802de140600b78375802de0dde00b7837d802de0bc200b782ee802de0bbe00b7835a802de136e00b78205802de053a00b78500802de185600b780f4802de16e600b785a0802de167600b785ea81192014f005f0053c021c014f00110053c135c014f00030053c09f4014f01270053c280c014f06eb0053c1bbc014f0a750053c187c014f04d10053c1c1c014f08170053c1bc4014f06ed0053c1cc4014f06e30053c1734014f05d30053c173c014f0b630053c0294014f07610053c1dac014f04cb0053c27fc014f030f0053c029c016f043f005bc077c016f075d005bc075c016f0a0b005bc1104016f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb782f0802de0bba00b784db802de016e00c585008031615fa0a84805cc106c017302c9005cc23fc01730c2b005cc154c022900b78001802de00b600b7820a802de091a) (ReplayFast.packedGroup 0 0xb7840b802de0de200b78376802de0e6200b784ff802de000600b7802d802de0df6))))
def a14 : List (Nat × Nat) := [(8,0x5d024c0fe079038817807401f), (23,0x1800ba04982000e205e01f00e807001f), (31,0x6af2bf024c0a804700f806c02e004), (43,0x30010007f03c81d80dc06802f010407c020), (46,0xeac70331a039015209303f81e40ee064), (47,0xba04981e40e205e02800e806201f), (49,0x75638185c01c808003c81c40dc0500278134096045), (52,0x2820ba04981b80bc05002780f807401f), (67,0x6002e8126079038817807401f), (76,0x5c419c0ba04981b80bc05002780f807401f), (82,0x2e00ba04982000f20710370140074030), (83,0x17005d024c0f207102f014007401f), (87,0x3a085e01fe0ec075830412608003c81d80d0038), (91,0x14008f04401dc0cf06082f81740a604982000e205e01d00c005c01f), (92,0x18d028012807382bc14e0a204f02000d004101c00c0052020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x990043c021c01730a0d005cc02e4018b00bd0062c302c018b01150062c0484018b0213006240356037a00d580dc82d3a010f05d30043c205c010f06f10043c1bb4010f07310043c1b8c010f06df0043c029c010f0b410043c1bec010f0a030043c023c010f06eb0043c1bbc010f00110043c06dc010f06ff0043c25a4010f0a8f0043c182c010f0c3f0043c1334010f02c10043c000c010f00990043c10c4010f04cb0043c10e4010f027d0043c15ac010f044d0043c016c010f0a750043c2924010f080f0043c1734010f05cf0043c2d8c010f04590043c187c010f061b0043c1864010f04530043c0fcc010f06c10043c217c010f005f0043c02dc010f01150043c046c010f00d50043c29cc010f042d0043c03841105005f83718017e0162005f80618017e13fe005f85058017e0c0209268008c000c002308170008c1bc4002306ed0008c1cc4002306e30008c1b7c002305cd0008c174c002305cf0008c2d8c0023061f0008c004400bf04d7002fc021c00bf005f007cc04cc01f304cb007cc1b0401f300a7007cc2d0401f300f9007dc02c401f700c3007dc02f401f709ff007dc282c01f70493007dc0c3c01f7029d007dc1ae401f70bf1007dc0b140c5900f982e9803e6102e00f98378803e60dda00f98398803e60dc600f9836f803e600be00f98053803e6168200f98001803e6010e00f9804c803e6026600f98265803e6002200f9826b803e604fa00f982b5803e6089a00f9802d803e6140600f98375803e60dde00f9853a803e6101e00f982e6803e60b9e00f985b1803e60df600f9822b803e6016e00f9808a803e6023600f9808f803e6024200f98109803e6045a00f98062803e6092600f984b4803e6151e00f9806a803e614e600f98264803e6028600f980ee803e6027e00f98074803e611ea00f98346803e60ab60af6806ac174c01ab0817006ac1bc401ab06ed006ac1cc401ab06e3006ac1b7c01ab00a7006ac2d0401ab05cd006ac173c01ab0b63006ac1bec01ab0459006ac115c01ab05cb006ac186401ab042f006ac058401ab015d006ac064401ab0615006ac26ac01ab04cd006ac274408c900c5809980316099600c582e6803160ba600c582e78031616c600c58501803160dd600c583778031614ea00c58093803160e4600c5830f8031609a200c5838380316102e00c58378803160dda00c58398803160df600c5822b80316084200c5805c8031613fe00c584a7803160ed600c58062803560c5200d5821e803560e2a00d583e380356011600d585708035610d600d580b082582018b061f0062c174c018b05cd0062c173c018b0b630062c1b04018b01270062c280c018b06eb0062c1bbc018b0a750062c203c018b04d10062c1c1c018b062d0062c2f5c018b01d70062c2374018b07690062c110c018b01ed0062c1324018b081b0062c0d5c018b03cf044d402e60ba600b9840b802e60de200b98376802e60e6200b98371802e60dbe00b98053802e6168200b9830f802e60b9a00b982e7802e616c600b98099802e6099600b98360802e6086200b98501802e60dd600b98377802e60c3600b98187802e605b200b9814e802e60f1a00b98416802e60ca200b98314802e6145a00b981b5802e6072600b98363802e613c200b98216802e603220960805bc187c016f05d3005bc1b04016f027d005bc15ac016f0415005bc1b8c016f05e1005bc1774016f042b005bc03b4016f0c2b005bc302c016f017f005bc17e4016f09b7005bc207c016f068d005bc0bd4016f041b005bc18b4016f01df005bc112c016f02d9005bc0a74016f078d005bc2fc4016f0647005bc2834016f00af005bc151c016f0227047f4029e032e00a780c98258201330a03004cc1bac013306ef004cc29d40133080f004cc205c013306f1004cc1bb401330731004cc1b8c013306df004cc174c01330579004cc15dc01330575004cc206c01330b3b004cc124c01330969004cc20c401330b41004cc066413c1005f80438017e0006005f813e8017e0ad6005f802d8017e082a005f85018017e0dd6005f83778017e14ea005f84078017e102e005f83788017e0dda005f83988017e0dc6005f836f8017e0df6005f822b8017e0ba6005f802f80266014e0099810980266040e0099810b80266013200b784ff802de181600b7808a802de085200b782bc802de0aee00b782ba802de103600b7859d802de092600b784b4802de172e00b78418802de168200b78264802de13c200b78011802de0d9e00b780b2819a2013300c5004cc029c01330231004cc083401330207004cc082c01330213004cc017c01330087004cc0044013304d7004cc000c0133027d004cc016c01330415004cc049c01330a03004cc1bac013306ef004cc29d40133061f004cc134401330707004cc1734013305d3004cc173c01330b63004cc205c013306f1004cc1bb401330731004cc1bec013305e1004cc177401330423004cc0c3c013307c5004cc02e4013309b7004cc02dc01330c2b004cc02640e4900b9813e802e60ad600b9820a802e60bc200b982ee802e60b9a00b982e9802e6083600b9806a802e60d1a00b980ef802e6177600b9805c803e6089600f985eb803e612a200f9810f803e60bf202f4806ac09f401ab056b006ac05fc01ab02c5006ac03b401ab0bd7006ac045401ab0557040540316014e00c5811880316042200c5810680316040e00c5810580316042600c5802f80316010e00c580088031609ae00c580018031604fa00c582b58031600b600c5820a80316024e00c58501803160dd600c583778031614ea00c5830f8031609a200c5838380316102e00c58378803160dda00c58398803160dc600c582e6803160ba600c582e78031616c600c58222803160ec200c583b580316099600c584ff80316061e00c5805b80316018a00d585058035602fe00d5816280356058600d580768035617ae00d58612803560aa2080a8062c106c018b076b0062c27fc018b027d0062c15ac018b01df0062c2eec018b00b90062c16cc17ad) (ReplayFast.packedGroup 4 0x9982e6802660b9e009985b18026601aa0099826b802660d820099837f80266187e009982668026607e60099821c8026604fa009982b580266082a009980938026614ea009984078026609a2009983838026602420099810980266045a0099811e80266014a009983b58026613fe0099818780266109a0099842780266089e00998225802660172009985a7802660b320099804c8031613de00c5861580316103600c581e380316079e062c805cc162401730929005cc21ec0173055b005cc1d7401730203005cc170411f90099840b802660df60099850180266011e00998375802660dde009980088026601aa0099826b8026608720099830f802660ba6009980db802660996009982e6802660b9e009985b1802660d820099837f80266187e009982668026607e600998378802660dda0099839880266024e0099853a8026609a2009983838026600060099813e80266010e0099837180266141a0099805e80266042600998052802660ed6009984ff80266061e0099842680266089e0099842780266047a0099808e802660aea0099802d80266101e009982cc802660b3e009984f78026601c60099840d802660816009981e7802660c5a00998416802660c7e078a8043c205c010f06fb0043c280c010f008f0043c1bac010f06ef0043c0044010f00d50043c135c010f01b70043c1bfc010f00030043c09f4010f056b0043c016c010f04150043c1bc4010f06ed0043c1cc4010f06e30043c174c010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x998398802660dc60099850680266017a009982ba80266010e0099830f802660ba60099837d80266140600998047802660dd600998377802660022009980db802660996) (ReplayFast.packedGroup 0 0x99800180266102e00998378802660dda))))
def a15 : List (Nat × Nat) := [(8,0x2e8126079038817807401f), (47,0x63407f83841820bc04881c4082031), (67,0x2e8126079038814407401f), (76,0xa082e815809303c81c407401f), (83,0x1740930388144074011), (91,0x1d04c681c507f839019e0c104982440f207102080fc06001f), (106,0xd5e09303f817c0a801f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x766804cc10c401330817004cc1bc4013306ed004cc1cc4013306e3004cc280c013305cd004cc174c013305cf004cc2d8c013306fb004cc115c0133061f004cc29cc013304c9004cc050c01330bcd004cc26fc0133068d004cc283401330547004cc02d415ed008781168021e039e008780be8021e023a008785018021e0dd6008783778021e00220087859f8021e00060087802d8021e00fa008782468021e0ba60087840b8021e0de2008783768021e0e62008783718021e0dbe008783968021e0db20087853a8021e0c3e008782688021e0e0e0087837d8021e011e008782e68021e0b9e008785b18021e0b960087802f8021e010e0099839280266036e0099801580266013200b98081802e611ce00b98071802e6018a00b980ba802e60b4200b9829e802e6169e00b9801e81c4a0133048d004cc174c01330817004cc1bc4013306ed004cc1cc4013306e3004cc1b7c0133072d004cc1b640133007d004cc280c013306eb004cc1bec013305cd004cc173c01330b63004cc187c013304d1004cc1c1c013306ef004cc29d401330003004cc004401330b3f004cc08b4013301cf004cc017c01330087004cc1c940133002b004cc023c013301b7004cc05f40133011d004cc15ac01330127004cc1c8c0133080f004cc02e401330b4f004cc038401330171004cc05d4013305bf004cc1fec01330099038a40386000600e1820a80386024e00e18501803860dd600e183778038614ea00e1830f8038609a200e18383803860b9a00e182e9803860b9e00e185b180386102e00e18378803860dda00e18398803860df600e182f0803860bba00e1809a80386018a00e185eb80386085600e18615803860bf2081e805cc1234017305d3005cc205c017306f1005cc1bb401730731005cc1b8c017306df005cc1cb4017306d9005cc01f401730a03005cc1bac017306fb005cc1734017305cf005cc2d8c0173061f005cc134401730707005cc1bbc01730a75005cc000c01730011005cc2cfc0173022d005cc073c0173005f005cc021c01730725005cc00ac0173008f005cc06dc0173017d005cc04740173056b005cc105401730127005cc1c8c017305e1005cc1774017300b90070c18a401c307150070c054401c301750070c031401c30c2b0070c17e401c3042b040f40316091a00c582e980316102e00c58378803160dda00c58398803160dc600c5836f803160e5a00c5836c8031600fa00c58015803160df600c5850180316011e00c58375803160dde00c580db80316000600c5802d8031611ce00c5801f8038a01730817005cc1bac01730725005cc08b40173017d005cc1bbc01730a75005cc203c0173061f005cc174c0173062d005cc2f5c01730099005cc05cc01730171005cc052c017301310539402660b5a009982d980266015e009983e4802660752081a8043c1164010f04570043c116c009d005f80018017e00b6005f85018017e0dd6005f83778017e102e005f837d8017e011e005f84f08017e187e005f813f8017e0cd2005f84828017e101a005f80d18017e035609608027c0fc4009f008d0027c019c009f069f0027c1a34009f05cb0027c1864009f079b0027c1a9c009f061d0027c0e4c009f004f002fc0cc400bf032d002fc183c00bf060d002fc22bc00bf085b002fc0d7c10ed004f81c98013e07e2004f83538013e0ad6004f82268013e101e004f802f8013e109a004f80438013e009e084e8043c1784010f05db0043c09cc010f081b0043c1ecc010f03370043c0cd4010f08af0043c0f5c0bed005f82f08017e0bb6005f830c8017e0642005f81928017e0652005f82fb8017e10b6005f84578017e07b6093e8027c112c009f03f10027c1a9c009f061f0027c1874009f05cf0027c174c009f004f002fc18b400bf0941002fc18f400bf0635002fc247400bf074101b64013e101e004f82208013e0c86004f83d4802ba002300030008c15ac0023005b0008c1734002305d30008c173c00230b630008c280c002306eb0008c1bbc00230a750008c049c002307230008c203c002308170008c1bc4002306ed0008c1cc4002306e30008c1b7c0023061f0008c1344002307070008c1bec0023008f0008c09f4002300110027c10e4009f0c3f0027c06dc009f04cd0027c1bfc009f04cb0027c0354009f04d70027c0fcc009f06c10027c021c009f00990027c1084009f060b0027c017c009f00b70027c013c01730213005cc08b4017300a5005cc1dac017309ff005cc0c3c0173084d005cc213c0173044b005cc02e4018b04410062c190c018b075d0057402e60c3e00b982e9802e60c5a00b9838a802e60c7e00b9831a802e60b7200b985a3802e60cc200b980ef81a32016f05d3005bc15e4016f0577005bc206c016f0831059d4013e0ba6004f802f8013e0c3e004f83608013e07e6004f821c8013e04fa004f82b58013e022a004f8027802de0856084e802fc1b8c00bf06df002fc031c00bf005f05a04013e0896004f830f8013e0ba6004f83608013e07e6004f821c8013e04fa004f82b58013e082a004f83718013e0dbe004f808a8013e0856004f80768013e1856004f80788013e1816004f805b8013e009e00b98426802e602fe00b981e3802e6150a00b985a0802e60d1a00b98316802e60d9600b980ef802e60c8600b98537802e6015e00b981128033a0133061f004cc174c01330817004cc1bec01330a03004cc023c013306eb004cc1bbc01330011004cc06dc013304cb004cc1734013305cf004cc2d8c013300d5004cc135c013306c1004cc1bfc01330c3f004cc1334013303f3004cc10e401330003004cc09f40133056b004cc016c01330415004cc29d40133080f004cc1bc4013306ed004cc1cc4013306e3004cc1784013305dd004cc283401330575004cc02f401330099005cc045401730afd005cc10ac01730c2b005cc302c0173017f005cc21340173084f005cc26dc017303c7005cc1a340173044b005cc106c0173062d005cc077c01730547005cc190c017308ff005cc089c015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8783768021e0e62008783718021e0df60087822c8021e08ae008781f88021e010e00b9805c803c6099600f18033803c6011a00f18346803c6141a00f182ba803c60a8e00f1805a803c601c200f18539803c602860af68070c057c01c30161060b402e6086200b9811e802e6023e00b98501802e60dd600b98377802e614ea00b98407802e6102e00b98378802e60dda00b98398802e60dc600b9836f802e60b9a00b982e9802e60b9e00b985b1802e60df600b9822c802e608ae00b982e5802e60c3200b98012802e6016600b98266802e6168200b9805b802e605de00b9842d802e610b200b98221802e6013200b98217802e602ba00b9830a802e60fee00b981d4802e609aa00b98139802e60b92) (ReplayFast.packedGroup 2 0x5cc113401730a03005cc1bec01730457005cc205c01730a73005cc13240173042d005cc04fc01730141005cc1a94017308f5005cc0e3c017305c9026a4021e1406008783758021e0dde008780088021e167e008782e68021e0ba6008782e78021e16c6008783538021e02420087808f8021e00060087840b8021e0de2))))
def a16 : List (Nat × Nat) := [(8,0x17409303c81c407401f), (39,0x1d58e0617807f83c41c80e106783141820ba04981e409c041), (47,0xb0038017409303c814007401f), (67,0xa083fc1820ba04981e407401f), (76,0x12808003c41dc0c105d02c0126079028813008203a), (91,0x1d04ba00e1060824c08203d), (92,0x17808003841bc0d005d024c1000790288130074038), (98,0x8f02e812604f02380f807401f), (112,0x96014409a04501e00c005a029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12580478049609ae0125806a804960006012581338049601ea0125800880496167e012582e6804960ba6012582e78049616c60125830f80496087a0125810c804960c5a012581d480496024a01358476804d604aa01358098804d604b200b88098c280c026306eb0098c1bbc02630a750098c203c0263081b0098c004402630b3f0098c1bec026308170098c2d0c026303f70098c1bfc026309e10098c009400bd00b98001802e609ae00b98133802e601ea00b9840b802e60df600b98501802e6011e00b98375802e60dde00b9806a802e611da00b98129802e6049200b9800c802e6002200b9859f802e60ad600b9802d802e6082a00b9803e802e6091a00b982e9802e60de200b98376802e60e6200b98371802e60dbe00b98396802e60db200b982e6802e60b9e00b985b1802e608b200b9822b802e60c3a00b9830d802e6026200b98392802e610da00b98015802e6018a00b980b8802e602de00b98218802e6004a00b980ab802e6017204cc8098c15ac0263061f0098c172c026306190098c174c0263074b0098c1e6c0263086f0098c216c0263043f0098c1094026308f30098c155c022901258501804960dd6012583778049614ea01258407804961036012582e6804960ba6012582e78049616c60125830f80496087a012583168049607520125809380496102e01258378804960dda01258398804960df60125822c804960b960125830c8049603fa012584ec804960dfe012582658049613fe012585a1804960f360125816d8272200330a03000cc1bac003306ef000cc004400330b3f000cc000c00330127000cc29d40033080f000cc205c003306fb000cc023c003304d1000cc1234003305cd000cc174c003305cf000cc2d8c003306f1000cc1bb400330731000cc11640033061f000cc103c003305cb000cc18640033022d000cc08f400330251000cc0064024b04d70092c03d4024b02670092c0354024b00f90092c206c024b00fd0092c10f4024b02190092c18b4024b08ed0092c0ea4024b01fd0092c2764024b06ff0092c132c024b09ff0092c2d0c024b079b0092c0b6c139100fd8093803f6140600fd8375803f60dde00fd853a803f6102e00fd837d803f6011e00fd8268803f60b9a00fd82e9803f60b9e00fd85b1803f6147a00fd807d803f611d600fd8476803f6047200fd810d82d3a01f705cd007dc174c01f705cf007dc2d8c01f7061f007dc134401f70707007dc049c01f70a03007dc1bac01f706ef007dc29d401f70bd7007dc18a401f70a3d007dc203c01f7081b007dc205c01f706f1007dc1bb401f70731007dc1bec01f70459007dc172c01f70619007dc111401f701f9007dc276401f706ff007dc132c01f709ff007dc2d0c01f702db007dc2c9c01f708cf007dc1fdc0c2900f98133803e60ad600f982bc803e60b9200f98043803e6147a00f98599803e6046600f982dc8242a010f02190043c23b4010f05ad047940076147a001d852e800760466090a800cc08f4003301cf000cc280c003306eb000cc1bbc00330011000cc2cfc0033044d000cc000c003305cd000cc174c003305cf000cc2d8c003306fb000cc116400330817000cc172c00330619000cc1a9c00330087000cc1c0c003307bb000cc1e6c003300f9000cc017c003303ef000cc0e4c00330019000ec29cc003b04c9000ec10b4003b06a5000ec10dc003b038f000ec0d7c003b04d5000ec2d84003b07a7000ec15e4003b09ef000ec2104003b044f000ec18d411190019837d80066010e0019838180066039e0019807c8006600be001981c980066140600198375800660dde0019800880066167e001981f7800660b960019830c800660b9a001982e9800660b9e001985b18006608b2001983cd800660006001983dd800660d4e00198116800660ad6001980938006614ea0019830f8006609a200198383800660c3a00198217800660c2a0019800c8007609aa001d8361800760b92001d821a8007606a2001d84878007611ea001d8437800761316001d82d7800760d6e0bd6800cc1864003306fb000cc1164003305cd000cc174c003305cf000cc2d8c003305cb000cc10bc00330615000cc021c00330703000cc073c003300f9000cc017c00330393000cc280c003306eb000cc1bbc00330011000cc2cfc003303ef000cc1e6c003306ff000cc1a9c0033044d000cc000c00330415000cc205c003306f1000cc1bb400330731000cc1b8c003300fb000cc0064003b00fd000ec21bc003b098b000ec110c003b0a0d000ec15d4003900fd830d803f60fee00fd81cc803f6079e00fd8426803f6111a00fd817c82512003b042f000ec059c003b0121000ec187c003b05cb000ec1864003b05d3000ec23c4003b0437000ec22bc003b08ad000ec0ab4003b0351000ec2c9c003b098b000ec1094003b0a0d000ec1ed4003b0c17000ec2144003b09830505400660b9a001982e9800660b9e001985b1800660d4e0019840b800660de200198376800660e6200198371800660dbe001982048006612b600198547800660032001d800e803f6168200fd8249803f605ce0924807dc205c01f706fb007dc280c01f7008f007dc1bac01f706ef007dc06dc01f705cd007dc174c01f705cf007dc2d8c01f70a75007dc049c01f70723007dc187c01f704d1007dc1c1c01f7016d007dc053401f70069007dc1c5401f7042b007dc0f3c109900f982e5803e6140600f98375803e60dde00f98008803e6167e00f9830c803e60b9a00f982e9803e60b9e00f985b1803e60df600f9822c803e6010e00f98381803e60f3600f98001803e60f7600f9837f803e6047a00f98116803e6023600f982b5803e614ea00f98407803e6102e00f98378803e60dda00f98398803e60dc600f9836f803e608ae00f98012803e6016600f98266803e6168200f981f7803e6072600f9805c803e6085e00f980af803e602c200f980ae803e60c2a00f984e8803e614de00f98078803e6103600f98419803e6151e00f982bb826aa01e305790078c17240ecd) (ReplayFast.packedGroup 3 0xfb84ff803ee141600fb85a0803ee0fae0982805cc280c017306eb005cc1bbc01730011005cc2cfc017304d7005cc000c017300f5005cc099c01730817005cc1bec0173008f005cc035401730125005cc03f401730255005cc04c40173061d005cc1734017305d3005cc173c01730b63005cc187c017304d1005cc1c1c01730127005cc29d401730bd7005cc18a401730943005cc0964017300fb005cc203c0173081b005cc00640173056b005cc016c017306f1005cc1bb401730731005cc1784017305dd005cc02e4026b095f009ac112c026b021d009ac2b34026b09e9009ac19f4026b063b009ac18dc10e101258501804960dd6012583778049614ea012584078049610360125840b804960df6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb982b5802e600b600b9853a802e6101e00b98378802e60dda00b98398802e60dc600b9836f802e60b9a00b982e9802e60b9e00b985b1802e608b200b9830f802e60b9600b9830c802e6103600b98092802e601fa00b9812a802e6026200b9805c802ee076200bb81d9802ee0c2a00bb8506802ee0aea00bb808a802ee015200bb805a802ee0176) (ReplayFast.packedGroup 1 0xb9840b802e60df600b98501802e6011e00b98375802e60dde00b9826b802e601aa00b98001802e604ce00b9807a802e6003200b98008802e6167e))))
def a17 : List (Nat × Nat) := [(12,0x2820ba04981e407401f), (14,0x75638185f01c808003f81f40e8072033019009a03c), (67,0x2fc17804001fc0f2074033817807c038), (92,0x3f817409303e01e407401f), (120,0x5f010007d03c81b00b8041), (124,0x38185f82f817807201fc0fa07903901900bc05402080f8044012), (126,0xbf03c417409304001fc0f8079033017807c03a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99804c8043e06fe010f81bc8185201f706a7007dc116401f7061f007dc178401f705dd007dc172c01f70619007dc174c01f703e7007dc049401f7079b007dc1c0c01f705f9007dc207c01f7062d007dc0ea401f70871007dc0d541081005f85018017e0dd6005f83778017e0022005f859f8017e0b9a005f82e98017e0b9e005f85b18017e0172005f83538017e0032005f80018017e0ad6005f802d8017e14ea005f84078017e0df6005f822c8017e0b96005f830c8017e00be00fb8381803ee021e00fb8345803ee0f3600fb82bc803ee0aea00fb8212803ee103600fb84928124a00bf0a03002fc1bac00bf06ef002fc004400bf0b3f002fc173400bf05d3002fc173c00bf0b63002fc02e400bf06a7002fc006400bf0003002fc15ac00bf005b002fc29d400bf080f002fc205c00bf06f1002fc1bb400bf0731002fc1b8c00bf06df002fc1bec00bf0459002fc0fc400bf00fb002fc206c00bf00c5002fc049400bf005f0098c02dc026300bb008a40316084a00c5817280316022a00c582ba8283200bf0817002fc1bec00bf0a03002fc023c00bf06eb002fc1bbc00bf09e1002fc30fc00bf0011002fc2cfc00bf0003002fc016c00bf007d002fc123400bf05d3002fc1bc400bf06ed002fc1cc400bf06e3002fc1b7c00bf072d002fc1b6400bf05cd002fc173c00bf0b63002fc116400bf05cb002fc186400bf0431002fc1e6c00bf005f0062c1c94018b01c90062c0754018b002b0062c0314026308e70098c038c026301750098c14f4026305a10098c1c4c0263003d05a7404960b960125830c8049610b60125842c804960762012581d4804960fee0614807dc280c01f706eb007dc1bbc01f70011007dc2cfc01f700b9007dc0fc401f705cd007dc174c01f705cf007dc2d8c01f706a7007dc006401f70003007dc15ac01f7044d007dc016c01f70817007dc1bec01f7008f007dc1bc401f706ed007dc1cc401f706e3007dc116401f70451007dc15e401f706a3007dc045401f70425007dc02b401f709ff007dc0c3c01f700bb007dc278401f70c3f004c402ee084a00bb830f802ee0b9600bb830c802ee0ba600bb805d803ee0c2a00fb81bc803ee137e00fb85e6803ee141a00fb805a81a3201770425005dc0dfc0177085b005dc2164017703a5005dc1fdc0177068d005dc0eb4017700b5050640266140600998375802660dde0099800880266167e0099805c8026607e2009982e6802660ba6009982e78026616c600998353802660df60099822c802660bba009982ed8026613c20099804c802ee086a00bb80d1802ee034e00bb8263802ee08ca00bb8301802ee10ca00bb81a9802ee069e0858804cc280c013306eb004cc1bbc013309e1004cc004401330b3f004cc02e4013303f1004cc1734013305d3004cc173c01330b63004cc1a9c01330003004cc016c01330415004cc29d40133061f004cc134401330707004cc1bec01330459004cc02ec013300fb004cc089c0133022f004cc026400bd00fb82e4803ee0ad600fb830f803ee0c3a00fb830d803ee0b9600fb830c803ee0ba600fb85b3803ee11ea00fb8225803ee087e00fb8427803ee164e0746805dc17240177056b005dc06bc01770903005dc1dd40177022f005dc08fc017708f5005dc03c4017705af052e402e6003200b98501802e60dd600b98377802e6002200b9859f802e6000600b982b5802e6089a00b9802d802e6102e00b98378802e60dda00b98398802e60dc600b9836f802e60df600b98047802e608b200b9822b802e60ba600b9826b802e601ea00b98133802e601aa00b9805c802ee08a200bb82bc802ee0b9200bb8087802ee017600fb8199803ee067200fb8201803ee036a00fb83f4803ee13c200fb8537803ee151e00fb80d3803ee0a8200fb84d7803ee160e00fb860d82582017705d3005dc280c017706eb005dc1bbc01770011005dc2cfc0177061f005dc1734017705cf005dc2d8c01770817005dc1bc4017706ed005dc1cc401770003005dc1134017700b9005dc1144017706a3005dc135c017700f5005dc00640177005b005dc099c0177056b005dc15e40177010f005dc0454017700ad005dc27fc017707d7005dc1094017705c9005dc1bec0177008f005dc035401770459005dc172c01770619005dc02ec01f7085b007dc21c401f70431007dc10fc01f70355007dc1c4401f70615007dc0de401f709e1007dc068c163100ad840b802b60de200ad8376802b60e6200ad8371802b60bc200ad82ed802b6015a00fb8054803ee141600fb8249803ee0c0200fb82f3803ee0c1605f6805dc205c017706f1005dc1bb401770731005dc1b8c017705cd005dc174c017705cf005dc2d8c0177061f005dc02ec01f7074b007dc1f5c01f703bd007dc190401f709ff007dc229401f700ad007dc02a401f7063b007dc282c01f70b470249402ee084a00bb826b802ee04ce00bb82e6802ee0ba600bb82e7802ee16c600bb8501802ee0dd600bb8377802ee14ea00bb8093802ee0e4600bb830f802ee09a200bb8383802ee102e00bb837d802ee011e00bb8378802ee0dda00bb8398802ee0dc600bb822c802ee017600fb8092803ee01f6013181ae804c6137e013185e6804c6141a0131805a81a32024b02670092c205c024b06f10092c1bb4024b07310092c1b8c024b05cd0092c174c024b05cf0092c2d8c024b06fb0092c1164024b061f0092c10f4024b02190092c18b4024b08ed0092c0eb4024b01fd0092c2834024b04cb0092c02d4024b00670505403ee08a200fb826b803ee024e00fb8501803ee0dd600fb8377803ee14ea00fb830f803ee09a200fb8383803ee0b9a00fb82e9803ee0b9e00fb85b1803ee0df600fb822c803ee17ae00fb8522803ee0d6e00fb80468132a01770443005dc172401770579005dc099c0177056b005dc172c01770619005dc09640177025b005dc242c01770235005dc08cc01770b4f005dc1c540177021b005dc0eac017707c9005dc2d9c01770615005dc10fc0177080d005dc0dfc10b1) (ReplayFast.packedGroup 3 0x10f85a08043e0d8a010f84018043e059e010f8164818b201ff042b007fc028401ff068d007fc1a9c01ff06e3007fc187c01ff05e1007fc177401ff05d3007fc0fc401ff00ff0087c17e4021f09b70087c216c021f08590087c2b34021f081f0087c106c021f043f0087c112c021f062d0087c2eb4021f03ad0087c151c14190099837d802660b9a009982e9802660b9e009985b180266089a00998501802660dd6009983778026600220099859f8026601720099802f8026608560099800180266082a0099840b802660de200998376802660e6200998615802661816009980768026601420099807d8026609aa009980478026608b2009982e5802660c32009983cd802660e060099839280266036e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x998215802660142009983468026618560099805c80266003200998501802660dd6009983778026600220099859f802660ad6009982268026600b600998371802660dbe009982e6802660b9e009985b1802660df60099830f8026601f60099826a802660af2009982e480266013200ff807f8043e0e06010f80868043e016a010f80608043e0926) (ReplayFast.packedGroup 1 0x99840b802660de200998376802660e620099800180266082a009982e98026600be009986058026601da))))
def a18 : List (Nat × Nat) := [(47,0x2e812608003c80f807401f), (76,0x2e816009304001e407401f), (86,0x7a030417409302080e806202f), (92,0x1fc0ba04981e407401f), (93,0x17e02000f107703901c20c5060824c082031), (98,0xbf0140078830416208002080f8070020), (125,0x7141fe0fd07c03c41c80be05b82c0150093), (146,0x10007e83c41dc0e40680314160093)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x707004cc1bec0133008f004cc1734013305cf004cc2d8c01330459004cc172c01330619004cc0264014706ff0051c1c0c014701b70051c00ac0147074b0051c1e6c01470afb0051c02a4014704d50051c1154014703fd0051c0fac014709e10051c135c014700250051c03d4014707570051c010c01470a690051c2a04169d00998501802660dd6009983778026614ea00998524802660022009983868026600060099802d8026600fa00998246802660ba60099840b802660de200998376802660e6200998371802660dbe00998396802660db20099837d80266011e009982e6802660b9e009985b18026608b2009982e5802660c32009983028026607fe0099804c8028e014600ad83cd802b600be00ad8392802b609aa00ad80db802b6005600ad82bc802b6015a00ff807f804360c2a010d82648043616de010d81aa80436069a010d84f08043610e2010d842b80436035e010d8490804360886010d822480436047e0766807fc10c401ff06eb007fc1bbc01ff0817007fc023c01ff05d3007fc10bc01ff0379007fc0d9401ff037d007fc29cc01ff09e1007fc263401ff0b41007fc30ec01ff068d007fc070c173d00ad8246802b60ba600ad840b802b60de200ad8376802b60e6200ad8371802b60dbe00ad8396802b60db200ad803e802b6140600ad8375802b60b9600ad830c802b60b9a00ad82e7802b616c600ad837d802b608b200ad83cd802b60e4a00ad8015802b6011e00ad8377802b6036e00ad8218802b614ea00ad8524802b6002200ad8386802b6000600ad802d802b6082a00ad822b802b60c3e00ad8222802b60fae00ad8605802b600d200ad8056803fe0e2200ff830a803fe06f200ff81be803fe13c200ff85a0803fe0fe60c388056c0e0c015b0b690056c1fcc022900a385018028e0dd600a383778028e14ea00a385248028e002200a383868028e07fe00a382e68028e0ba600a382e78028e16c600a3837d8028e08b200a380548028e0d4e00a380518135a0153061f0054c172c015306190054c174c015308590054c1f7c015303a1030a4028e102e00a3837d8028e140600a380478028e0dd600a383778028e01aa00a380018028e01ea00a3822c8028e0b9a00a382e98028e0b9e00a385b18028e14ea00a385248028e002200a383868028e01da00a3826a8028e0af200a3804c8028e07fe00a380938028e0e4600a3803e8028e091a00a383788028e0dda00a383988028e0dc600a3836f8028e0e5a00a3836c8028e0c3e00a382688028e0e0e00a383a58028e0fae00a383928028e005600a380568028e089200a38051802a60e2a00a98523802a6046600a98586802a610ba00a9812d802a60886090a8051c17cc014705f10051c27fc014704450051c0ffc014706050051c1b8c014705cd0051c103c014706290051c19040147064b0051c21740147083b0051c10fc014703a30051c0f3401470a0d0051c1a34014709530051c27a4014700a90051c2cd4014700a305b2402b6091a00ad82e9802b6102e00ad8378802b60dda00ad8398802b60dc600ad836f802b60e5a00ad836c802b600fa00ad8501802b60dd600ad82e6802b60b9e00ad85b1802b60c3e00ad83a5802b60e4a00ad8015802b60fae00ad84ff802b6088a00ad8001802b60df600ad822c802b60dde00ad853a802b6149200ad8008802b60e1a00ad8076802b609aa00ad82bc802b6013200ad81ff802b600b600ad8093802b609a200ad8383802b6015a00ff807f804360c52010d83208043617ae010d842e804360746010d8346804360ace010d803b80436022a010d80918241a01ff03ff007fc181401ff061f007fc174c01ff062d007fc291c01ff0639044b403b607fe00ed8302803b60c3e00ed830e803b60ba600ed8329803b60c1e00ed8092803b60d4e00ed805c803b6111200ed81d4803b6077a00ed8316803b60c720988805cc1924128500998501802660dd6009983778026614ea00998524802660022009983868026607fe0099830280266000600998407802660b9a009982e9802660b9e009985b1802660df60099822c802660b960099830c80266013200b9805c803b6103600ed8329803b60c1e00ed8092803b60d4e00ed826b803b604da00ed8266803b6123600ed830a803b6071e0912805cc026401730a03005cc1bac017306ef005cc29d401730a49005cc00440173070d005cc0ffc01730605005cc000c017305cd005cc174c017305cf005cc2d8c017306fb005cc11640173061f005cc172c01730619005cc09e401730261005cc1334017304d7005cc246c017306a7005cc1f7c0c2900998501802660dd6009983778026614ea0099852480266002200998386802660c0a00998001802660b9a009982e9802660b9e009985b1802660df60099822c802660b960099830c8026600be0099826a8026604f200998266802661236009981bc8185200bf03ff002fc172c00bf0619002fc194c00bf060f002fc006400bf0615002fc0d5400bf034d04ae4006606b609128008c000c0023005b0008c280c002306eb0008c1bbc00230a750008c203c002308170008c1bc4002306ed0008c1cc4002306e30008c1b7c002305cd0008c174c002305cf0008c2d8c002306fb0008c1164002305cb0008c18640023056b0008c004400330b3f000cc02e4003306a7000cc006400bf0455002fc1eec00bf0273002fc09fc00bf081b002fc133400bf0831002fc2a3c00bf0023002fc049400bf037f002fc0de40c29002383718008e0dbe0023822c8008e0ba6002381758008e064a0023816d8008e05de002381728008e066e0023819a8008e0d1a002384ff8008e0212002385a08008e141a002380298008e180a002380118017e14de005f800482ef200330019002fc280c00bf06eb002fc1bbc00bf0011002fc2cfc00bf0003002fc15ac00bf005b002fc105400bf0817002fc1bc400bf06ed002fc1cc400bf06e3002fc174c00bf005f004cc302c013300990076c109401db02db0076c0b5401db010d0076c15d41419) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b80158006e1406001b80478006e0dd6001b83778006e036e001b83818006e0132001b82128006e14ea001b85248006e0022001b83868006e0006001b802d8006e082a001b80938006e0c3e001b82688006e0e0e001b82e68006e0b9e001b85b18006e0146001b826b8006e01fe001b83458006e022e001b80348006e0e9a001b84ff8006e14c2001b816a8006e05ba001b83468006e141a001b85a08006e173e001b84658006e00360960807fc174c01ff042b007fc30ac01ff05ff05f7402b60df600ad837f802b6140600ad8375802b60dde00ad853a802b6149200ad8008802b60e1a00ad8001802b600b600ad820a802b6102e00ad8378802b60dda00ad8398802b60ba600ad8012802b6014600ad826b802b6015a00ff8215803fe185600ff82ff82fba015b08170056c1bfc015b00250056c023c015b06eb0056c1bbc015b01b70056c1a2c015b09390056c073c015b01af0056c30f414e500a3840b8028e0df600a385018028e011e00a383758028e0dde00a3837f8028e036e00a380018028e00b600a380938028e14ea00a3830f8028e09a200a383838028e0b9a00a382e98028e0b9e00a385b18028e01ea00a383ab8028e00d2068a804cc280c013306eb004cc1bbc01330a75004cc292401330011004cc1c3401330003004cc016c01330127004cc01f40133048d004cc174c01330817004cc1bc4013306ed004cc1cc4013306e3004cc1b7c0133072d004cc1b640133061f004cc13440133) (ReplayFast.packedGroup 1 0x6e091a001b82e98006e102e001b83788006e0dda001b83988006e0dc6001b836f8006e0e5a001b836c8006e00fa001b837d8006e0dfe))))
def a19 : List (Nat × Nat) := [(8,0xba04981e407401f), (12,0x8003f41e80f1068833418a0bc), (13,0xf10708300174093040014007401f), (17,0x18d038a0f106082c412604101c008003e01d), (47,0x7e83e41e20e40688314182093), (76,0x1e20ba058024c07401f), (84,0x10007c83c41dc0e40680314160093), (86,0xc005d024c10007d03080e806001f), (92,0xfe07d83bc1b40ba), (118,0x1fa0f907883901a00c506082e8160093), (127,0x18d01fe0f904f024c08203f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358524800d6002200358386800d600060035802d800d6101e00358378800d60dda00358398800d60dc60035836f800d60bba003582e6800d60b96003582e9800d60d160035822a800d604ee00358140800d6103600358266800d60ca60035801a8022e0226008b82148022e0aee008b82ba8022e1676008b82498022e1396008b84198022e0722008b85368022e13ae008b82638022e1146008b841f8022e070e008b81b98022e12320ac0801ac000c006b0a03001ac1bac006b06ef001ac006c006b0b3f001ac0a04006b04cd001ac29d4006b080f001ac09dc006b081b001ac09ac006b04d7001ac2924006b0011001ac1c34006b0817001ac1bc4006b06ed001ac1cc4006b055f001ac15a4006b0a01001ac1194006b038905154006e0006001b802d8006e0b9a001b82e98006e0b9e001b85b18006e102e001b83788006e0dda001b83988006e0df6001b830f8006e0132001b80118006e0e06001b83a58006a004706e30011c1b7c004705d30011c0bac004702ef0011c0cb4004702e50011c0cdc0047068d0011c0a6c004705670011c008c151d001b804c8006e084a001b80248006e1406001b83758006e0dde001b853a8006e1492001b80088006e0e1a001b80018006e00b6001b803e8006e101e001b82468006e0ba6001b840b8006e0de2001b83768006e0e62001b83718006e0dbe001b83968006e0db2001b837d8006e011e001b82e68006e0b9e001b85b18006e08b2001b82e58006e0c32001b837f8006e0e06001b80db8006e0056001b83cd8006e00360035822a800d6006a008b826b8022e04c2008b81368022e1036008b82668022e0ca6008b85b58022e151e008b82bb8022e00ee008b808e8022e1486008b82b38022e16d2008b85058022e0c2a008b81d881e9a00ef0049003bc000c00ef005b003bc01f400ef048d003bc174c00ef0817003bc1bc400ef06ed003bc1cc400ef06e3003bc1b7c00ef072d003bc1b6400ef0a03003bc1bac00ef06ef003bc1bec00ef008f003bc239c00ef003d0071400d600920035800d800d608aa003582e5800d60c32003582e6800d60ba6003582e7800d616c60035837d800d608b200358381800d60f3600358246800d6102e00358378800d60dda00358398800d60dc60035836f800d60e5a0035836c800d600fa0035837f800d6005600358501800d6011e00358375800d60dde003580db800d6013200358212800d614ea00358524800d6002200358386800d600060035802d800d6006a00778547801de0aee00778025801de02260077808e801de11ce0077801e8038a009706e30025c187c009705cb0025c1864009704270025c157c009705670025c2da400970a010025c282c009706150025c0f0c009707a70025c0eac0097076d04f4400d600920035800d800d608aa003582e5800d60c32003582e6800d60ba6003582e7800d616c60035837d800d608b200358381800d60f360035804c800d6084a00358501800d60dd600358377800d614ea00358524800d6002200358386800d600060035802d800d6101e00358246800d6102e00358378800d60dda00358398800d60dc60035836f800d60e5a0035801a8012e023a004b8025801de1036007784e5801de098e007785b4801de074200778089801de1316007782ba82832009700490025c280c009706eb0025c1bbc00970a750025c2924009700110025c1c34009700030025c016c009705dd0025c15e4009702790025c044c009704cd0025c15a400970a6d0232400d600920035800d800d6091a003582e9800d6102e00358378800d60dda00358398800d60dc60035836f800d60e5a0035836c800d600fa0035837d800d60dfe00358015800d6140600358047800d60dd600358377800d6036e0035853a800d6149200358008800d60e1a00358001800d600b60035820a800d60bba003582e7800d60b9a003582e5800d611ce00358071800d600ee0035826a800d604f200358266800d614da00358537800d60fba0035801a8012e169e004b802581c4a00ef0049003bc006c00ef0455003bc172c00ef0619003bc173400ef05d3003bc173c00ef0b63003bc1bec00ef0459003bc1c0c00ef079b003bc123400ef0817003bc1bc400ef06ed003bc1cc400ef06e3003bc1b7c00ef072d003bc1b6400ef007d003bc1bfc00ef002b003bc280c00ef008f003bc1bac00ef06ef003bc06dc00ef0a75003bc292400ef0011003bc1c3400ef0003003bc187c00ef09cb003bc131c00ef03a1003bc21bc00ef0963003bc0ea400ef0a01003bc18b400ef0b73003bc0f0400ef0465003bc181c158500498501801260dd6004983778012614ea00498524801260022004983868012600060049820a80126102e00498378801260dda004983988012601ea0049807f8135a00370a03000dc1bac003706ef000dc29d400370a49000dc00440037070d000dc203c0037001b0024c206c009306530024c1234009305d30024c205c009306f10024c1bb4009307310024c1b8c009306df0024c1cb4009306d90024c01f4009306fb0024c1bfc0093002b0024c023c009301b70024c0264009304250024c000c0093005b0024c115c0093068b0024c0474009308e70024c038c0093003d0024c2cec009306110024c2dac009309cb0024c2784009309610024c0094009309390024c30d4009304370024c1a241681003d82e7800f60b9a003d82e5800f6008a003d8024800f60e26003d801e82d3a0037048d000dc174c00370817000dc1bc4003706ed000dc1cc4003706e3000dc1b7c0037072d000dc1b640037007d000dc1bec003706ff000dc00ac00370703000dc026400370425000dc000c0037005b000dc105400370127000dc280c003706eb000dc1bbc00370a75000dc1344003705cd000dc173c00370b63000dc15e4003700ad000dc13340037001b003bc02cc00ef0169003bc2d0400ef02dd003bc0bb400ef02e7003bc27fc00ef0c0b003bc1a3400ef0a0d003bc2c8c00ef0567003bc01dc01170b2d0045c022c1479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x358505800d60926003585a0800d60bce003584f5800d618ae00358329800d6181e06148017c280c005f06eb0017c1bbc005f001b0017c2cfc005f00490017c000c005f08170017c1bc4005f06ed0017c1cc4005f06e30017c1b7c005f06fb0017c023c005f05d30017c1bfc005f01b70017c00d4005f00b10017c030c005f00bd0017c031c005f00c90017c27fc005f0a0b0017c124c005f0b410017c00bc00d305e70034c157c00d305690034c280400d304650034c0a1411810035840b800d60df600358501800d6011e00358375800d60dde0035837f800d6036e00358024800d60c3e00358268800d60e0e00358093800d614ea0035800d800d6167e003583b0800d6026600358034800d60e06) (ReplayFast.packedGroup 2 0xd6005e00358501800d60dd600358377800d600360035859f800d614ea00358524800d6002200358386800d600060035840b800d60de200358376800d60e6200358371800d60dbe003582e6800d60ba6003582e7800d616c60035837d800d608b20035830f800d60b960035830c800d6016200358061800d6017a00358063800d613fe))))
def a20 : List (Nat × Nat) := [(13,0xf105d024c07401f), (17,0x6340e283c41820b1049810404001f), (23,0xc005d024c07401f), (26,0xba04980e806201f), (30,0x6af2bf024c0a801f00e806c02e004), (36,0xba04980fc07401f), (37,0x6342d304001fe0f907883b81c80d0062824c082039), (59,0x8f02e812605e01d007c03a00e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5836f800160bba000582ed80016080a000580028003e001e00298232800a61026087e8002c174c000b08170002c1bc4000b06ed0002c1cc4000b06e30002c1b7c000b00030002c15dc000b000d0002c2d04000b00170002c1a34000b05670002c00d4000b002f0002c0124000b005b0002c01f4000b048d0002c1cb4000b06d90002c1bec000b05cf0002c1734000b05cb0002c131c000b09610002c0084000b05410002c0014005307130014c0114005309a90014c01540053011b0014c038c005301150014c00a4006f008b04ff40086102e00218378800860dda00218398800860dc60021836f8008608ca0021840982732001b00170006c1a34001b0a030006c1bac001b06ef0006c29d4001b0a490006c0044001b070d0006c00bc001b06050006c1774001b05db0006c0084001b04050006c0024001b000d001bc1194006f04c7001bc0e2c10c900218246800860ba60021840b800860de200218376800860e6200218371800860dbe00218396800860db20021803e80086003e00218501800860dd6002183778008600360021859f80086014e0021800180086002e00218346800860ace0021853a80086149200218008800860e1a00218017800860c0a002182ed8008600b60021801a80086189600218329800860bc200218307800860bee0021820c8008600920021846880086022e00218041800860d92002185c78008611f20021826680086098e0021821f825f2003f05cf000fc1734003f05cb000fc007c0043002103894005e1406001783758005e0dde0017853a8005e1492001780088005e0e1a001780178005e0c0a001782ed8005e00060017802d8005e00360017801a8005e1896001783298005e0bc2001783078005e0bee0017820c8005e07ea0017859f8005e091a001782e98005e102e001783788005e0dda001783988005e0dc60017836f8005e0e5a0017836c8005e0df60017822b8005e0bce001785068005e006e001785a08005e014e0017803b8005e13fe001780bf8005e0102001785478005e002e0093804c8024e022e009380498026e15fa009b85c48026e0502009b82218026e03de009b82668026e1146009b81c781322013308cb004cc230c0133001f04ed4020600060081840b802060de200818376802060e62008180178020600ee008184ff8020602fe008182af802060ba600818371802060dbe0081801b80206168200818501802060dd6008183778020614ea0081852480206002200818386802060c0a008182ed8020600b60081800d80206006a00818625802060ca6008182f0802060c1e008182fb802060bce00818506802060aea0081820c80206167e00818024802061062008184e58020613c2008184b0802060502008180f7802060d9a00818090829aa00ef0a03003bc1bac00ef06ef003bc006c00ef0b3f003bc174c00ef0817003bc1bc400ef06ed003bc1cc400ef06e3003bc1b7c00ef0037003bc2d0400ef00a7003bc29d400ef0a49003bc004400ef070d003bc00bc00ef0605003bc176c00ef0003003bc016c00ef0035003bc312c00ef0653003bc178400ef060f003bc17dc00ef05e7003bc283400ef0419003bc012400ef0127003bc01f400ef048d003bc1cb400ef06d9003bc187c00ef04d1003bc1c1c00ef05cd003bc173c00ef0b63003bc1dac00ef002d003bc01dc01030b3b0040c20c4010309cb0040c2784010304c70040c2584010302810040c2da41865007782e5801de0b9a007782e7801de0846007785e3801de0e260077800b801de119600778049801de0136007785c4801de18920077804081d6a006f0817001bc1bc4006f06ed001bc1cc4006f06e3001bc280c006f06eb001bc1bbc006f0a75001bc2924006f0011001bc1c34006f002f001bc1814006f05db001bc000c006f005b001bc006c006f0035001bc312c006f0653001bc1784006f060f001bc17dc006f05e7001bc2834006f03f5001bc2cfc006f0049001bc049c006f007d001bc1234006f05d3001bc1b7c006f072d001bc1b64006f061f001bc1344006f0707001bc103c006f02e9001bc01a4006f0a6f001bc0264006f0569001bc27fc006f076b001bc00b4006f0077001bc09ac006f0281001bc135c006f04cd001bc04b4006f0831001bc2cd4006f0037004ec2a3c013b009d0548401de091a007782e9801de102e00778378801de0dda00778398801de0dc60077836f801de0e5a0077836c801de00fa007784ff801de005a00778501801de0dd600778377801de00360077859f801de024e0077853a801de0c3e00778268801de0e0e007783b5801de0006007782ba801de00b600778017801de149200778008801de0e1a0077801a801de189600778302801de00920077837d801de011e007782e6801de0b9e007785b1801de081e0077808a801de023a00778091801de014600778266801de106200778547801de00ee00ad859a802b601aa00ad80968135a005b05cf0016c1734005b05cb0016c00a4005b002d03894028e042600a383758028e0dde00a3853a8028e102e00a380478028e08ae00a3861f8028e178a00a385398028e032a07da804cc174c01330817004cc1bc4013306ed004cc1cc4013306e3004cc1b7c0133002f004cc01a401330a6f004cc0ba401330a03004cc1bac013306ef004cc29d401330a49004cc00440133070d004cc1814013305db004cc000c0133005b004cc006c01330035004cc312c01330653004cc17840133060f004cc17dc013305e7004cc2834013303f5004cc2cfc013306fb004cc023c0133017f004cc00dc0133008b004cc2bf401330119004cc073c01330a91004cc2cec01330831004cc272c01330689004cc278401330961004cc10dc01330c3f004cc06440cd1008b80178022e0006008b802d8022e0036008b85018022e0dd6008b83778022e14ea008b85248022e0022008b83868022e006a008b86258022e0c1e008b83028022e167e008b81358022e0502008b826b8022e124e04cc8034c177400d305db0034c0af40cb5) (ReplayFast.packedGroup 3 0x298307800a60bb6002982f0800a60bee0029820c800a6002e00298346800a60d3e002982bb800a6102e00298378800a60dda00298398800a60dc60029836f800a6001a002985a0800a605c600298002800a6001e00298263800a61176002982b3800a6022a00298364800a604d600298266800a609ae00298572800a60582002981c3800a60702002981f28289a001f05670007c172c001f06190007c10b4001f01e10007c1854001f08f90007c0edc001f011f0007c092c001f06c904f0400160006000582bb80016001a0005800b800160d1a00058501800160dd6000583778001614ea000585248001600220005838680016005e0005830280016102e00058378800160dda00058398800160dc6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x298001800a600b60029800d800a6006a00298625800a607ea00298302800a60ca60029837d800a608b2002982e6800a60ba6002982e7800a616c600298024800a6167e) (ReplayFast.packedGroup 0 0x298501800a60dd600298377800a614ea00298524800a6002200298386800a6005e))))
def a21 : List (Nat × Nat) := [(2,0x17409301d007c03a009), (6,0x17409301e00e803e011), (7,0x35784001fa0e406282f01600ad04982440e204902080f80780300148090040008), (11,0xba054824c07401f), (15,0xafc09300f804401e004), (16,0x3241820ba04980e8030010), (20,0x2800ba04980e803e01d), (22,0xafc093017807c01e004), (52,0xc10548264126091), (76,0xafc110049814008a030010007c02200c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x582e980016102e00058378800160dda00058398800160dc60005836f800160df60005822c800160bba0005830c800160b9a000582e78001616c6000582e58001600060005859e800160562000582c0800160c2a000585ae8001614de000582b6800160bb6000582ef800160c1a0005845380016081200058501800160dd6000583778001616820005814d800160012000580028003e167e000f80068003e09aa000f83f48003e0af2000f82018003e0d0a000f80468003e09ae000f83928003e04c2000f85188003e022e01148006c0ac4001b060d0006c0a6c001b02e50006c1864001b05cb0006c1604001b06150006c0fe4001b06870006c0ecc001b008d0006c0034001f085b0007c0d5410e1000d830f800360c3a000d830d800360bba000d82e7800360b9a000d82ef800360ba6000d8353800360fae000d83c280036116a08468002c174c000b08170002c1bc4000b06ed0002c1cc4000b06e30002c1b7c000b06fb0002c1164000b05dd0002c1864000b05cd0002c173c000b0b630002c172c000b00030002c2cf4000b02b10002c1604000b06150002c2d74000b0a6f0002c0024000b056d0002c176c000b05df0002c1834000b08a70002c1024000b06a10002c10dc000b0a030002c1bac000b06ef0002c29d4000b0a490002c203c000b00a70002c0704000b01170002c020c000b01c30002c26f4000b081b0002c1a1c000b09e10002c0a04000b09010002c1b24000b04350002c069c000b05530002c1c34000b08f90002c10fc12b90003803e8000e1406000383758000e0dde0003853a8000e1492000382468000e0ba60003840b8000e0de2000383768000e0e62000383718000e0dbe000383968000e0db2000382e68000e0b9e000385b18000e0df60003822c8000e0bc2000382ee8000e0bb6000382e58000e0c32000380018001600b600058008800160e1a000580248001600360005859f80016005e0005830280016006a000586258001608a200058329800160c1e000582fb8001608320005800b800160d1a0005834f80016000a000d859d80036172e000d84188003612d2000d830a800360992000d84f0800361682000d85ae800360326000d814080036003e000d8537800361796000d800480036087e000d85ec80036086a095c8002c000c000b00170002c1a34000b05670002c1734000b05d30002c173c000b0b630002c280c000b06eb0002c1bbc000b0a750002c2924000b00110002c1c34000b002f0002c1814000b05db0002c016c000b001b0002c00d4000b0c4b0002c194c000b05e10002c183c000b05f70002c1a7c000b04190002c0fd4000b0b3f0002c0124000b007d0002c1234000b08170002c1bc4000b06ed0002c1cc4000b06e30002c1b7c000b072d0002c1b64000b06fb0002c023c000b04590002c15dc000b000d0002c2d04000b02e30002c0014001f000f0014c131c005309610014c0084005305410014c00a4006f011b001bc0464006f09a9001bc00f41189) (ReplayFast.packedGroup 4 0x98377800260dc60009836f800260c3a0009830d800260ba6000983438002613c2000983c280026004a000981f480026146a000985a080026053200098152831aa000b05d30002c205c000b06f10002c1bb4000b07310002c1b8c000b06df0002c2cec000b06fb0002c1164000b05dd0002c1864000b05cd0002c173c000b0b630002c172c000b00030002c2cf4000b02b10002c1604000b06150002c2d74000b0a6f0002c15b4000b05db0002c177c000b060d0002c229c000b04090002c1a84000b04370002c1324000b0a030002c1bac000b06ef0002c0014001309690004c2834001305750004c151c001300090008c1a1c002309e10008c003c00230b3f0008c07bc002306c90008c048411ed000f83758003e0dde000f853a8003e101e000f822c8003e102e000f830f8003e0ba6000f81c18003e05de000f81fc8003e01da000f80928003e0fda000f83a58003e034e000f813f8003e0e4a000f808a8003e004a000f80e782402001308170004c1bc4001306ed0004c1cc4001306e30004c1b7c001305d30004c2cec001300050004c25a400130a0d0004c15d40013040d0004c1bec001304590004c1774001306190004c1734001305cf0004c2d8c001305cb0004c000c00130b3d0004c0ac4001305810004c185400130b5d0004c29bc0013056d0004c176c001305df0004c1834001308a70004c1024001304c90004c135400130c410004c307c001306850004c0484001304d70004c09840229))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9840b800260de200098376800260e6200098371800260dbe000982e980026016a00098060800260926000984b482d02000b08170002c1bc4000b06ed0002c1cc4000b06e30002c1b7c000b05d30002c2cec000b060d0002c000c000b0b3d0002c0ac4000b06a10002c280c000b06fb0002c1774000b05df0002c00140013042b0004c21240013065d0004c0024002307e90008c1a14002303950008c135c00230bfb0008c03bc002302990008c28040023029b0008c17e4002302d301a140026102e00098375800260bba000982ef800260562000982158002610920009832e8002605420009839280026087200098205800260206000982ed800260c1a000984538002608120009835080026086e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa030002c1bac000b06ef0002c29d4000b061f0002c1344000b07070002c023c000b00090002c0014002301010008c04140023010b0008c01c40023006f0008c133400230b410008c20c4002306850008c20bc002309690008c1354002304d70008c1c9400230a0d0008c1d5c00230a1d0008c07c400230c1f0008c1f4c0023024d0008c2a04169d) (ReplayFast.packedGroup 1 0xb06150002c2d74000b0a6f0002c176c000b05df0002c1834000b08a70002c1024000b04c90002c049c000b))))))
def a22 : List (Nat × Nat) := [(1,0x5d024c07401f), (2,0x6b02fc174038a0e406a033018a0c105d028814009f04e825812608402080e805201c), (6,0xfd078839018a0c104f8274126090), (7,0x197438a0fd07883901920c105d024c12206102e010407c03c01c00c0040019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1602 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1602 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1602 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1602 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1602 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1602 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1602 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1602 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1602 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1602 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1602 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1602 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1602 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1602 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1602 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1602 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1602 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1602 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1602 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1602 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1602 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1602 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1602 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1602 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1602 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1602 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1602 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1602 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1602 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1602 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1602 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1602 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1602 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1602 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1602 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1602 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1602 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1602 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1602 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1602 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1602 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1602 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1602 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1602 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1602 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1602 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1602 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1602 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1602 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1602 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1602 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1602 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1602 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1602 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1602 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1602 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1602 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1602 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1602 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1602 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1602 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1602 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1602 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1602 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1602 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1602 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1602 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1602 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1602 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1602 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1602 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1602 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1602 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1602 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1602 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1602 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1602 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1602 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1602 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1602 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1602 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1602 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1602 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1602 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1602 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1602 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1602 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1602 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1602 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1602 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1602 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1602 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1602 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1602 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1602 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1602 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1602 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1602 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1602 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1602 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1602 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1602 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1602 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1602 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1602 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1602 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1602 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1602 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1602 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1602 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1602 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1602 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1602 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1602 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1602 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1602 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1602 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1602 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1602 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1602 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1602 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1602 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1602 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1602 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1602 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1602 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1602 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1602 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1602 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1602 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1602 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1602 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1602 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1602 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1602 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1602 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1602 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1602 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 53, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1602 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8885) : outRef i%2≠0 → outRef i/2<1602 ∧ newAt (outRef i/2)=i := by
  by_cases he0_69 : i<4416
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
      · by_cases he51_60 : i<3840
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
              · by_cases he58_59 : i<3776
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
        · by_cases he60_64 : i<4096
          · by_cases he60_62 : i<3968
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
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
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · by_cases he67_68 : i<4352
                · have h := routePg67 ⟨i-4288,by omega⟩
                  rw [show 4288+(i-4288)=i by omega] at h
                  exact h
                · have h := routePg68 ⟨i-4352,by omega⟩
                  rw [show 4352+(i-4352)=i by omega] at h
                  exact h
  · by_cases he69_104 : i<6656
    · by_cases he69_86 : i<5504
      · by_cases he69_77 : i<4928
        · by_cases he69_73 : i<4672
          · by_cases he69_71 : i<4544
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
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
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_81 : i<5184
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
          · by_cases he81_83 : i<5312
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
            · by_cases he83_84 : i<5376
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
      · by_cases he86_95 : i<6080
        · by_cases he86_90 : i<5760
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
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
                · have h := routePg94 ⟨i-6016,by omega⟩
                  rw [show 6016+(i-6016)=i by omega] at h
                  exact h
        · by_cases he95_99 : i<6336
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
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
              · by_cases he102_103 : i<6592
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
    · by_cases he104_121 : i<7744
      · by_cases he104_112 : i<7168
        · by_cases he104_108 : i<6912
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
        · by_cases he112_116 : i<7424
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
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
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
      · by_cases he121_130 : i<8320
        · by_cases he121_125 : i<8000
          · by_cases he121_123 : i<7872
            · by_cases he121_122 : i<7808
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
          · by_cases he125_127 : i<8128
            · by_cases he125_126 : i<8064
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
              · by_cases he128_129 : i<8256
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
        · by_cases he130_134 : i<8576
          · by_cases he130_132 : i<8448
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
          · by_cases he134_136 : i<8704
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8885 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8885 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8885 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8885 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8885 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8885 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8885 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8885 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8885 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8885 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8885 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8885 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8885 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8885 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8885 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8885 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8885 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8885 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8885 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8885 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8885 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8885 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8885 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8885 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8885 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 2, newAt (1600+i.val)<8885 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1602) : newAt i<8885 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
  · by_cases he13_19 : i<1216
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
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
    · by_cases he19_22 : i<1408
      · by_cases he19_20 : i<1280
        · have h := newPg19 ⟨i-1216,by omega⟩
          rw [show 1216+(i-1216)=i by omega] at h
          exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
