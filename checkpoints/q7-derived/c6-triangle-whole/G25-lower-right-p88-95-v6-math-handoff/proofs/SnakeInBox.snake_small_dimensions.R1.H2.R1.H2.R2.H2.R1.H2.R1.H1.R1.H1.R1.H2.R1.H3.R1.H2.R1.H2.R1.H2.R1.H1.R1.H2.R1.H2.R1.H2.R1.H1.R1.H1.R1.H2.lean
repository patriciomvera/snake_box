import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x38ae37b8d4e3230d14f793dc42aa3dc233d8c8823a060ce280608e260604e2516a45682b0858623a8be016409002a80bdf8cee3200ce899c0a7429c26589950a6631f1e5c78c1e2478805d441410103f60fbc3ee057427e09f033e0cc032a0ca427509c023508a02200560155054c152 else 0xfa160c5b0e3b60d3034a55ad56a0ad42450911560557c11355b411055915628eae3a38e6638e8dfe3648d5e3428c9cc424518c4546912fc3309407512ccc92ff910b2fbd2b12fcd0fb4e7cbf6440529d8e6238d25d4f5a25fe3978d00e0a1dbc7a31e847a0171c5d53c390198e2e37c) else (if page < 3 then 0x8e1635d8cb93c64ee978f4f2985d8eea3a88e523848d712bb4af52c44af12c34b1984344d504541416643cf8f448ee23928e0a3688d6a3458cad7193038c21302cc0c3090c0d5b60c222b74ae6596cae5596578a253095657b495325289525d863bf17d05f757885f68ede3918ca83e5 else (if page < 4 then 0x82b20ff4dd138449c128849c60da730dca780c1cb581f20a56f61c807139c4d7b2dc627185e3b7bfdc6e7945ebb6f31bc46f0dbc66f05b546d49dd27a59a80781ddfc7311bcd6ed1bb86eddb4e6d25b4769f5a7853fd508542640a90263bc8eca3aa8e823968e1a4088ff23bb8ec6395 else 0x7cae2438a3dedf7a01e8779fe20479fa2038809cd47339cd188a9cd35ac169f5a996a35bf96fa6f7dbdd88adb696da21d06d9e1ce8735b66873220f6a61a9787261c76a561c1560557f7cdd54554dd54754e15425525539550d54a54e954455195487c7e0af7c461017c5a0a88529f19))) else (if page < 8 then (if page < 6 then 0x63958e263158c0629587961b18515ff97b65e857935e097575c9566657dd46d505130e47611414150da73404c272ba09af25687ab1cf8603108c35009321af86ce2ab86d62ad8b7a1928a8e2da8b2a107843e27c8b1e0dd838225b8b222c682ea0c1894608c80fe20c7ca9f277cb9f2f else (if page < 7 then 0x3a00e712ef0bad2e68b8c2d5cb492cd0b232c3ca892a0ca7a2998a5c294ca4428a0a0d27f09e722f88b922908962230883217084d20e082820586cf1b346bf1ad86911a1c67c19bc661194864214cc53014a0514142450013d84d513144b61294480119844d10d94ef86f55556449903 else 0xa7828309fc27405e8165037644691058e862cd8b15f897da5f3d6905a3168559c564a591962c586d5d457055b74d613564d093374cb9327494d24f491d23648a121447e90d843510cf00050ba42a509241d9065403900a4004ff13f98fdd3f48fb73eb0f9b3b74ed63b20ebc3ad0e8e)) else (if page < 9 then 0x7e59f8c7e01f7f773dd536b9da12669982c62f51eb62a4f873e18f8561658575678e3d6104e3c567183e60f157526b87aa5d947a85d897601ce95701ae976303054062b5503a4e412fb250cf304a6073d37c473937b130b1ce11ec1cdcdea47a11e737a010737887321ca864518d4634 else (if page < 10 then 0x68b5dc51d2cca173c4e0450c95077eb1f817e5ddf677a9df97e85fa47e79f986771fa87e9dfa67e95eaa8865eac8861eab8a3a28c785de1387a9e16785627589cdddf875a1d58751d1389da26889919667b620837b560808519e6a84cde7680d9e7080ca0fb7711de385edddc776e130 else 0x6ade272346063118b80231c3070b1c407094a390dd4050ee64e20bcd2f317f25cc175f5adca94232983460ed8205e1d7865d1564d00b185657698a762a21985abe447910243f90fa43c90ee43a90e643890de43690d643490cd39979b99db6ada21d73cdd1225e59c182f0c4f1d261fa)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x8621b936e31b9a6455a4d7eba00b644dc0481b1fb964999236495a46451df2471ec1da0bb93ee37092d57e4991976d84c97911d1474454154f652ef73c99160f01660911196b3bbcbd9787950d6491c541504ab06c75fd94a85b2c64a20c3645cc864fb4bfc6c6244261e8c113f560d0 else 0xe5437c0edc3ca06c01970b0c1c51b681c26de02de1bd02e6067db7e72b5c6a76f59c27d3a2520725b168269eed670d9c06939b2d6cfa12f84aa1285e51e918a7a18b4cee1f07ace21e7ad1b8f6e89fda835225383343187d45a646909a2a6bf9a226899f4c833a0d1833da3c8616186) else (if page < 14 then 0x823ca1d7a29c7054852ed72ddcab68acf3a0739a3671082520c55ea77851aaa83da0f5850daac6aa613f67499d0898dc9131052a873948d1712db9179605db7cd46d74f887a64b8c10272ecc9c301c2920ba04ea4bad3f74fbd62f0ef8ca0328cdad371030a07b41ea0c8d42e50bc384 else (if page < 15 then 0x232d64f4058ee85ae57474e29290437d5dc1f44e5c5ef913f08e453b6469bb55479fab30698f35cb175b7e89733468d1ac4fc5faa2b9c6d57120c8178f80770bb106b42ac1888289cec3bb526f05c06e10a89def4fa1e7938088f607413ad0bbc6f336b00ef4b842c141053aa7951285 else 0x50656d283243a23b94bc97e25f0301612fd63c96ca7b25e2f7b39b25797c5182e7920f2db8b4363fde5a7af9ec73a7806c33701c67e715a80679f997869fa95dcccef33798d87b34c1346ac95471d474d5481c500e58cd246a8ce433c8193334cce100d1a2e60c972e30250696088a95))) else (if page < 19 then (if page < 17 then 0x5b4d7e9719854c7b512507e756b52481c3f0a95a2c70f53f22395caa7029ce26c29cd61bd8e3838ddc6c7440f825cdd5ae56bc79116c5cea07045d14ebc02f73982cf03c828c05bce051b4d8b605b85c4477dbfd7c103f97e6d4497c25f8a7e457ef7cd1fa054a03486fedf8b0169f31 else (if page < 18 then 0x83d0f4e1d08ef72b8496077981f604108cf4ad44691140b781fb89c71f4d09e43590da4274ee2691c12f713d8d604350ae4371f9a025405d1840612181c2f373e419431b5cf701286f030d5c09507cdbd2b3d39d0e34abf0e6c3a906b93b107b8f2f373103940e09414b159428a89b1b else 0x54d1ce42461cf60e801e230dd4f906d831a36b8ef31b643b615201bc175003f244c0ea0b282f40be0308440d0284e31cf51701e2d0da9b9c6e64ab64a7c75e32485890a38db60c013a97cc8770487538d4a593c71be13b84ae838e2b817d82ed500c15560ca7b14c1646f93b56fdd4fa)) else (if page < 20 then 0x71e9cc271303140b48ad106d0f8a53cc3ea84f14f271e5c46794c09468ed10c0ee9287724d5a1046a26f7ce11e06cac06b5a7437071c969e5ac91da0c59b7d1bf4dc00c5cc8a2ae0c8215991e130d892851856cc31fcdf73d6ce413210c1f305dc655ce5b9d7125c785501fb05011cc5 else (if page < 21 then 0x56b542649f96df7cccc02016405701817ee1858078026512118608f23c08dbf722c8f124ee271021408415b5254601c51717a16c1238a1ef65102cb382c9046df106a7d0175a60c05fb5174119092cca25969460515c861300d3e151653a44ba11c43831fad31a52d953f16c00bf5759 else 0x9144ef1439004b3c3061744811533c04b394b6937f7c1d2dd3bf4dc54b70db854f8ede200cc184e012e553eccdb337cce3339daa3511db77511474f443983343f543732d543850e4cce795ccc44dcd7ec32c8cd57afccdd33c5f30330c3d3786debd33b9455)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3168d017d51fdd7fad3287371fec92cdedd55e06e10e01f1f2b3dcd67e424b345aa4b392ccd05243a4b32391e107f713c27fd5cbc2ba0d130160bf22fc493145e9c3f7c40c612fb1f145514000263dea751f533327743b701b54897e2c0010c0dbba45f516c474df0f45ec0aa015556d else 0x7b81caf46d5fe86cea4b350514837d8e4b33c54fe992cdeaa92ce4b37108acb92ce4b392ce4b392cd17092ce4b392ce4b37294b8392ce4b371064b392ce4b372348f0243e4b3710d3344f48b7292ce4b392ce4b392cdbde6a164b35e69205556c2e31c10a232130cff92ce4b30c8e123) else (if page < 3 then 0x4cca4b34cd64b392cc61c92ce4b392ce4b392ce4b392ce4b32ad1c9892ccfd992ce4b36d5e4b3312440355b24b392cd57792ce4b392ce4b392ce4b3849848f238e4b30c024b392cd48292ce4b392cdcbd92ce4b370ca4b392ce4b355e64b34c99c3337624b392cc76255ad302376942b else (if page < 4 then 0x92ce4b392cdc9092ce4b30c2932792cc5bc92cdce392ce4b392ce4b392ce4b36ee64b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392cdbbb92ce4b392ce4b345f24b392ce4b392ce4b392ccc6892ce4b392ce4b392ce4b392ce4b392cd43c92cd56473764b392ce4b392ce4b3 else 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3))) else (if page < 8 then (if page < 6 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else (if page < 7 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3)) else (if page < 9 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else (if page < 10 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3) else (if page < 14 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else (if page < 15 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3))) else (if page < 19 then (if page < 17 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else (if page < 18 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3)) else (if page < 20 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else (if page < 21 then 0x92ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3 else 0x24b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b392ce4b3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6f01780ac04f2d094cb423b2d088ed01680ac01bac07602f015eb01780b4057780b405600bec05e02d015ca423329088d20270128027380a404e007ce037014809f7014809c00f9c05e029013de029013801f701780a404f84082021008c101080640238408202100ec101080740230404201d00ce1020808403f0404201f008c1010807c0330404201f00ec101f808403f1d08cc742230807403600db603b00f806ed807c03600bec03e01b005db00f8074037d807c03a01bf807403600b8c8446b80dc03e017ae03700c805eb807c032017dc03e01900bfc032017003ef02780bc01f3c05e01f007cf017804401f3c03e011007de01f008803fe011007801e7804401e00bf804401e00b9a02d00e8036680b402200d9a01d0088036d00e804401b6807401a00bb402200d005c9014806401324052011004d20190088026480a4012007a4032009003c9008802400f48044012007,0xaa70a790a630a4d0a370a0909db09ad09800953093d092708fa08cc089e08710843081607e907bb078d075f0731070306d506a70679064b061d060705f105c405960568053b050d04e004b4049e04700442041403e703bb038d035f0331030302d602aa027c0250022201f401c60199016c013f011100e300b60088005b002d0000) else (0x29c0ce03701780a004f023003b3c0de04f025e781bc0a204fa685076813408a00da204d02280376814409a045ba05102681167813409600bd20490228026c812408a009d20510248116c8144092045c5026811400b8a055026811714092045002e28194092045c502a812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018008002080f807803801850018008002080f0070030010608204082031c104081040738204101c80870410204101ee0820408203fc102080fc043fc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f3b097cec25b3a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c803537097cdc2333605b01d807c03801b80c804d3605b01d807c03801b80c802ddc07e03700bf701b80cc02ff80dc066017820310148046080c405a0118203101780a6080c405e02d9784b65e129,0xbf20b8e0b5f0b300b1a0aec0abe0a900a620a340a0609d809aa097c094d091e08ef08c00891087b0865084f08390823080d07f707e107cb07670703069f06700641061205e305b405850557052904fb04cd049f04710443041503e703b903a3038d032902c50261024b023501d1016d013f011100e400b60088005a002c00160000)) else (if page < 3 then (0x5f42537d08edf4223fc0f606b01dfd03d816c077f40f606b02dff03e81ec077fc0fa07b035de42837909bde425b79094de423bdc0ce05701bff03b815c06ffc0ee06701bf903b815c06fe40ee06701bff03c81dc06ffc0f2077033ff037819c05ff40da04d016fd03681ac05bf40da06b026f90348124053e40d2067014d8428361096d842536108fd8423b6108cd842230206102e8147f817c09e01ffe05f02b807ef815c09e01fbe05b027807ff81840be01fc205f027807ff81840be04fc205f02d807fe817409a01dfa06102e8077e81840ba04dfa05d02d8077e81740b604dfa06102e816fc8164092019f206102c8067c81840b2049f205902b8066c815c092019c205902b8067c81840b2057a8851708144092011c205102680470814409e049a204f02680469e141a784b69e111a703380dc050027812808c00e,0x9ef09d909c309ad097f0951092308f508c708b1089b0885086f0859082b07fd07cf07a107730745071706e906bb068d065f0631060305ed05d705c105ab0595057f0569053a050c04de04b004820454042603f803ca039c036e0340031202e402b60288025a022c01fe01d001a20174015e0130010200d400a60090007a00640000) else (if page < 4 then (0x6082fc1760afc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb05902a80757c0b805b82c814c09601b7b02f81700b7059029806dec0b805b82c814c09601b4041e20c1058f88304162091f105882a4123e20c105882a7c41620ad048f883041620adf106082c415fde0bf057823f841820a1048f08284132091c10508264123c20c105082778414209d048e0828413a091c10508274133c20c1050827f0414209f048e0828413e099c1050827c13bbe0bf04f823f7c13e097047df827c12e08fbf04f826c11f3e09b04b823f7413a095046ce826c12a08da104e826c12bb609f04e826e6412e095044eb82dc13e097d704f826412fe20d105882477c19e09f047d0827c12208fcf04f824411f5e09f048823f3415a091046e6827412208dad04e824411b920a9048822724132091044c081f40c20418103e81e40830207f03c8106fe17dbf85e6fe141bf84eefe137bf84befe12dbf84a6fa179be8586fa141be84eefa12d,0xb3f0b100ae10a8b0a3509df09890933090308d408a508760847081807e907ba078b075c072d06fe06cf06a006710642061305e405b505860557052804f904ca049b046c043d040e03df03b003810352032302f402c5029602670238020901da01ab017c014d011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xe106f835c13fc20df06b833ffc1c20df06df0837419a09df906c8324133f20e106c8267841b20c904cfc83841b20c9d906b8324133f20d906b8327841b20d7064f883841a2091f10688324123e20d10668247c41c20d1066f8834419e091ee06f034019e0ca063013b781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eef067823c09f9e0c7047813fbc19e0cb047e8833c19608ff1076834419bda0cd06282377419a0c5046f6837419a0c5d1066831411bda0d10668317741a20cd062e6832c18a08ded066832c18bb60cf066832fa41920c5044ec832418a089e906c832418bd20d106483172418e0c5044f4832418e0c5d5066831408baa0c90628116000c105f02f01700b00504041820b1020e082c4142041808304172041c105c8284083820b90588106020c105e81070417a0a1020e082f416204180830417e041c105f8284083820bf05881070417e0b9020e082fc17a041ff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609f,0xc880c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c70998094208ec08960840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c304940465043603df03af03800350032102f202c2029302640234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x3ec0f7f2079f703bfa81d7c40e3de06fed036f481a7840c3be05fdd02eed816f640b3aa055d1028e68137240937e03fbd01edc80e6c40635e02fad016d1808e840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d89004c041e20e1060c041f20f1060c041f20f1070c041fe0f1060c041fe0f1070c041fe0f9078ff83dc1de0bfff07b83bc1bffe0fb07b83bfe41ee0f5074ff83dc1ae0b7ff07c83dc16ffe0f907b835e020f107683a7c41de0d1058f883bc1d20b1f107783a41a30107883bc1d3e20ef07683a7c41de0cf057ff83c41de0afff07883bc19fe20ed06682b7c41d20c9054fc83c41d20c9ff06f833c13fbe0d7067827ffc1be0db04fff83841be09f,0x83a0825081007fb07e607d107bc07a70792077d07680753073e0729071406ff06ea06d506c006ab06960681066c06570642062d0618060305ee05d905c405af059a05850570055b052b04fb04cb049b046b043b040c03dd03ae037f0350032102f202c2029302640235020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x16c0a805180d80515c0a805180b8051fc0a304f01f803d4609e039807b8014609e030007b3814609e027007ae814609e01d007ad814609e01b007ab814609e017007ab014609e016007aa014609e014007bf814609c03f0073f014609c03e00728c13807300e70028c13806000e67028c13804e00e66028c13804c00e64028c13804800e5d028c13803a00e57028c13802e00e56028c13802c00e54028c13802800e7e028c13007c00c7c028c13007800c70028c13006000c67028c13004e00c66028c13004c00c64028c13004800c5d028c13003a00c5b028c13003600c57028c13002e00c56028c13002c00c54028c13002800c7f028c0fc013fc05181f0027c00a3030004f3814604e009db028c06c013ae05180b8027580a3016004ea0146028009d1827803c013a304e00700274609800c004ff814609003f0043f014609003e00428c12007300870028c12006000867028c12004e00866028c12004c00864028c1200480085d028c12003a00857028c12002e00856028c12002c00854028c12002800851827812001e00851827012001c008518260120018008518240026010cf062830409e045020f14189c5022404103fe07f,0xdb10d750d390cfd0cce0c920c560c1a0bde0ba20b660b2a0aee0ab20a830a470a0b09cf09930957091b08df08a30867082b07ef07b30777073b06ff06c30687064b060f05e005b105820553052404f504c6049704680439040a03ce03920363032702eb02af0273023701fb01bf01830147010b00cf00a000570041002b00150000) else (0x5601b005d600f005ec01e00bd80340173805c00f3803c00f14012005dd86d9d846affe07e028c0fc07cfe05181f80e7f80a303e01cff81c00a303f0183f01c00a303e0183801460730307f033814607e0277e033814607c02767028c0e604ee0067028c0c004efe066028c0fc04cfc066028c0f804ce0066028c0c004cce066028c09c04cfc064028c0f8048e0064028c0c0048ce064028c09c048fe05d028c0fc03afc05d028c0f803ae005d028c0c003ace05d028c09c03acc05d028c09803ac805d028c09003afe05b028c0fc036fc05b028c0f8036b605181cc06dc00b6051818006d9c0b6051813806d900b6051812006d740b605180e806dfc0ae05181f805df80ae05181f005df00ae05181e005d5c0a303980bb8015c0a303000bb3815c0a302700bb2015c0a302400bae815c0a301d00bad815c0a301b00bbf81580a303f00b3f01580a303e00b2b01460730167002b01460600166702b014604e0166602b014604c0166402b01460480165d02b014603a0165b02b01460360165702b014602e0167e02a014607c01454028c0e6028e0054028c0c0028ce054028c09c028cc054028c098028ba054028c074028,0xd8b0d6b0d4b0d2c0d0d0ced0ccd0cac0c940c7c0c400c110be20ba60b6a0b3b0aff0ac30a940a580a1c09e009a40968092c08f008b40878083c080007c40788074c071006d406a50669062d05f105b50579053d050104d20496045a041e03e203a6036a032e02ff02c30287024b020f01d30197015b011f00f000b40078003c0000))) else (if page < 9 then (0x1660a3ab051d3828e941473a09904ad1824e8c11746087a3042fd03a8197e81e40ebcc067d40e7ec0d602bde06b015ed03580afd81b40d7bc0da06bee067023ef033809fb81bc0cfa40ce027d2067023f7034819f781a40cfb40ca045f605b00df702b805fb817c0af640ae017ee05902bdf02c815ea811402b640aa045b6013b6057a201900a804c0240114009f408203d8203d00ec101e80b6080f4077e40820398203900cc101c80a6080e406fd402bd404be8057d012f501cf2015ea033cc02b980979019f6037019e50168096d0128016d0148096a807402bd00c80576013b804ea013,0x729071406ff06ea06d506b3069e06890674065f063e061d060905f505d405b3059205710550052f050e04ed04cc04ab048a046904480427040603e503c403a3038203610340032c031802c102a0027f025e023d021c01fb01da01b901a50191017e016b015701440130011d010a00f700d700b60096007600550036002400120000) else (if page < 10 then (0x38419a0b004e8244111e80c105d82dc1480948f017807c02000f806802d6004001840bc05c0280083c81be0d4067827c1252e03700f806002f015009afc08003f81e80ec05e01f7c0304146078020f4038b828fe01d20d906282a0147f00f706c82d8147ac0a304f026012fbc0be050027c134096d605b028c130097f107083501a20c5051fe03e01ea0d4051ea83141780b8051ef835c17c0b805b828f981ac0ce063821bcc147d60a3e7051f2828f6c19609bfb06d832f7c1b609bdf06d832f741b609bfb06e836f7c1ba0dbf706b825f5c18e097f706b831f7c1ae097d906b825fdc1b20d7df06c835f5418a095f506a8317741aa0c5d906a8317c81b40d606a024b6c1afb60d5d706af203501980c806282130417a09dc105e82b6f417609dbd05d82b70417a0bbb90548267e41820b9c105c8267041720a9b905b8266e416e0a9c105c82dfd01780b80590290129ea095f505ede8256e412b7a0b9,0xaea0aa10a580a0109aa0961090a08b308770852080907cd07910748070c06c30687064b060205c605b1059c058705720550052e050c04ea04c804a6048404620440041e03fc03da03b80396037403520330030e02d202bd02a80293024a0228020601e401c201a0017e015c013a011800f600d400b200690054003f002a00150000) else (0x1d40da066032c115fc0f807b83981ad1b03901a80cc0640115ec0e405a02b01500256d03901680ac0540095b404401200500180092d03a00f007003201200525207401e00e006402400a5040e803c01c00c80480148e81d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d5d22d4827803d740b4e09e00f70237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031d00e2a0ea07301a80cdcb0e2e0e603371637683900c9c08db20da02d6ec36183680b5b60d5e0d402a6b0343833009960012408a043021002400a0030013ab1cb41d406ad1065d0640123b51d041e4072eae0f203971419c0c0e2830009dc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698aff7e04001fc0fa06e02f00f807700070830417c0bc0580267981ac0c8063821ba819c0cc065822a000fc07083781b40d806a0340199fe0f206f835013e092ff079037c1a80cf0494e80f403e01e00ec05401ace04f024011e08a0434001e20ec074034015f40060020008203e01800823c04f01f008003e01a00b71419a0c9,0xdcd0d910d550d0b0cc10c770c2d0bd60b7f0b280ad10a9f0a6d0a3b0a0909d709a50973094108f508c30891085f082d07e107af077d074b071906e706b50642061005de05ac0587056405410529051104f904e104c904b1049904810469045104390421040903f1038d033602fa02be024d020401bb0164011b00d1007a00230000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x10007f83e81ec0de05f6f02f814009f04b023af814009f04d025811dbc0be050027c13408ec805402401120860425c02c01520a60520223a01700b00548298149f00e907303901900a8a804c024011208604270034419c0cc0640243f01da0ea0720330159d80bc05802b41540a4cc056027011a08a04256027012008d0450213301580900468228109b00c104e8264111978c6a140060020007c03c01c00c3fc1c20dc06c030413f0007883841b80d805002463006102b80dc04001900447007601f00e80640197c04001f40e605c01e4b009a03c01800b4054024e282dc06f9e0c105b82c015e0a3afc0920450218109b00b8050026412c094b604800d80210006082f816009d04cff83c81c20df06a024bc81c20df06a033c1250007f03e81b80d805e02d813407dc505d80eef008003e81e40ec06801c7903841be0d404f824b2015009804482181092e01f00dc06002f01500a401dc50328137811ac7c41c80d4068833c18a0849701b807c03701800bc054029b002000c2058027812404001f8003e01c20dc06a03401900a004c7f03e014608103e8107301380900468228109000708378192099048c600c204901c00640280118e01840aa03b00f8077701780a004e82681199e0be05802bc1540a6fe07d03c813c09a03b01bde02c015a0aa0520233401900b005402801300910460213c41d80e807083401820b0c806082e411208604258010006102f01700920450105f010007d03a01b00b803cbf02000fe07d037017807601fc104e826813208cdd86afe8210107903040fc0720386ec361817c09e01fb601c00da06a0320130059f20f107703b01a00b0,0x12e9129f1256120d11c4117b113210e910a01057100e0fc50f7c0f330eea0ea10e650df20da90d520cfb0cb10c670c100bed0ba40b650b1c0aed0aa30a5a0a1109a1097e092708de08950831080e07f607a0073c06d80667061e05d5058b053404ea04a10458040303ba034a02f402ab024701f0018c0150013800df00a000490000) else (0x4780bc03e010007c03400e8f00f804001f00d005801d2e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500119e0c9058028013209104747007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c00476833418a0b0050024411de20cd06082b41540918003841bc0cd04e8247701780a004e82681299c0ae048023c1140868003841bc0dc0680282000e106f03701b00d08c016004001900b0023701780a004e8250119fc0ef075039819c0aefe06002fc1740ae04f6702b813c08f045021ab813c090047822810dd00b00548298148088ec05802b41540a40467603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e2000f907b03a01b00b8be02000fa07a0360173e81bc0dc06d83281350007f83e81ec0ee06f4001fe0fa07b03b817d7a03f01ec0d405a01d7c03801b20d606a0323f01ba0da06a0330139f80e006e83681a80ccfc07003741a80cc04e6f02f813e09a04b023af81600af055029811ddc0be05802bc1540a68003c41dc0ec07402c2000f107703b01d00d0f107703b01d00d00584b00d803001680a80190007083781b80d80507403601a00c90630223601700a004c8258111a00b0050024411c088d0058028012208e04658028012208e0460223401600a004882301110007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee0740340161b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be,0x133312dc1285122e11d71180112910d2107b10240fcd0f770f200ec90e720e1b0dc50d7c0d320ce90ca00c560c0c0bc20b790b300ae70a9e0a550a0c09c3097a093008e6089c0852080907bf0775072b06e206990650060705be0575052c04e20498044f040503bb0372032902e00297024e020501bb0171012700dd0094004a0000)) else (if page < 14 then (0x8003c41dc0e806802b6e915fc16c09c01b00735418a0bc0500274135e20be057828c13e091fe07e03e01c0081020de010007903981a00710007883b819a0ad048f883341780ad0550247c419a0ad04882381117803e81e40c2049014c600b004100e80640118209f04c8258128088e106482e0132096048c680b401e00e006c0152c01d80bc05a0290067e03ec1d40ba04df9037c1ba0d404bef827813809b0457f03dc1cc0d605b7c03dc1cc0d605b7f03f01f60ea05d6d02e813809b0456d027813809b0457e03ec1d40da05d6b02d813c0970436b02d81300970437e03e01ea0e406a78833c15e0a3048c001fc0f406e02f010407c03c01c00c00414103f81f40f407903080f80780378003c81c20d406783341820990494780bc03e01b808003e01a00cc001e20c105f02f013e099048ef03681460a004f827012c08e8003841bc0d0066828c140099a001fc0c204101e00dc0600118003fc1c20d806a03401460a08c012407002000c80580297c04001f40f405502280f2f008003c81d00ae03800bde010007903a017c0ae0388e01f40c2045010007400bfe0e106082f01700af048d8010006102e015c0a0020b001f40c204f026810403f1c02e00f004001d00a002e3807d030808003a0140065400e00510270130090010bc02000f207603a01600717c04001f40f407403600f2f808003e81e80e805c01e5b00f807003681a80c804c9701b807c030017809801d6004001840bc0580280082c008003081780b80580104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a00700300148098048008a601b00b805002681280197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e,0x144c140213b6136d132412db1291124711fe11b5116b112110d8108f10450ffb0fbf0f830f470f0b0ecf0e930e570e1b0ddf0da30d670d2b0cef0c650bf40b830b1f0abb0a5809f40990092c08d5087e082707d00779072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 15 then (0x1604130018d5c0cc0265f805600b2fc02a0051ab819c04ed840d402a65c05d00eb1a02d806d8d015c02ed0c0c802457f04e0260038018bf40ac05400b0051c581c80e00320183ab1c5c14607f03780befc02a014609000c8026c0028c120010aa808a0430213fc1f40f606f02f814609f048823ff01f00e00518204083c0c147abc1a80a303f817c0a801fe820fc05181f3811abc0b405602a70236183540b4056e106d03641920a3e046af06b81680a9f80ae056028c0f8041018d702b014609002080c6f808003e81e80f205c01e740376828ff01980a3030817403bbb0027b00c90608274132091e046af0b0035010007d03081780a80500248114041e80c1051827413360012408a043021009e01f009003c0091c01e008003a01a00c8032b814604101f80e405dac019c0ae02700ba6c0b603b00f8070037019001e000f1076034019e0b0057c001e40e106f03501a00c905002741252c02680f005e02d01500a6f81700b7051825806d28034019c060029008801e3005801b808003e01900a504076030016808003a00be2830416e0b2057829812d7c04001f40d806102a80f2000e106f03401920c104ccb809e03e01800bc054026fa079030812408a01d00cc600b0037010007c032008be02000fa06c02d81340771c02e00f003e01d00c80323804d01e008003a01a00a4a009203801800a404c0248e00f004001d00d004400b7804001e40ec07402480e220049018008002200e0065f010007d03a018409a02dbf01fc0fa07602f010407700070834018a0a304f8267f81f00be05c02dc146036,0x1229120411df11ba11951170114b1126110110dc10b7107810390ffa0fae0f620f300efe0e8e0e450e2d0dd40da20d630d240ce80ca90c530c0a0bb30b8e0b450b2d0ae40a3d0a010981092a08e108a2083e07e70769071206c90672061b05c4056d051604bf0468041303bc0365030e02b70260020901b2015b010400ad00560000) else (0xeac71735785f81fc0a304001fc0fa05402780fb811abc0fe05f02a013ffc1f20f107703401920b08f016c09e03e01d808003e00ecc06402a0146028cc064028c13c01ef907882c01520a3f106782c015e0a304feec08f028c0bc05401f008003e01d0090038009e20a304c0220082039fc066032014607ce046af030817c0a804fff07883841bc0cd0500277e41b40d4051827c13a099fe07e02f81760a304ef882b414609d0467883241520a304cd182400ca010a304f019403dfe0c805f028c0f004801b51827809804800f7f82f814609e03c00d803dd041fc0a303f7083781b80cf0648280133fe0bb051827c13b00070837819e0c9051828013b500a3026012005160014604f009004401e004a304e0260120041010eaf08c028c0b40380100064028008ff07c82f816e0a3fc05181f009804888013c0600200088030011ec0be05c02dc147e80bc05c028c138098e2028f811abc0f206102d01678014609e04c0104043c00a304c0240082021e820f805181e3e41aa0bc05c028c13bc08d5e0e002f81680a801fae054028c120041018f0235781e40b405900cff83c41c20d804f82463c05e01f00ec04001f00e805bf81f80e00518204083e20b7054828c1320918f01fc0c203e010007c03400ea304e02400c2041010d602a014609002080c78014609e0480104043c00a304f0270082021f006002000e806802801100700300114609e0480184082021a304f0270120041010fe028c0f800a0030013c416e0a90518244111ab838a065dd805a02b01535783801a805f02a013c03f8d816c0ae01b00bb8a03900c960413801c,0x128411ea119e114810e410a8106c10300fe70f4d0f040ec80e7c0e260dd00d870d4b0d0f0ce00cb10c5b0c1f0bc90b970b410b050aa10a650a0c09c30950091408d80881084507fc07e6079a0751070806d6068d063405eb059f055604f204a9046003fc03b3036a032102d8025d021401cb01820139011400e20089004a00250000)))) else (if page < 19 then (if page < 17 then (0x6ec03f817c0a804f8003e41e40e106783341400920304001820be05c02c013a0919e04902280e006002d014808003a019008c001c20c105f02e016009dff07e03e41820a303e00dbfc1f20c105b828ffc1dc0e606f036c1ac0d0067833419004ec004001840bc04f024810407c03c01000678419a0bc04e82501232c01d80c005a02400e802f6017009d04c8244111b80bc04e8268128091be01f40f40740360184079f40b603e01d80a804001d00cf883341760ad0550246000f9079038419a0b804c82481230007c83c81c20d006682e014009904979035819a0bb050027412408cf907903681a80b705002641280928003e81e80e805c01d808003e01d00a63405702a006e027c6c5d105702a006e027fe07c83c41c20d806b033814009e048f903841ba0d6066824b1a02b815803b015f0235781fc0c205f02a6b032e8714098048d5c1c50260123811abc2c00e004001f40b4054010007402f2c03601340780300168090023e40e106e03601a80d004f82741251801c00800320130045f025808003e818409a02f0168046f807f03e81b00c204d01dda011007803801b0050018009f20f206d0364132092b004f01800a404001900a004401910027811406002d010004400b10028013c06002d0100044017100278124060020008801e5c04f01f00ec06002f016809b811abc027c08d5e07388014009e030014808002200794019c09203701800a40233a05d01fc0ba05b01f00f0076032fe07e03e4146090f1067830415e0a304fd7028c09e011007ff03f01820bb05b828ee815c0a303f810407ffc0fc06082ec14609ff907883041520a3f1066830415a0a3e006603201460608003841b00d4067828c141fc0fc06082f81760a3ee06082bc14608e020df010007d03a013408a03c006fe0300146090ed60ff07e03e01e20ee07083781a00cd054828fab1c5cb0012e05181fc09e03e01800bc0520120070013e41e20e106783341460a0,0x164316041593153c14b3145c140613ca134012b6126d121611cd1184112d10cb108210110f930f300ec00e430e040db80d3b0cf20cb30c670c280bf60b690b050a950a4b09da0983092108d80869080507a1074a06e606c1069c063805e10570053404eb04af0466041d03d40398035c032002c90280023701d301a4010a00560000) else (if page < 18 then (0x7b83c41d20d606482da5807d03280c005a02a8c016008201d00c805a5006801b80bc05a029be02000fa07a02a80763807d02a808003a01ac9062830413a09904b4a006e02f01680a40112c01800b405401d002c700b804100e80680337803f81f40f204901bdd204e0240038010ba4098048006002169c19009e024007aaa827813001e00c5d204f027003c01cba409c04c007003169c1980ae02600baaa83f015c07c01755507f02b80fc02eaaa0cc057013005d5541fc0a803f00a3e41c209d04c8222c0028c03600d0035802a4146099048ea83041780a303c57028c05c005ae051815405daa0ae05180bb641ae0b805b828e820ba03f81c80bc05401e00ec06e022010007c0340120024b815c072037019007c03701800bc05a0120070012fc0fe04001fc0fa06e03201780a803e01b80880257e03f81f40f207203701980c805e02a00f8044012bc02000f207403401800b405402400e0030012ba01f00ec06002d015009004001d00d00338a0f207883841b80d806a0340140092e0060029013009004001100700300110007903a01a00c205e02c01400700208003e41e40e106f034019a0a004972035019006e02f01380480140048003c81d00a20490228080032014ba04001e808203b01b80c0054020d4067830417c09f04b02481237e04001fc0fa06b02f013c07d0007d03c819c06e0300148092000fa07402d80f807602a00edf810007f03e81d80dc03e01dc780ae04f01f008003e01900758010007d03081780b002000ec780bc03e01d808003e01d0074b80dc03701800bc05201f0074400a002d010004401c008be02000fe07d03a01340772803c81240600290120022f008003e81e40ce037014cb00fa06b01d80c005a024be02000fa07903580ec05b7c04001f40e806b01d80b6f008003e81e40ae03700cde010007f03c81d00d0037d806402e01500a004c8250120084fe07e03ec1d40dfdc060827413208c,0x161b15d21588153e14f414aa1460141713cd1383133912ef12b01271123211f311b41175113610f710b81079103a0ffe0fbf0f830f470f180ee90eba0e7e0dbf0d1a0c750bd00b380aae0a3009b5093808c7085807e80778071506b1064e05eb0587052304bf045b03f703a0034902f2029b024401ed0196013f00e80078003c0000) else (0x1f80f907083301920c104c8106000f2070835019e0c906082641255009804001a00b004902080f807803001480800330007f83e41e40e106a034019a0a00494001fc0dc05e02080f807603801800bc04001f0076002000f206802c010407c03c01000640117408003d010407603701800bc05a020e046350bf02e80fe07d03701840a8041b00110051814005e02d01000480220089d04b017407a02080f007602f01680330010006802080f80780300148098049fc0d004f01d80e006e03001780b40530007903b01d00b0038010006402c014ae03400f807603801780b40520260074a023009801800a404c02000c8058023f40a004d018008003a0190088022f812c04001f40c204d01800b402360012408a043021003600f0048012a010007902480c00520240100067801800a404c02000e804401c005dc03e01d80c005e02d0120038019e00e406002d015008003a01a0064b023803001680a804001d00d00320008203b01c00bc05a0240100032fc08003f81f40c204f01d80bef812c04001f40d603b01800b6f808003f81f40ca04501e00efe41e20e106a033c1920a00494b80dc04f01f00dc05e029008fc83341780a3050027c13a09988013c092041014808002200ef206d833c1820be04f827411de40d406782f814009f04d023af811c04001f40b603b0100077f81f40f205e02481040760379b02d808203b01b809802d6003f81f40c204f02680825806c01800b404801d008cb007802f016809002200b94012406e03001780a40491c02e00ec04001f00e8032fc07f03e81b80bc04101dfc83c41c20de066828c141c509b01d808203b01b805b1b15541980b6049013006d7c03f81f40c205501e00eef007f03e81e40b003801bdf010007f03e81d00d803b8e01f409a02d01000740297c04001f40e806102d80eef00f803e81e40c205701bc780bc04101b807c03200ebe02000fa06c02a8076aa83f01c009203e0182aa83f013c09203e007aaa83f815809203f00b23807d0268074032011f907883b81c20c90587f83c41c20cd04f8277811abc0c205f02a007eb81580a805181040637c03f81f40c205501df883041520a304c0242f007d03c81d80b0041,0x190918a6183517911713166f15e5156814e8146813ea136d12f1127411f71179110a109910260fb60f480ed90e6b0dfa0d8a0d260cc20c5e0bfb0b970b340ad00a6d0a0a09a6094408ed0896083f07e80791073a06e3068d063605dd0586052f04d80481042a03d3037c033202e6029a024e020401bb0172012600dd0093004a0000))) else (if page < 20 then (0x4001c20dc06c03241400918003c41dc0ec06482c0123ea0d80648280132091dc03e01e00dc05e02d01500a401910028010406002900c804401940040018408203e01c00c003bf00ec06e03001780b405200e00465c05d02b815802bc8051827c12208f02601078b9abc29c0ce05181b80bc050027812401d0007f83f01f20ea06f035c17c0bac680c8054028c13e0910478130083f20f106082f81780b80500247e019a0c105e028c14009d04c82470416e0a304f826757960014608a04302100fa04902080f007602f01680a805201d00c8048009f00e006a03201820a004f8264128088cbc5f907a030414809402080fc05f2e01f00ec06002f016809801d01078830417c0b705180db901a80cc06283041600a905302901239c0a30270130091ab838a005d6065d0e28356000e106e835c1980c105f02e01600a09d02e80de06b01f00f0076032bb05802b41540a4046580049022810c084017804802200f0024001fe0f9077037819e0cd06402f814608e0276702000dc06102f013c092045018008002200e80030417c0b8056827c1230007f83b81bc0db068033c17c08e0277703981bc0d6068033c1940c80274d816c06f03380f80700370194b00fa04d01e00c005a0290066c832418a0b0050024411d6104001f40e8061026811407802000e80525006f03380e00600290124b00d803c01800b405200cb002000c205e02a8114041c08d5e17c0b0047010007d030817c0a805001e008003bc08d5e16004001f40c205e02a0140092045010702357858023008003e81840a004901b8080032011c6813a05d02b815807f03e80f807803b0195d02000fe07d02080ec06e0300150083811abc2c008003e81840a004f01000671a02d815c04101feec030817c0a804fe046af0b0035010007d03081500a004f0248114041280328114070030014809a740ba03f81f407c03c01d80c80558d016c0ae054009f811abc2c00d404001fc0fa06102a01400920450106ec03f817c0a801fdd806102f815003f0006082f81700af04e82477601fc0c205f02a6c835c17c0a004f823b6c19a0c104e82641230006082f81700ad05002476c1820be05e02ec1640aa020f403981700b605802b81520a4fc05602700f804101ec001c20de06c0324182091,0x19e3198c193518ec187d181917b51747170816b2162515b4154114de146e1432133d12c0124d11e91192111510d910b4108210040fa00f570ed70e3f0da80d510cd30c630bff0b9b0b450aba0a630a0c09b50901086707c0073306b6063605f705b8051104ba0449040a0363032402e5028e024f020601bd0166010300a000570000) else (if page < 21 then (0x1aa0a302601232e85f81fc0a304001f409e03ec680be051827c132036e005181fc0be04fff07c83841a00cf0518283a083e415c0a302080fc03f60023c0a302f00f8056027010007c02400e0026ec361847814605402780f804001f00e804801c004d8611e07e028c0f805402780f804001f00e80380090007c83841a80cf05182800c1d0025c0a302780f806002f014804ac0028c09e02f009003c00960025c0a3037013c07c03001780a8024004e800a3037813c05fd002820ba05702b014608003e813c07c03001780b4025ab838a17c08e02000fa07902080f806001d00ceae0e2850410007d03c80f007003001680a68208003e81e409204501c00c0052024e806082a41460918003e81e409204502080f806001d00cc001f40e8061026810407c03801800b4033ab838a0d5b0014105180f007003001780b40520120088012c0050414603c01b80c005e02d014809802401100240010407803701780b4052019008ff03e017c0b805181f806dabc14606a03301928c12006a03301900217e01d80aa0460104062011d5c1c5030814409f18030812405202000e806758197438a0cc0647141aa0bc056028013a0940480213700f807603001780b405200e0064d816c07601f00ec0700370135b020008203e01e00e006e032018009803e0198003841bc0c906283041600a0048823b1a030417e0360174001c20de06e032418a0a0d5c1c502aeb032e87140cbac0cba1c5028813c0230007f83d81dc0b6057010407fac0cba1c5002df806483141700b005182601240900420027811ac0cba1c50b002000fa06102f0140041d58e5a17c07f83ec17608003e817009b8d8bf20b6057010407fbc0ba05b02b808203fba05b02b813004101f80631b02d815c04101f807ef808003e81e80f204d02280f32f02e816c0ae02080ff1b02d815c04101f80eef008003e81e40d005801c63405702b00820319b02d80fe07901f00ec0700370136483141700b005482981497e02800f106082c410004101f00e00417e0bc02000fe07903a019c0bc03e01c5f010007d03c81b00b8041d6065d0e281840a204f8e017004001d00d003358197438a055,0x189d186e180817bc1780172a16d11637159014e91485141213b9132c12ed1239119f1112109410580fdb0f510f2c0e920deb0d7b0d250ce60c9d0c440c050bae0b6f0afe0a8f0a2b0994091608d70880085b082907dd0779074706ba062d05ad0561051804c20476041203c6037a032302e40273021d019d011f00c8007c00320000) else (0x27412c08003fc1f20ee06f02b814606701f00c005c02d014809ef812c09403fc1f20ae05182000fa06b01e00e006002e01680a7f01a00c005602a014608002080c005f60025c0a3037013c07c03001780a402400a0024b81f00a303c013c07c03001780a72e96001800a3040010407c03801800bc05a012cba0a3037813c05ff80d006002b01500a3040010407e030cba14105182000fa07901e00e006002d014ff83c41a00cf05f02ec16e0a304882000fa04f02080e807003600f65d07f83c41dc0de06d82f81760a304f02000f20740278104071fe0db05f02ec15409f01d7f835c17c0b7051827e820f805182000fa06502080e2820f805182000fa06a033019007803801800b40532c03e81ac07803001780b4049abc2820a304001f40f206502080e25007903380e006002f0148093f01e00a3020fe03301700b005181f00513a07f02e81600a304f027012207d01f00f006402800c4001f20cd060828c12207f02f815003ff40c105f02ec14603abc02000fa079034015c0717c04001f40f206c02d8106e803fc1f80f907703501820be05e02b01460a004c8250120041010da80518260120041010fa030414609e0480104043f20e006a03041780ba0518278122041010e683041780ba04f0274132091045634051827c13207f02080ff401920a305002701320910477f03f01780a303e010407f97023c0fa060828c0bc03e010007c03a016cb80fc06082b814604101f80bf2e828c0d4066fc05602a014609804802000f804101b80bf2e85f82000e106d83341460a004882000fa03ee0056028c13004101600872e85f81fc0ce05182000fa03ecba17e070837c1ae0a304001f407dc00a304e02400c0041010ff83841a00cd060828c140099fa060828c13c09c04d0104074021fa06082ec14609a01d7e038419a0c10518274132060e0054028c1300410140087f01c00a304c01f00820218003fc1f80ee06f03681820a304f82768c13c0980480104043740afe09e04c0104043f80f907083501980c105b828c141c00ba051826008203a010e3405b02b81580a803400ec070030017803bfc1f80f906a03041460a004f8274131f80c105d828c13e09de00518270130041010ff03f01820be057028c08203f,0x199218c617fa177d16e3167215d81599151c148f13b712e91293124a11e6114110dd106a10060fd70f810ecf0e510e080db10d5a0c7f0c330bdd0b530ae30a8a0a2709d1094408de08ac08220788073206cc0659060305a0053004e70484042e03d8035a031102c5025501ff017200f500ac00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1402 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9297 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x4001000000000018200400040000000000040080000000000000080000000004001628000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9298 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9298 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9298 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9298 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9298 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9298 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9298 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9298 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9298 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9298 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9298 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9298 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9298 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9298 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9298 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9298 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9298 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9298 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9298 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9298 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9298 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 58, refAt (1344+i.val)<9298 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1402) : refAt i<9298 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9298, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1402) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9298, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1402
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8529801ae07e6096e8032c102c00cb04290032c06cc00cb02210032c1ee400cb03070032c086c00cb04df0032c134c00cb0acf0032c11bc00cb05b10032c138c00cb02e30032c007400cb04310032c085400cb01ef0032c079400cb07590032c16cc00cb052d0032c280400cb05310032c155c00cb05890032c157400cb07e90032c289400cb014b0032c051c00cb01490032c061c00cb00c90032c2b5400cb0a810032c02b400cb0aad0032c018400cb0ad10032c1c3c00cb04f10032c212400cb08730032c20f40b91001d80d9800760442001d83dc80076060e001d810d8007609be001d85678007603de001d80f58007603ca001d83ac800760b66001d8299800760a5e001d82958007608e2001d82398007608de001d83af8007609a6001d823a800760ede001d82b48007611b6001d8199800761196001d84648007606fa001d818b800760a52001d8290800760a5a001d828f800760a62001d828e80076003a006581718019609c6006582d8801960752006581d38019600b6006583f480196144a0065809f80196104e006584188150a003b01e9000ec1d64003b05b3000ec1ee4003b0acf000ec06cc003b01e5000ec1dbc003b0529000ec28bc003b04d3000ec14b4003b0531000ec1624003b054d000ec2324003b0221000ec0c1c003b021b000ec137c003b0547000ec07ac003b037d000ec10a4003b04d9000ec0eac003b053b000ec11c4003b0473000ec11bc003b075f000ec236c003b0431000ec089c003b0215000ec07c4003b01ef000ec0c14003b04d5000ec007400cb0aad0032c153c00cb00650035c01e400d7007d0035c060400d7006b0074c03bc01d300c90074c2a0401d300e90080c21cc020304f10080c223402030a190080c0e8c020302ff0563403be0eb200ef82d9803be0a6600ef8297803be0a5600ef82b4803be0a4200ef828f803be062e00ef83dc803be060e00ef8027803be00b600ef855f803be06de00ef838180ea201d307590074c16cc01d305330074c14bc01d3052b0074c11fc01d3047d0074c285c01d30a150074c07e401d309870074c288c01d3012302a5401ae0eb2006b82d9801ae0a66006b8297801ae0a56006b82b4801ae0a42006b828f801ae0a3a006b8205801ae0852006b83b7801ae0a52006b818b801ae1196006b8199801ae0f72006b8182801ae08e2006b8239801ae08de006b83af801ae09b2006b823a801ae11ae006b8424801ae0016006b8387801ae0d16006b8449801ae01d2006b8278801ae1042006b84bc801ae10e6006b81d4801ae0742006b802d801ae00c6006b8331801ae001e05428032c11c400cb04730032c11bc00cb075f0032c2b3c00cb01b30032c079400cb08db0032c054c00cb01e90032c07ac00cb037d0032c102c00cb04290032c07bc00cb03170032c10c400cb02270032c088400cb02150032c1d6400cb05b30032c14cc00cb052f0032c14ac00cb04d90032c11fc00cb047b0032c11d400cb01ed0032c223c00cb09b30032c24d400cb08d70032c0e8c00cb02bd0032c0d6400cb080d0032c2a1400cb085b0032c0dbc00cb004f0032c032400cb0a1b0032c02bc00cb02a500fa40076159e001d80d98007603d6001d80f28007606fa001d8205800760852001d83b7800760a52001d80f780076062e001d82388007608e6001d8237800760ebe001d846d800760862001d811080076042a001d83ac800760b66001d8299800760a5e001d8295800760f72001d823f8007608f6001d800e8019609e20065845280196029a006583c28019603ea0065817d801960b7a006580b48019602d6006583458019603da0065800582122003b01e9000ec1d64003b05b3000ec14cc003b052f000ec14ac003b0acf000ec06cc003b01e5000ec15a4003b0521000ec147c003b051d000ec07ac003b037d000ec102c003b0429000ec1dbc003b0529000ec07bc003b0317000ec232c003b0333000ec11c4003b0473000ec11bc003b075f000ec236c003b0431000ec0884003b07b9000ec0c1c003b021b000ec137c003b0227000ec0854003b01f1000ec079c003b04d7000ec134c003b0475000ec2084003b0873000ec0e84003b0065000ec01ac003b02e1000ec07b4003b0a41000ec17ac003b007d000ec0414003b0289000ec26d4003b0691000ec1a24003b0621000ec114c003b0001000ec0a3c003b0543000ec0e9c003b001d0077c03bc02030a2d0080401ae10e6006b81d0801ae0ede006b8294801ae0a5a006b8298801ae0b12006b83a2801ae06fa006b8214801ae062e006b8218801ae0eb2006b82d9801ae0a66006b8297801ae0a56006b8238801ae08e6006b8237801ae0ebe006b83dc801ae09b2006b823e801ae08ea006b846b801ae1092006b8280801ae12f2006b8412801ae0016006b82fb801ae0752006b8036801ae00d605e180a38178600b605e1808781786019205e1833181786135605e1853a81786142e05e1850a81786002605e181a18178606de05e1856e8178606b205e1841b8178203db01550421407a6159e01e980d9807a603d601e980f2807a606fa01e98205807a6085201e983b7807a60a5201e980f7807a6062e01e98238807a608e601e98237807a60ebe01e9846d807a6086201e983ac807a60b6601e983dc807a601a601e9806a807a6030a01e98571807a609e201e98410807a610e601e98578807a6074201e98556807a6104a01e98424807a602aa084280d9c2b3c0367047100d9c11cc0367046f00d9c1d7c036707b900d9c1364036704d700d9c134c0367047500d9c14dc0367080700d9c14e4036706c900d9c07a4036701ed00d9c06cc12d70ae504b5c2bbc12d7076f04b5c236c12d708c704b5c0e3412d7037d04b5c14a412d7043504b5c102c12d7042904b5c031c12d700d304b5c035412d700db04b5c061412d7019504b5c2b8c12d70a7d04b5c0eb412d7028f04b5c143412d702af04b5c2bc412d70aad04b5c2bcc12d7096b057ac1c3c15eb02f1057ac0e9415eb0621057ac14040bd5) (ReplayFast.packedGroup 3 0xcb0032c032400cb0aaf0032c14b400cb00650074c14c401d307550074c1d140b11006b80d9801ae0442006b83dc801ae060e006b810d801ae09be006b8269801ae159e006b8237801ae0b62006b8171801ae03de006b8182801ae00d600e981ef803a6064a00e98419803a6104e00e9841881e3a00d7040b0035c10a400d701b30035c088400d707b90035c0c1c00d7021b0035c137c00d704d30035c2b3c00d7046f0035c16c400d702e30035c007400d704310035c07bc00d701e50035c1d6400d700650035c14a400d70aaf0035c149400d70a0b0035c148400d700d50035c147c00d7051d0035c1d8400d701ed0035c01ac01d3082b0074c0cdc01d308470074c00941285006b83dc801ae060a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2582698009608de002581718009609c6002582d88009600ca002581c5800960ef20025818980096070e002581c2800960a4a00258012801ae0a52006b8296801ae1402006b8573801ae0a62006b83f4801ae144a006b84e2801ae0292006b80c3801ae12be07ca8032c007400cb04310032c2b3c00cb01b30032c079400cb04290032c01ac00cb) (ReplayFast.packedGroup 1 0x96003a002580d9800960442002583dc80096060e0025810d8009609be002585678009603de002580f580096060a002583ac800960b66))))
def a0 : List (Nat × Nat) := [(14,0x7e02c414608002080c005c02d), (18,0xfc06882c414608002080c005a020), (217,0x3f01800b10518200082030), (246,0x9601f409a03c01800b4048011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12103a6403a60f7200e982df803a6159e00e9826b803a609a600e98280803a6051200e982f5803a6020206208035c003c00d704290035c009400d7001d0035c10c400d701b30035c088400d707b90035c0c1c00d7021b0035c137c00d702270035c085400d70acf0035c07c400d701e70035c079400d707590035c16cc00d705330035c14bc00d704d70035c134c00d7046f0035c0b8400d704a50035c17ac00d7006b0074c005c01d300e90081c21cc020702890081c1884020701030082c0324020b00a70082c0404142d010382378040e09a6010380d98040e0442010383dc8040e060e0103810d8040e09be010381708040e094a010385678040e05120103800e8040e08620103810a8040e03e2010380f78040e01aa010380c28040e0e56010380378040e0202010381e38040e0792010384af80c62020307b90080c0c1c020304df0080c13640203047f0080c11f4020304750080c07e4020309870080c0aa4020304ad0080c09b40c7900ef83ac803be0b6600ef8299803be0a5e00ef8059803be015a00ef850b803be0f9e07d48074c06cc01d30acf0074c07c401d302210074c086c01d302270074c009401d3046f0074c134c01d307b90074c0c1c01d304df0074c0b8401d304a50074c01ac01d300170074c003c01d3040b0074c10a401d3001d0074c10c401d301e50074c1d6401d304f10074c01cc01d300c90074c2abc01d3052d0074c14c401d305890074c1d1401d3055d0074c1d5401d301270074c055401d30a070074c05fc01d301810074c2b4401d30ad50556401ce09a6007383dc801ce0b6a007383c1801ce08160073826b801ce09aa00738069801ce01aa00738568801ce0e5600738039803a60aa200e9856b81d52002f07b9000bc0c1c002f04df000bc1364002f0475000bc1714002f072d000b401ae001e006b8205801ae0852006b800e801ae0862006b80d9801ae042a006b8567801ae03ce006b80f7801ae03ca006b8540801ae101a006b8410801ae0192006b8278801ae01a6006b806a801ae15a2006b8395801ae13e2006b803982ab2002f07b9000bc0c1c002f04df000bc1364002f04d3000bc11d4002f05c5000bc1adc002f071d000bc09c4002f06cb03dd4003e004a000f80d98003e0442000f83dc8003e060e000f810d8003e09be000f81138003e159e000f80f88003e03de000f80f58003e0eb2000f82d98003e09b2000f82698003e08ea000f83bc8003e0626000f82928003e0a52000f80078005e145a001781c28005e002e006b8170801ae021a006b83fb801ae070e006b84be801ae0b86006b8536801ae0f9a006b836581eea002f0759000bc16cc002f07b9000bc1de4002f0525000bc14a4002f0a2d000bc0e14002f0307000bc137c002f04d9000bc134c002f0475000bc1f2c002f0383000bc0b7c002f010f000bc0e1c002f06c3000bc21f4002f0065000bc1b2c0f75000f823a8003e08e2000f800e8003e159e000f80d98003e03d6000f81978003e0eb2000f82d98003e0a66000f82978003e0a56000f82938003e0aca000f828f8003e0a3a000f82378003e08e6000f80f78003e0626000f83dc8003e0ef2000f82928003e0a52000f85148003e1392000f82968003e0a62000f85008003e0716000f80128003e0862000f81108003e060e000f810d8003e09be000f81138003e042a000f80f88003e09b2000f82698003e002e000f83e58003e0706000f80018003e008a000f809f8003e02f6000f8007801ae070a006b8035803a606aa00e98074803be070e00ef8361803be10fa00ef836581eea01d307b90074c0c1401d307590074c26bc1359006b81c2801ae05be006b83bc801ae0a4a006b8294801ae0a5a006b8298801ae0eb2006b82d9801ae0f72006b8500801ae0716006b8182801ae08e2006b8239801ae08de006b83af801ae09aa006b8032801ae070e006b84d6801ae132e006b8176801ae1212006b846a801ae06d6006b8147801ae1526006b8255821c200cb04d90032c11d400cb02ef0032c1b0c00cb087d0032c09e40b55000f85678003e0366000f80f58003e042a000f810d8003e0862000f800e8003e0716000f80f78003e0626000f800b8003e08ea000f82388003e065e000f83ac8003e0b66000f82998003e0a5e000f82958003e0a4e000f82b28003e0a3e000f828e8003e08de000f82398003e0f72000f83bc8003e0a4a000f82948003e1452000f84e48003e004a000f81138003e0442000f80f88003e060e000f81828003e0612000f8573801aa000704750001c11cc000704710001c11bc000708970001c19cc000700030007c003c0a850017823a8005e08e2001781978005e0eb2001782d98005e0a66001782978005e0a56001782938005e0aca0017828f8005e0a3a001782378005e08e6001783dc8005e0ef2001782928005e0a52001785148005e13920017800b8019600ca00e9803c819ca00d707590035c16cc00d707b90035c1de400d705250035c14a400d70a290035c14cc00d7052f0035c14ac00d705270035c159400d7051f0035c147400d7032f0035c11d400d704730035c11c400d7046f0035c1f2c00d7006b0074c20c401d3082f02a1401ae0706006b83e5801ae0eb2006b82d9801ae0f72006b83bc801ae0a4a006b8294801ae145e006b8269801ae0a5a006b8298801ae0b12006b82a6801ae1402006b81c5801ae060e006b826f801ae060a006b8238801ae08e6006b8237801ae0ebe006b826c801ae08ea006b8081801ae027e006b84f6801ae133e006b8176801ae0ffa006b81c3801ae11aa006b8458801ae153e006b83f3801ae0d9607ba8032c11d400cb04710032c0cbc00cb07590032c16cc00cb05330032c14bc00cb052b0032c149c00cb05650032c147c00cb051d0032c11bc00cb04730032c1ee400cb07790032c149400cb05290032c28a400cb09c90032c11fc00cb047d0032c055400cb00170032c07b400cb061d0032c19cc00cb04230032c01bc00cb017b0032c1a7400cb03810032c0bfc03f1) (ReplayFast.packedGroup 4 0x74c2b3c01d301b30074c07bc01d308210074c21cc01d3006b0074c003c01d3040b0074c10a401d300250074c007401d304310074c088401d307b90074c0c1c01d3021b0074c137c01d302270074c085401d301f10074c079c01d301e50074c136401d304d30074c11fc01d3047d0074c11d401d3046f0074c16fc01d301f90074c261c01d302ff0074c12b401d302a10074c03a401df04a50077c25e401df00ef0081c180c02070a2b0081c12dc020700c90081c18f40207063f0081c034c020701850081c0bc4020702f90081c0404020708f90081c1a2c020708470081c002c0b9100ef80d9803be044e00ef8567803be03e200ef8110803be0f7200ef8183803be043600ef826f803be09b200ef823a803be004a00ef80f7803be104200ef8237803be09a600ef80f3803be042a00ef8074803be094a00ef84bc803be08fa00ef823f803be130e00ef8256803be054200ef82df803be03f200ef817f803be03f600ef8439803be05fa00ef8035803be001e00ef8205803be085200ef800e803be086200ef80f2803be08e600ef8238803be051e00ef814d803be0cb200ef8320803be0c7a00ef817c803be131a00ef8369803be01de010380648040e01a6010380c28040e0202010382988040e108e010382968040e12620103829481dc2020307590080c1624020307450080c1574020307550080c1ee4020303050080c1d640203069b0080c1acc0203))
def a1 : List (Nat × Nat) := [(1,0x2c0044014605002480c005a020009004401c004), (7,0xfc058828c10004101800b4050020), (11,0x4001fe0fc07083401920c105e02e01460a0), (50,0x4001c20d4068033c19a0c8060828c14009d), (53,0xfc058828c10004d02080c005a020), (57,0x14107e03e014608003c813407803801800bc05a029), (116,0x1f80f905d82c414608002080c005a020), (128,0xd5e17c07e03801ae0a304001e80e803c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d80698007601ae001d806c800760b6e001d834b8007608c6001d855680076136a001d820a826f200330759000cc16cc00330533000cc14bc0033052b000cc149c00330567000cc147c00330315000cc016c00330abf000cc00940731000f80d98003e0442000f83dc8003e060e000f810d8003e09be000f85678003e03e2000f80f78003e03d6000f83ac8003e0b66000f82998003e0a5e000f82958003e0a4e000f80078006600fa0019800c800760aca001d8189800760a3e001d802d80076157e001d801280e1a003301b3000cc2b3c003301ef000cc0884003307b9000cc0c1c0033021b000cc137c0033000f000cc01f40033001d000cc089c003301f1000cc006400d5007d83dc801f6060e007d8269801f608de007d83c8801f60f32007d855e801f61522007d83c9801f61532007d8270801f612fe04a48035c2b3c00d707b90035c0c1c00d704d90035c134c00d704750035c11bc00d7006b003ec1f1c00fb07b3003ec138c00fb05bb003ec195c00fb072d003ec09e40949006b8205801ae159e006b84f1801ae004a006b8035801f600b6007d83ce801f60b92007d839d801f608ee007d8498801f611e2007d8270801f60636007d815d801f604ee06048035c102c00d707590035c157400d703b90035c2a8400d705890035c24c400d708f10035c1cec00d704770035c14c400d7076d0035c0aec00d704e10035c09dc0c09002583dc80096060e0025827181c0a003301b3000cc003c003300b9000cc007400330221000cc1ee400330307000cc086c003304df000cc2b3c003301f1000cc07bc00330471000cc11cc0033046f000cc1d7c003304d3000cc11d400330081000cc0064004b033b0012c1d54004b03250012c29ac004b004f0012c0164004b005b0012c0f7c004b09130012c0d4c004b09150012c16c40e050019800780066003a001980d9800660442001983dc80066060e0019810d8006609be0019811380066159e001980f88006603de001980128006610420019800c801ae0f32006b8548801ae09c6006b813a81ada00330acf000cc07bc0033021b000cc089c00330221000cc1ee400330307000cc137c0033007d000cc01ac00330489000cc208400330873000cc0204003300b9000cc10c400330215000cc07c4003301e7000cc136400330475000cc143c00330019005fc02fc01bf052d006fc14a401bf0525006fc1dc401bf0521006fc147c01bf051d006fc2afc01bf0761006fc2b0401bf005b006fc0bd401bf029d006fc0a3c01bf0947006fc1c0c07b500bf83ac802fe0b6600bf8298802fe0a8a00bf82c4802fe125600bf82ae802fe0f6600bf84a281e7200d708210035c10c400d70acf0035c1d6400d705b30035c136400d704750035c2af400d700550035c143c00d7051f0035c148400d705250035c14a400d7052d0035c14c400d705890035c006400d705450035c24ac00d7055d0035c1ecc00d7094503ce40066081600198395800661376001980f68006600de0019800c801ae0632006b854280c3a004b001d0012c01f4004b04310012c102c004b0ad50012c05fc004b01690012c06cc004b000f0012c02fc004b02210012c1ee4004b03070012c086c004b04df0012c089c004b02150012c2b3c004b01f10012c07bc004b03050012c1d64004b05b30012c1364004b04d70012c134c004b047f0012c11e4004b04f10012c1b2c004b046b0012c122c004b0abd0012c0b0c004b05710012c11a4004b053b0012c1504004b00250035c015400d7051f0035c148400d705250035c14a400d708490035c20241375005582398015608e2005582378015608ea005582e6801560a3a0055855f801560ec20055839d8015600aa05548012c11ac004b07b90012c0c1c004b03050012c11cc004b04710012c11bc004b04750012c1734004b07590012c135c004b04d50012c134c004b02df0012c037c004b00dd0012c053c004b06ed0012c1c2c004b04a50012c1e0c004b0a130012c2b14004b02fb0012c0b9c004b011f0012c1ef4004b00250035c14c400d7052d0035c14a400d705250035c1dc400d705210035c229400d708eb0035c147c00d7054f0035c154c00d707670035c098c00d705510035c2a7c0fa50025829a800960b12002582ad800960aba0025813f8009604c6060c8007c0074001f04310007c06cc001f02210007c1ee4001f03070007c086c001f04df0007c089c001f02150007c2b3c001f01f10007c07bc001f01e50007c1d64001f05b30007c0094001f000f0035c10a400d7006b0074c03a4020b04f10082c0414028f00c900a3c2a04028f0aaf00a3c14b4028f084900a3c14c4028f014f00a3c1624028f074500a3c1d54028f00eb00a3c05a4028f06ed00a3c284c028f055d00a3c0b9c0d6d00eb80a7803ae081600eb83dc803ae060a00eb8449803ae021e00eb80758051e15aa014780b58284a020b040b0082c10a4020b00d30082c2b44020b00ef0082c0c94020b07c10082c002c112500ef806a803be081600ef8214803be086200ef856a803be15b20ad68074c01ac01d3000f0074c102c01d304290074c009401d3001d0074c10c401d301b30074c088401d307b90074c0c1c01d3021b0074c137c01d302150074c2b3c01d301f10074c07bc01d301eb0074c079401d307590074c16cc01d305330074c14bc01d303050074c136401d304d70074c11d401d308210074c21cc01d300e90077c285c01df00c90077c034c01df00d50077c035c01df00ef0082c12b4020b01030082c1624020b07450082c1d54020b0ad50082c043c020b08490082c0414028f052900a3c1dcc028f030900a3c0a3c028f050d00a3c2664028f09db00a3c0afc1381010f83dc8043e060e010f81828043e01be010f83878043e00c20a4a8082c1d64020b05b30082c1ee4020b08490082c2754020b05290082c1dcc020b099904164040e0a62010384238040e0a5a010384988040e0a5207708077c12ac01df09eb0077c0a8401df06d10077c12dc01df06350077c0a6c0c79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf82388003e08e6000f82378003e0ebe000f823f8003e08f6000f823a8003e0366000f80f28003e03d6000f80f78003e03ce000f80f88003e042a000f81108003e0436000f826f8003e001e006b81ce801ae071a006b82b3801ae0662006b83bd801ae0ed2006b818a801ae086a006b828f801ae0a4a006b8214801ae0a3a006b8294801ae0a5a006b8514801ae1402006b8298801ae1392006b800c801ae06da006b803e801ae0166006b800e801ae0192006b82e8801ae03ee006b80fa801ae01a2006b80b7801ae058a006b8261801ae05f6006b8340801ae0ab6006b809c801ae0882006b8488801ae1202006b8439813c200330475000cc11c40033038d000cc1d64003305b3000cc14cc0033052f000cc14ac00330527000cc159c0033051f000cc147400330315000cc11bc00330473000cc0cc4003307b9000cc1dec00330525000cc14a400330a29000cc27240033052d000cc14c400330a01000cc10a400330307000cc137c00330305000cc14d4003304d9000cc11fc0033047d000cc11ec003300190035c007400d705d10035c07dc00d709e30035c0b1400d701b70035c0d0400d704ad0035c156c00d700090035c261c00d703910035c029c00d700c90035c032c00d700cd0035c19d400d706770035c194c00d700f50035c045c1091001d83bd800760a4a001d8294800760852001d81c6800760eb2001d82d9800760a66001d8297800760a56001d81c7800761442001d802e800760192) (ReplayFast.packedGroup 1 0xf85678003e0eb2000f82d98003e0a66000f82978003e0a56000f82938003e0f72000f81838003e0a6a))))
def a2 : List (Nat × Nat) := [(7,0x1f80b10518200082030), (12,0x100078830417c0bc05c02b81580a304f824010004101e00c0058029), (14,0x5b02b81580a3040010407803001600a404000e), (18,0x4001e20e106a028c13e099), (42,0x16a01e80c10518240082021), (62,0x7e03501820a304f0240082021), (117,0x6af094028c10007d03c812407803801800bc05a029), (119,0x5041f00a304001f40cc04101800bc05a029), (129,0x6ae0e284a016c04c01800bc052024), (135,0xd5e12805181a809203801800bc052024)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc90057c14b4015f00cb0057c0334015f00d90057c0614015f05310057c02bc01e302030078c0e8c01e307150078c1d3401e307530078c1b3c01e300330078c23cc01e309290078c0d0c01e30a270078c110c0e2d00af82e3802be10ee00af81a1802be075200af8086827da0047046f0011c134c004707b90011c0c1c004704a50011c0b7c004701170011c11cc004705a70011c0af40047000f0011c11fc0047047d0011c11e4004706cb0011c008c015f02dd0057c02a4015f00af0078c037c01e303a30078c0e8401e301fb0078c06fc09f9002385678008e09a6002383658008e0e76002384818008e09e2002382358008e085a0023821a8008e08de002383dc8008e060e002382528008e05be0023808b8008e001e002382398008e08e20023823a8008e0b9a0023828d8008e060a002380828008e01920023815f8008e004600f18065803c6030a00f18503803c6027200f1846e803c6068600f181be803c601e209f6809cc037c0273080b009cc07fc0273020d009cc0a4c027303c5009cc248407c1011780078045e0f72011781828045e08e2011782398045e08de011783af8045e08ea011781b78045e1226011783eb8045e017e0117806f8045e086a011781b88045e05ba011780ff8045e041a011782138045e06e6011784108045e06f6011780648045e09e2011780b98045e030a0a188084c11bc021304d30084c1ee4021303070084c2b3c021308130084c1294021302df0084c11cc021304790084c11f40213000f0084c1284021305990084c169c021302bd0084c17a4021302f30084c1d64021305b30084c14cc0213052f0084c14ac021305270084c148c021304710084c11d4021305cd0084c146c021303050084c1d7c021302d50084c0424022f032d008bc244c022f07d7008bc1584022f055f008bc10d4022f00e5008bc1474022f0521008bc2724022f0117009cc205402730821009cc0a240273036b009cc21cc02730429009cc288402730371009cc03240273005d009cc032c027300d7009cc1a5c02730673009cc0bd4027302e3037f4045e0a4a011782378045e08e6011782d38045e057a011783ac8045e0b66011782998045e0a5e011782698045e08fe0117823e8045e08f2011783658045e020a0117816e8045e014e011784ee8045e0ac6011780df807ea021302d50084c11bc021304d30084c1ee4021303070084c129402130acf0084c02cc021300210084c0424022f0755008bc1d14022f0589008bc14c4022f052d008bc14a4022f0525008bc045c027304f1009cc1b2c0273042d009cc1cec02730353009cc240c02730763009cc0e2c02730675009cc032c02730035009cc03240273041f009cc10840273042f009cc22d40273066d009cc1dcc02730855009cc2664027302c5009cc07f40273048d03944045e0eaa011783a28045e0b12011782988045e0a5a011782948045e0a4a011780108045e001e011785678045e0f72011781838045e08ea011782378045e092e0117840a8045e10420117843a8045e159a011784398045e084e0117802e8045e022e0139820f804e6085e0139845a804e60ee601398513804e6040605c68084c0084021300b30084c11bc021304d30084c1ee4021303070084c12940213000f0084c2b3c021304350084c0414021308150084c2084021308730084c045c021303830084c0dfc021304270084c0324021300cb0084c19cc021302e30084c0424027307fb009cc0a3c0709011780108045e01660117816a8045e0eb2011782d98045e0f72011782148045e0192011780658045e01ae011783398045e05c6011783fd8045e05ea011781478045e0d2e0117844c8045e1332011781db8045e145a05288082c10d4020b046f0082c134c020b07b90082c0c1c020b04a50082c0b7c020b0acf0082c0c14020b04f10082c1b2c020b042d0082c1cec020b00c90082c240c020b00cb0082c0614020b06750082c19cc020b0a070082c03c4020b07cb0082c00240695006b8007801ae159e006b83ac801ae0b66006b8299801ae0a5e006b8295801ae0a4e006b83dc801ae060a006b823d801ae08f2006b81ce801ae06da006b821a801ae00d6010583b48041612060105840a804160926010583ef8041609e2010582fa804160be6010581c980416085a0105815d8041605e20105807480416071a0105805980416004201058064804160196010580b7804160cee010580738284a01d3077b0074c149401d305290074c14b401d305310074c1d6401d305b30074c1ee401d30a010074c0db401d300bf0074c037c01d3038f0074c07fc01d3020d0074c0e4401d3039f0074c1d5c1275006b83bd801ae0a4a006b8294801ae0a5a006b8298801ae0eb2006b82d9801ae0f72006b8500801ae073a006b821a801ae06da006b8007801ae0a66006b8297801ae0a56006b8214801ae00d600e982b4803a6017e00e981c7803a6015e00e98064803a6032a00e9806f803a603fe00e98106803a6072200e98410803a6073e00e98278803a60eae00e980ad81c1201bf047d006fc11ec01bf0473006fc11c401bf059d006fc14240c4d00bf823e802fe08f600bf8239802fe08e200bf8102802fe0b9e00bf82848189a00d704290035c0db400d707b90035c11fc00d7047b0035c0b5400d700b30035c008400d700c90035c007400d700d10035c174400d7048d0035c02fc00d701f70035c01ac01bf02c5006fc126c01bf04a3006fc19f401bf0391006fc00e406ad00bf8059802fe0eb200bf82d9802fe0f7200bf83bd802fe0a4a00bf8294802fe145e00bf8269802fe0a5a00bf8298802fe0b1200bf82a6802fe140200bf826c802fe073600bf829d802fe041200bf80fe802fe073e00bf81c8802fe0eca00bf83ab825da00d7048d0035c1ee400d705d10035c1dec00d705250035c14a400d7052d0035c14c400d707590035c16cc00d70a010035c0db400d7047f0035c11ec00d701f70035c07d400d702c50035c130c00d706810035c13a400d709090035c145c0731) (ReplayFast.packedGroup 4 0x1ae100e006b83dc801ae0eb2006b82d9801ae0ec2006b828e801ae0a3e006b8290801ae0a4a006b8294801ae13a2006b803e801ae0a5a006b8298801ae1402006b8192801ae086a006b8188801ae001e006b8299801ae0a5e006b805f801ae01be006b82e4801ae05ba006b80ff801ae041a006b8213801ae0192006b82b1801ae1042006b8193801ae032a006b8278801ae0eae006b80ad801ae02e604f28011c003c00470acf0011c1ee4004703070011c134c0047047d0011c11e4004704730011c11bc0047006b0011c1284004708130011c17a4004705990011c1294004702f30011c169c004702df0011c0424004701170011c008c015f03af0057c02fc015f00df0057c0ef4015f02dd0057c07fc015f020d0057c109c015f03c90057c2084015f03ed0057c10bc015f04110057c13c4015f06cb0057c056c015f00c90057c1cec015f00d90057c0d4c015f002d00494008e08de002382698008e0f72002381838008e094a0023816f8008e022e002382398008e0b4e0023815e8008e001e002385678008e004600af824b802be102a00af8410802be10e600af8057803c6041a00de8057c10d4015f07590057c16cc015f05330057c14bc015f052b0057c11cc015f04710057c11bc015f04750057c1734015f051b0057c1ee4015f03070057c15a4015f076f0057c2324015f08dd0057c0df4015f03a10057c286c015f05290057c10a4015f))
def a3 : List (Nat × Nat) := [(17,0x10007e03501820a304f024010004101800b0040011), (53,0xfc057828c13c0900400104060010), (95,0x30416e0b0057828c13c090), (111,0x17c0b0057828c13c090), (116,0xd406082c015e0ac051827812007d03c812408202c), (130,0x1f80f806a03301820a304e824010007d036010407c030010004401c00c), (132,0x2000fc06a030415a0a304f024010004101800bc040011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cd0077c146c01df05290077c03bc02a7052500a9c008402a7052102af4053e091a014f83dc8053e08fe014f823e8053e08f2014f82398053e0b7e014f824d8053e03fa014f827e8053e00d6014f80fd8053e0456014f80de81b4a029307b900a4c17440293021904ec403be0ee600ef8294803be0a4a00ef8290803be0a3e00ef8278803be085a00ef856c803be030a00ef806b803be01aa00ef8065803be0f7200ef8183803be08e600ef8238803be08de00ef823a803be0b9a00ef823d803be08f200ef84f8803be0ef600ef833d803be0cf200ef84a6803be08b200ef8525803be01de01498298805260ef20149848180526141a0149839d805260eda014982aa805260026070880a3c1dcc028f052900a3c1494028f052100a3c147c028f00d500a3c033c028f04a100a3c128c028f09f100a3c1dec028f055500a3c004c028f003904a9404b6091a012d83dc804b6060e012d8182804b60eb2012d82d9804b608f2012d8116804b6045e012d8463804b6096a012d8259804b613a2012d852a804b609be012d83fa804b60042012d827e804b60a52012d83b9804b60942012d8292804b6109a012d83bd804b60cf6012d833c804b6129a012d822c8292a022f0807008bc02bc022f04f1008bc10b4022f000f008bc02fc022f07b9008bc0c1c022f0759008bc16cc022f01170096c231c025b04b30096c2744025b0abd0096c2abc0191011784038045e015e011782788045e085a011780078045e017e011782468045e0f72011782e88045e09b20117823f8045e08f60117823a8045e00fa011780648045e05ba011780fb8045e03ea011782618045e095a01178035803c601e2011780598045e015203a28078c0dbc01e300a701b9401ae08fe006b823e801ae093609868020c201c008307590020c16cc008305330020c14bc0083052b0020c1ee4008303250020c1d84008303110020c10d40083051d0020c147c008305210020c1494008305290020c27440083007d0020c01ac008305690020c02cc008300410078c02bc01e304f10078c10b401e300c90078c201c01e300af0078c13c401e307dd0078c134c01e307610078c147401e3051f0078c148401e305250078c14a401e3052d0078c14c401e305890078c153401e307590078c16cc01e307b90078c280401e309d10078c136401e303230078c14ec01e303110078c0c9401e30acf0078c14cc01e3052f0078c05bc01e301950078c03c4022f0327008bc206c022f0765008bc1d5c022f058d02b1403c608d600f18216803c6091a00f183dc803c60ba200f183b0803c60a3a00f1828f803c60a4200f18292803c60a5200f18296803c60a6200f183ac803c60b6600f18500803c613a200f18183803c60a6a00f1826c803c608fe00f1823d803c608ea00f18159803c6041200f180fb803c603ea00f1817d803c6098600f18385803c6120200f18256803c609d200f182ad803c6063600f18089803c6064200f18271803c604f6071c8057c201c015f08730410401060622004183ac801060b6600418299801060a5e00418295801060ec20041828e801060a3e004182908010600d6004182b480106016600418403801060f7200418292801060a52004184e88010600fa00418296801060a620041850080106064a0041821a80106001e00418567801060b9200418213801060192004180688010601b20041806d8010602de004180c280106032a00418057801060566004180788010609e20041824b80106102a0041842980106022e004182b18010608220041849c801060066004183a9801060082012d80bb8026a022f0759008bc16cc022f07b9008bc1d84022f051d008bc147c022f0521008bc1494022f0529008bc2804022f09d1008bc14b4022f0531008bc151c022f0589008bc0c44022f0533008bc14bc022f052b008bc149c022f0523008bc11fc022f047d008bc11cc022f05bf008bc126c022f0203008bc07ec022f022b008bc261c022f02c9008bc1b4c022f01d5008bc076c022f054b008bc239c022f055d008bc04b40d8100f18403803c6159e00f18159803c60b9200f18213803c6062200f183ac803c60b6600f18299803c60a5e00f18295803c60ec200f1828e803c60a3e00f18290803c60ad200f18059803c60a4a00f18294803c60a5a00f18298803c60f7200f184e8803c6064a00f1821a803c6060e00f1826c803c608fe00f1823e803c608ea00f18239803c608d600f1808b803c601e2014782df8051e0936014780fc8051e130e014780fd8051e05fe014782568051e0da6014783a38051e0202014781758051e03b6014782718051e0b8a06568078c11ac01e305c90078c1d8401e3051d0078c147c01e305210078c149401e307590078c16cc01e305330078c14bc01e3052b0078c158c01e301390078c28ec01e300f100a3c124c10a5013983b0804e60a3a0139828f804e60a4201398292804e60eb2013982d9804e60a6601398297804e60ac601398208804e60a5201398296804e60a62013983dc804e61402013983ee804e602be013980ae804e60ea601398524804e60082013980ba8026a022f046b008bc1724022f0427008bc1d64022f05b3008bc14cc022f052f008bc14ac022f0761008bc1474022f051f008bc1484022f0569008bc02cc022f0525008bc14a4022f052d008bc14c4022f07b9008bc2804022f0435008bc1f74022f0213008bc080c022f0563008bc1044022f00f1008bc057c022f015d008bc1d4c022f0a49008bc0104022f0175004d403c60b9200f183b0803c60a3a00f1828f803c60eb200f182d9803c60a6600f18297803c60a5600f183dc803c6060e00f1823d803c608f200f18385803c6147600f1818d803c6141a08528057c1f74015f04d30057c1d84015f051d0057c147c015f05210057c1494015f05290057c14b4015f05310057c1624015f054d0057c1d64015f05b30057c1ee4015f0a010057c2744015f04d90057c0c8c015f053b0057c0c2c015f02d10057c0c9c015f07650057c1d5c117d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xef82d9803be0a6a00ef83dc803be05a200ef826c803be021200ef8077805ee0a5a017b8571805ee0a62017b82c4805ee02a6017b8500805ee1052017b8415805ee0e8a017b82a6805ee042e017b8104805ee0a76017b83e9805ee154a017b83b2805ee02ea017b8425805ee0eae017b8357805ee06ee017b82ad805ee118a080e80bac11ac02eb0a09045e4054e08d6015382468054e0f72015382e88054e060a015383ac8054e0b660153823f8054e08f60153823c8054e03ee015380fa8054e05f6015382618054e0e16015382de8054e09d2015381788054e0e76015382f98054e1092015381b58054e0702015381aa8054e101201538095824ba01df04730077c11c401df046f0077c11d401df) (ReplayFast.packedGroup 2 0xef8403803be008200ef8007803be017e00ef821a803be022e00ef806a803be01ae00ef80c2803be015e00ef8278803be085a00ef856c803be025a00ef8567803be029200ef8011803be09a600ef8365803be029e00ef80ca803be02de00ef8067803be08d600ef8246803be0eb2))))
def a4 : List (Nat × Nat) := [(32,0x7e028c13c0900400104060010), (53,0x1b60c105f02ec146041), (87,0xfc07c82dc146090), (119,0x7e02dc14609e04802000fa04101f00c005e020), (120,0x1740ae051827808203f), (139,0x2800fc05b828c13c0900400104078030), (150,0x5f025c12c06a830416e0ae051827810007d03200f8060011), (156,0x9d02e814609003e81e40ee03e01e00dc03e010), (163,0x1970afe14106082f41740ae018008003e011), (164,0x2020f106082dc146041), (167,0x10007a03041760b7058028c13c041), (169,0x19742f817808e03d01820be05d02dc1600a304f02000fa07901e00e0050020), (186,0x5f82f008003f81f40f207203701900bc05401f00e0044012)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18784108061e0ef2018781978061e06d6018781c48061e0a4a018780108061e0a52018782968061e1452018785178061e11820187817a8061e15ce018782ab8061e0b62018782868061e0ff6018782c08061e04b60187811f8129202ff00d700bfc035402ff00d300bfc1ee402ff030500bfc017402ff040b00bfc23e402ff099d00bfc24c402ff0ad500bfc07b402ff084700bfc292c02ff07d700bfc113c02ff0021044c405ee02ba017b801e805ee086a017b8403805ee00fa017b8027805ee0082017b8567805ee0eb2017b82d9805ee0a66017b8297805ee0a56017b83dc805ee0f0a017b83b8805ee0ad6017b819a805ee0a52017b8290805ee1452017b828f805ee0a3a017b80bd805fe056e017f840a805fe0046017f852981de202f7004f00bdc1d6402f705b300bdc14cc02f7052f00bdc14ac02f7056b00bdc148402f7051f00bdc147402f707b900bdc1dc402f7052900bdc28a402f7004100bdc0dc402f7015d00bdc1e1402f7002100bdc0cd402f700cb00bdc00f402f7043500bdc201c02f7007d00bdc003c02f70acf00bdc149c02f7052300bdc0c1c02f7047300bdc11c402f7046f00bdc11d402f705cd00bdc134c02f7047b00bdc11e402f704f100bdc1b2c02f7046b00bdc05ec02ff03b300bfc045c02ff002300bfc294c02ff037f00bfc240c02ff049300bfc283402ff073b00bfc0ed402ff06fd00bfc004c0e11017b8027805ee0ee2017b8294805ee0a5a017b8298805ee0b12017b83a2805ee0082017b81b8805ee02ba017b83ac805ee0b66017b8299805ee0a5e017b8295805ee0f0a017b8010805ee0776017b82b5805ee030a017b801e805ee100e017b803e805ee159e017b817b805ee09b2017b80bd805fe0046017f83bd805fe0b0e017f8409805fe112a054480bdc061402f700d700bdc01bc02f709db00bdc222c02f7067900bdc11641559015d801e80576086a015d84038057600fa015d8027805760082015d800780576159e015d83dc80576060e015d82698057608de015d806f805760432015d81098057603fe015d8106805760046015d84108057609e2015d82168057608d6015d806480576030a015d80ca8057615b2015d80ac80576077e015d83b8805760766015d8490805760a52015d817980576154a015d82d881cba02b3018500acc05bc02b300d900acc1d6402b305b300acc14cc02b307b900acc0c1c02b3047b00acc11e402b3010900acc1dcc02b303cb00acc2b8c02b308eb00acc0e0402b30a0d029f4042609a6010983c18042608d6010983dc8042609ae0109826a8042608220109844580426012a010982a8804261496010983e98042611d60109844a8211a012b015d004ac16f4012b0455004a400f6100e003d803e800f6009e003d8020800f6001e003d8238800f608e6003d8237800f60ebe003d83dc800f605a2003d823a800f60676003d81f4800f60eaa003d8489800f6077a003d83a2800f6084e003d82c4800f613a6003d8518800f60212003d806f800f60432003d80ff800f6041a003d8011800f60792003d8410800f607da003d8218800f60822003d8278800f602b6003d84ca800f60192003d8461800f601b2003d801e805660e62078e8084c013c021303bd0084c109c021304710084c11cc0213046f0084c1d7c021304750084c244c021308070084c01f4021300410084c003c02130acf0084c0ebc021300210084c042402b3011700acc008c02b3043100acc032402b3075500acc1d1402b3058900acc14c402b3052d00acc14a402b3052500acc148402b3051f00acc147402b307b900acc274c02b3033b00acc201c02b3030700acc134c02b3047b00acc11e402b300cb00acc294c02b3038b00acc240c02b3081500acc124c02b30a0d00acc1b2c02b303d100acc1cec02b3070900acc004c06cd011785678045e04320117815982032021300410084c11c4021304730084c11bc0213075f0084c11d4021309130084c0ebc021300210084c1d54021307450084c1624021305310084c14b4021305290084c14940213004f0084c0ef4021304270084c0fa40213033b0084c201c0213007d0084c003c02130acf0084c0f240213042f0084c0324021300d70084c0364021300db0084c03bc021300230084c1dec021302250084c0adc021302b30084c204c021304f10084c0fb402130acd0084c0174141d00ef8208803be09a600ef83dc803be0e8a00ef82c4803be0f1600ef83c1803be13a600ef826b803be09aa00ef8460803be13b600ef822c803be139a05508027c0104009f08070027c003c009f0acf0027c11c4009f04730027c11bc009f075f0027c1ee4009f04d70027c1354009f04d30027c11d4009f00bf0027c02bc009f01490027c04b4009f00ef0027c0ebc009f07550027c244c009f07450027c013c021300210084c1624021305310084c1e2c02130a550084c14b4021307830084c1b2c021300230084c0424022f014f008bc10c4022f03c9008bc27c4022f011700acc035402b300d700acc036c02b309db00acc19e402b3045900acc154402b309cd00acc117402b304150347404b6091a012d83dc804b60ba2012d8183804b609b2012d823f804b608f6012d823a804b605ba012d8078804b603ee012d80fa804b60936012d8035804b60986012d826f812b201df08070077c02bc01df04f10077c10b401df04350077c045c01df0ad90077c061401df00d70077c035401df000f0077c02fc01df00410077c04b401df007d0077c003c01df08070077c2b3c01df01490077c134c01df00af0077c010401df00bf0077c10d401df01170077c035401df00d70077c061401df04f10077c10b401df0ad90077c04b401df06cb0077c053c01df016f0077c033c01df046b0077c123401df07590077c16cc01df05330077c1ee401df03070077c11ec01df04790077c008c01df00ef00acc1dbc02b303a300acc14a402b3094d00acc2b8c02b30aad00acc0df402b3015300acc283402b3020900acc14fc02b303b100acc05640e15) (ReplayFast.packedGroup 3 0x7b900dec0754037b077900dec0cbc037b038900dec06f403b7052500edc230403b70a2902944075602de01d58065807560f7201d5818380756060a01d5826a8075608f601d5823c80756120601d5824980756141a01d584c2807560bea01d5839d8075605e201d5815d80756142601d5833a807560cee01d580098075601ce035c80dec0bd4037b07b900dec0c1c037b075900dec16cc037b04d700dec1354037b04d300dec11bc037b077900dec1494037b052900dec14b4037b0ae700dec155c037b05b100dec181c037b060900dec17c4037b050102f54061e08e6018782388061e0c92018784038061e0f72018781838061e0eb2018782d98061e09b2018782698061e08ea018782378061e102a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17f8238805fe08de017f823a805fe0b9a017f828d805fe0f72017f8183805fe060a017f823d805fe08f2017f80bf8061e030e01bd8278806f615b201bd80de8076e004201db81968076e0ac201db81b58076e0a3a01db82498076e141a01db84e48076e01c208e480dec134c037b06cb00dec0b4c037b00d700dec201c037b075900dec16cc037b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x17f80bd805fe01ae017f80ae805fe007a017f821a805fe009e017f8007805fe159e017f83ac805fe0b66017f8299805fe0a5e017f8295805fe0a4e017f8291805fe08e6) (ReplayFast.packedGroup 0 0x17f8403805fe00fa017f8020805fe0046))))))
def a5 : List (Nat × Nat) := [(30,0x1f80d4051827812008003e010407c030), (39,0x7e02dc14609e0480200082030), (74,0x5e026c0b604001f40f206701f00e006e032), (119,0x3a004e825c0ba057028c0e403e01e00ec06e03001780b402400e), (132,0x5f02f013607f02d814608003e81e40c803e01d80e006e02d), (139,0x2020fc06082ec146041), (150,0x30416e0ae051827808203f), (172,0x14107f02e81700b6058028c10007d03c819007c03c01c00dc06002d), (174,0x1f80d4057828c13c090040010407c030), (189,0xa083f01a80a304f024010004101f00e006c030), (191,0x14108003f01a80a304f024010004101f00e006002f), (234,0x5041e80f106082d81600ae054828c12008003e81e4070030016808002200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f8480805fe0fee017f8577805fe0922017f8575805fe09be017f80fb805fe03e6017f8151805fe093a064c80bdc14a402f7052500bdc148402f7051f00bdc1fe402f7013500bdc1dcc02f7067f00bdc0b2402f7003b00bdc155402f7049f0433405760f72015d83ac805760b66015d84e8805760a52015d8292805760a42015d828f80576086a015d852a80576060e015d82398057608e2015d82378057608ea015d82e68057600ea015d80648057601a6015d806a8057602de015d80c280576028e015d82a98057602ba017b840a805ee0926017b852d805ee09e2017b826f805ee05e2017b8250805ee0936017b8251805ee1426017b84f8805ee0ee6017b82aa805ee10c607a880aec10d402bb07b900aec1d6402bb05b300aec274402bb052900aec149402bb007500aec032402bb00d500aec033402bb030700aec12bc02bb04b100aec0c1402bb022f00aec08b402bb07f700aec057402f704df00bdc233402f7022500bdc123402f7022300bdc176c02f7077100bdc266402f7081100bdc28e402f7011d00bdc105c0e49015d8463805760f72015d83ac805760b66015d84e8805760a52015d8292805760a42015d828f805760a3a015d821a8057614aa015d84158057608e6015d82388057608de015d823a805760b9a015d8250805760936015d8251805760ef6015d84f8805760ee6015d82aa805760e56015d84778057613c20a7e80a3c231c028f07b900a3c1d64028f05b300a3c2744028f052900a3c1494028f0a5500a3c0c1c028f030500a3c08bc028f022d00a3c1254028f08cf00a3c137c028f07f700a3c1284028f049b00a3c1dec028f09f100a3c1dcc028f040b00a3c1cac028f094d00a3c043c14fd00758290801d60a3e00758239801d608e200758237801d608ea007582e6801d6085600758214801d60042007582a9801d60f4207788027c1ee4009f07590027c16cc009f09d10027c14a4009f05250027c1484009f051f0027c0c14009f03070027c08b4009f022f0027c1fd4009f04730027c11c4009f046f0027c11d4009f05cd0027c1b24009f05390027c0104009f003d0027c0344009f00c90027c10ac009f04290027c0084009f05530027c1e840ef1004183dc801060eb2004182d98010613a200418294801060a4a00418290801060a3e0041818280106060e0041811680106045e004183fa801060966004182398010608e2004182378010608ea004182e680106151e00418025801060e760554801ec1ee4007b06c9001ec14e4007b0759001ec16cc007b09d1001ec14a4007b0525001ec1484007b051f001ec2954007b0589001ec1d14007b0307001ec12bc007b04b1001ec0c14007b022f001ec08b4007b02e5001ec11cc007b0471001ec11bc007b0475001ec1734007b047d001ec11ec007b003d0020c137c008302110020c126c0083021d0020c087c008304a30020c189c008306250020c1dcc008305db0020c1554008302bf0020c0a44008308110020c00e40083079f03e9400f60f72003d8364800f60a72003d8292800f60a42003d828f800f608e6003d8238800f608de003d823a800f60b9a003d83ac800f608fa003d823d800f6044a003d8246800f6092a003d8111800f60426003d83b8800f60aa6003d82ed800f60c4e003d8016800f61022003d815f800f612120680800fc003c003f0acf000fc1ee4003f0307000fc0c14003f0807000fc0104003f004f000fc0084003f0023000fc007c007b022d001ec08bc007b04b3001ec1fd4007b07eb001ec2af4007b0435001ec0324007b003d003ac037c00eb0211003ac084c09bd003d83dc800f60eb2003d82d9800f613a2003d8294800f60a4a003d8290800f60a3e003d8069800f6019a003d83b8800f6060e003d8182800f6045e003d8116800f608e6003d8238800f608de003d823a800f60b9a003d801e801d609be0075824a801d60926007582a9801d60fee007584cc801d6005a0962801ec126c028d002383ac8008e0b66002382998008e0a5e002382958008e08e6002382388008e08de0023823a8008e0b9a0023828d8008e05ba0023806f8008e1436002385108008e0a42055e800fc201c003f007d000fc2b3c003f004f000fc0084003f003d000fc10d4003f001f006440086084e002182168008608520021827880086102a037e800fc05bc003f015d000fc00f4003f0435000fc201c003f007d000fc013c003f0041000fc003c003f0acf000fc0bdc003f07b9000fc0c1c003f04d5000fc134c003f047b000fc11e4003f046f000fc05ec003f001f0010c0894004302b90010c0adc004302b30010c045c004304f10010c2b64004301590010c11ac004307830010c008c0043017f0010c008400eb007500c3c2834030f098500c3c1294030f02f100c3c204c030f088701cf405fe06ee017f81bd805fe06e6017f80b981b1200eb016f003ac035c00eb0435003ac01d402ff077300bfc0e0402ff03cb00bfc0f1c02ff05b700bfc224402ff06c500bfc11941559007580b7801d601b20075806b801d608e200758239801d608de007583af801d609b20075826b801d609aa00758208801d6012a0075803f801d611aa007581f5801d60b0e007582db801d600ea0550803fc065400ff00d9003fc056c00ff09a7003fc283c00ff007f04504008e0752002381d88008e0746002380b981b12003f017b000fc0614003f00d5000fc034c003f015d000fc00f4003f0435000fc201c003f007d000fc013c003f0041000fc1d64003f05b3000fc14cc003f052f000fc14ac003f07b9000fc008c003f017f000fc15a4003f076f000fc0ccc003f08cb000fc0dbc003f0521000fc14a4003f051f000fc14b4003f0a2f000fc1474003f0531000fc006c003f001f00c3c0df4030f0ae300c3c102c030f04f100c3c07b4030f082100c3c2124030f0af100c3c20941495001f84038007e001e001f85678007e09a6001f840a8007e09e2001f83658075200370475000dc11cc00370471000dc11bc0037001b000fc007c0a85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8c70019c00cc026f0a8f009bc0144026f004b009bc0104026f08cf009bc1574026f0555009bc09a4026f0aef009bc06940fc100338567800ce001e0033800f800ce0f7200338182800ce060e00338116800ce045e003383f5800ce086a00338027800ce118e003383ac800ce0b66003384e8800ce0a5200338292800ce0a420033828f800ce14aa003381f7800ce0fea0033825a800ce096200338239800ce08e200338237800ce08ea003382e6800ce08fe0033823d800ce02ba0033829b800ce0a7200338282800ce004e00338130800ce01a20033806b800ce02de003380bd800ce0ea20033809b800ce113e00338340800ce0aa600338162800ce0066017f8224805fe088a017f8467805fe0ee2) (ReplayFast.packedGroup 2 0x6707b90019c1d64006705b30019c2744006705290019c1494006705210019c147c006703050019c0c1c0067022d0019c08bc006707eb0019c10d400670a550019c1624006707f50019c007c0067000f0019c2b3c006704730019c11c40067046f0019c11d4006705cd0019c013c0067))))
def a6 : List (Nat × Nat) := [(13,0x160014601f009004401e004), (15,0x3f014609e0480200082030), (16,0x1e20c105b028c082039), (17,0x2d81600a304f024008203f), (25,0x7e035414609e040010407c030), (30,0x4781e20d505802bc14609102080f804001f), (32,0x1aa0c10518278082021), (58,0x17e01e20c10518244082039), (63,0x5041740b604001fc0fa07902080f807603801b80c005e020), (163,0x5f025812806a83041600ae051826412208003e80f0070030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36d00bfc212c02ff06af00bfc1bc402ff037700bfc156c02ff04a500bfc09ac101d00c585678031608e600c582388031608de00c5823a803160b9a00c5828d803160abe00c580bd8031604c200c58290803160a4a00c58294803160a5a00c58298803160eb200c582d9803160f7200c58500803160ebe00c58489803160a6600c5818380316060a00c582698031608fe00c5823d8031608f200c5840a8031614b600c584678031613ae00c585068031609e200c583658031605e200c58471803160f7600c58032803160a7e00c5823580316091600c58062805fe06ee017f808f805fe0586017f8456805fe109608b280bdc1d6402f705b300bdc14cc02f7052f00bdc14ac02f7052700bdc10b402f7042900bdc13c402f7081502b24058e032a016383ac8058e0b66016382998058e0a5e016382958058e08e6016382388058e08de0163823a8058e0b9a0163828d8058e0abe016382908058e016a016382b48058e0ebe016384898058e086a016380248058e00660163800f8058e159e016380648058e026e016382708058e102a016381b58058e02ba016380b08058e129207b480b0c09dc13f5015d80c6805760316015d82398057608e2015d82378057608ea015d82e6805760a36015d82af805760a42015d8292805760a52015d8296805760a62015d83ac805760b66015d8299805760f72015d81838057609a6015d823e80576094a015d829f805760cbe015d81b6805760816015d856a8043a026f07b9009bc0c1c026f04d9009bc134c026f0475009bc11bc026f00c5009bc1cec026f0797009bc1b0c026f097d0252403160f7200c581838031609b200c582698031608ea00c58237803160f7600c583da803160b8600c583e6803160cba04a4805bc11cc016f0471005bc11bc016f0475005bc1734016f051b005bc157c016f0521005bc1494016f0529005bc14b4016f0531005bc1624016f0745005bc1f4c016f07db005bc134c016f054d005bc1d64016f05b3005bc1ee4016f0a29005bc14cc016f052f005bc14ac016f0527005bc148c016f0561005bc1474016f04d9005bc0de4016f053b005bc0cb4016f0307005bc1d7c016f047b005bc11e4016f0375005bc2a94016f0a69005bc063c016f0197005bc200c016f0565005bc2054016f0a5b005bc233c016f0a0d005bc13c4016f02f1005bc238c016f053f005bc10b4016f011f0509402d608e600b58238802d608de00b5823a802d60b9a00b5828d802d60abe00b58290802d60a4a00b58294802d60a5a00b58298802d60b1200b583a2802d60eb200b582d9802d60f7200b58500802d6145200b58299802d60a5e00b58295802d60a4e00b58291802d60ac200b5828e802d60ebe00b58489802d6086a00b58196802d6009200b5800f802d6159e00b58364802d60a7200b5805a802de040a00b780ff802de041a00b78010802de0ad600b782b1802de0fa600b78552802de082200b780b9802de032200b780c9802de033200b784cd802de013600b781ff802de0a8600b78398802de02c600b780b0802de0ea600b78556802de104600b78230818ea016b07b9005ac007c016b0acf005ac1b24016b0539005ac11cc016b0471005ac11bc016b0475005ac1734016b051b005ac157c016b0521005ac1494016b0529005ac14b4016b0531005ac1624016b0745005ac1d7c016b0913005ac10d4016b0759005ac16cc016b0533005ac14bc016b052b005ac149c016b0523005ac1584016b0049005ac00cc016b000f005ac11f4016b047b005ac1894016b0291005ac1f4c016b080d005ac2a94016b0563005ac0654016b0197005ac0664016b0173005ac02cc016b04f1005ac0adc016b0497005ac2054016b0991005ac0dac016b08e1005ac10a4016b09f5005ac0324016b0377005ac0b3c016b0053005ac154c016b0275005ac2144016b0269005ac09d4016b0497005ac0adc016b07b9005ac1364016b0475005ac2174016b09cf045b402ce08e600b38238802ce08de00b3823a802ce0b9a00b3828d802ce0abe00b38290802ce0a4a00b38294802ce0a5a00b38298802ce0b1200b383a2802ce0fa600b383dc802ce060a00b3817e802ce143200b383eb802ce11d600b381b8802ce091a07008024c007c0093000f0024c2b3c009307590024c16cc009305330024c14bc009304730024c11c40093046f0024c11d4009305cd0024c146c0093075f0024c1ee40093047d0024c11ec009302dd0024c0124016709130059c157c016705210059c1494016705290059c14b4016705310059c1624016707450059c02a4016706c90059c1894016705390059c0a44016707d30059c2034016700ab02b1402a608e600a98238802a608de00a9823a802a60b9a00a9828d802a60abe00a98290802a605ba00a983ac802a60b6600a98299802a60a5e00a98295802a60f7200a98510802a601e200a982b4802a60ba200a98096802a60b7e00a9805a802a60a6e00a9829c802a606f600a98130802a60faa00a9821682b82009302dd0024c00cc0093001f0024c003c00930acf0024c1d64009305b30024c14cc0093052f0024c14ac009304710024c11cc0093046f0024c1d7c009307b90024c13640093047d0024c11e4009304750024c0124015300b30054c02dc015300a90062c013c018b0a1b0062c03c4018b076f0062c236c018b08c90062c1cd4018b08d90062c04b4018b05290062c10d4018b07c30062c14dc018b05390062c0314026f052d009bc0eb4026f0261009bc1434026f028f009bc0614026f0531009bc11ac026f0adf009bc151c026f04ad009bc152c026f02a5009bc2b0c026f07bd009bc0bcc026f0481009bc123c026f05e905724013e0f72004f823e8013e08f6004f83648013e0c4a004f829c8013e0522004f840680f2a0067000f0019c2b3c006707b90019c0c1c006703050019c11f40067047b0019c08b40067022f0019c2954006707f50019c1624006707450019c00cc009f02dd0027c02cc009f00b70027c231c009f07d30027c0a440c49) (ReplayFast.packedGroup 4 0xb1c1d6402c705b300b1c14cc02c7052f00b1c14ac02c7047300b1c11c402c7046f00b1c11d402c705cd00b1c146c02c7055f00b1c148402c700b500b1c15a402c707db00b1c134c02c7052500b1c14a402c7052d00b1c14c402c7058900b1c153402c704d900b1c0de402c7053b00b1c1d1402c707d300b1c1d9402c7075f00b1c244c02c7032d00b1c012402c7003300b1c007c02c7000f00b1c2b3c02c7021700b1c084402c7021900b1c084c02c700b700b1c05ec02c7016300bfc05fc0317018700c5c29b406ed018782928061e0a52018782968061e0a62018782c48061e0e8a018783e98061e0eb2018782d98061e0f72018785008061e0a66018782978061e0a56018781688061e12e2018784258061e10360187845f815aa02ff000f00bfc007c02ff003300bfc031402ff036b00bfc2b3c02ff047300bfc11c402ff046f00bfc11d402ff05cd00bfc146c02ff055f00bfc05ec02ff016300bfc1d6402ff05b300bfc14cc02ff052f00bfc14ac02ff052100bfc02d402ff056900bfc1f6c02ff04d300bfc149402ff052900bfc14b402ff053100bfc162402ff054d00bfc136402ff037900bfc14ec02ff076500bfc1ee402ff0a0100bfc1d7c02ff091300bfc10d402ff032d00bfc012402ff030700bfc14d402ff02d100bfc11f402ff04f100bfc1b2c02ff046b00bfc04dc02ff00c900bfc05bc02ff0ae300bfc05d402ff))
def a7 : List (Nat × Nat) := [(25,0x3f01aa0a304f0200082030), (36,0x3f014609e040010407e030), (39,0xfc07882f81600af05182440fc03a), (84,0x1e20ae051827812208003e810407e01e), (89,0x17c0bc03f81820be051827810007d03d01e407801e), (90,0x7e02bc14609e040010406001e), (91,0x7f03c419c0c105c02c014609e04882000fa04101f00c005e01e), (98,0x10007e035019e0c105e02e01600a9051828013c09104001fc08201e), (155,0x10007a035019e0c105e02e01460a004f0244082021), (174,0x5fc1e20d4064030414609e04881f407803801800bc05201e), (176,0x1f20f50648280132091), (177,0x1fc0fc06082fc14609e040010406001e), (189,0xba20f1060828c082039), (195,0xbf217e07f03f01820a304001f40dc064030810407c012)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19183af8064612260191829580646016a019182b48064602c60191809b8064601660191824d806460ac6019182508064606da01918037806460a4e019182918064609460191847080646043e019180bf806460f720191829480646140201918296806460a62019182a380646086a01918235806461146019182a580646031a019181bb8064613ea0191809480646030a074680c6c07a4031b07b900c6c0c1c031b04d700c6c134c031b046f00c6c1adc031b0aa900c6c1294031b05eb00c6c08dc0c1500b78239802de08e200b78237802de08ea00b782e6802de0a3600b782af802de0a4200b78292802de0eb200b782d9802de0a6600b78297802de159e00b78007802de003e00b78019802de009200b783af802de122600b78295802de016a00b782b4802de02c600b7809b802de016600b7824d802de0ac600b78250802de06da00b78037802de0a4e00b78291802de094600b78470802de043e00b780bf802de0fb600b78269802de0a5200b78296802de0a6200b782c4802de0a9a00b783a2802de0f7200b78500802de086a00b7826c802de06f200b7829d802de065a00b783e9802de016e018d83b28063602e6018d802180636030e018d845080636125a018d81bb80636088e018d8536806360ea6018d82788063608d608a28021c01bc008701950021c0634008701930021c03240087096d0021c010c0a1500b383ed802ce09a600b38239802ce08e200b38237802ce08ea00b382e6802ce0a3600b382af802ce0a4200b38292802ce0a5200b38296802ce0a6200b382c4802ce0a9a00b383a2802ce0eb200b382d9802ce0f7200b38500802ce0ebe00b38489802ce086a00b3826c802ce06f200b3829d802ce159e00b3817b802ce0a6600b38297802ce045600b384f3802ce057200b38159802ce022e00b382c3802ce09e200b381bb802ce0ac600b383b2802ce12e200b380b9802ce032e00b380cc802ca02c7047300b1c11c402c7046f00b1c11d402c705cd00b1c146c02c7055f00b1c05fc02c7052100b1c149402c7052900b1c10d402c7075900b1c16cc02c7053300b1c14bc02c707b900b1c14dc02c7019100b1c177c02c70195053e404de0eb2013782d9804de0a6601378297804de0a5601378239804de08e201378237804de08ea013782e6804de0a36013782af804de0a420137805a804de0ad2013783af804de122601378567804de003e01378019804de03d201378024804de001e013783dc804de060e013780b1804de03220137810b804de04220137810c804de042601378104804de0406013782b5804de03e20137809b807ce0c9601f380ed807ce037a01f384dc807ce051201f38156818f2026f000f009bc007c026f0033009bc0124026f00b5009bc058c026f0acf009bc11c4026f0473009bc11bc026f075f009bc11d4026f0913009bc1d64026f05b3009bc14cc026f052f009bc14ac026f05cd009bc146c026f055f009bc1484026f0569009bc0644026f0217009bc0844026f0219009bc084c026f0203009bc0824026f056b009bc07c4026f017f009bc1494026f0529009bc14b4026f0531009bc1ee4026f0a01009bc07a4026f04d3009bc0a3c026f07fb009bc13c4026f06cb009b407c608e601f18238807c608de01f1823a807c60b9a01f1828d807c60abe01f18290807c60a4a01f183ac807c60b6601f18299807c60a5e01f182b1807c60a5601f182b4807c60ebe01f18489807c6086a01f18567807c603d201f183dc807c6060e01f18182807c609b201f1826b807c609aa01f18269807c608fa01f18252807c60cbe01f181b6807c600de01f180f8807ce0c9601f38184807ce0a1a01f38147807ce0c1201f3811f807ce04be01f384df807ce097e01f38255807ce0da2063680f8c07a403e301db00f8c184c03e301bd00f8c205403e302bd00f8c0bd403e309f901b5407a60f7201e98183807a609a601e98237807a604ce01e981328129203b704d300edc1b2c03b707b900edc0c1c03b704d700edc11bc03b7061300edc185403b701d500edc182c03b7066100edc129403b705eb00edc068403b701a503dd407560f7201d581838075609aa01d582698075608de01d5811d80756094a01d582f880756034e01d5846781eea037b061500dec1ee4037b030700dec134c037b046f00dec1824037b060700dec1984037b023b0252404de086a013783ac804de04c201378147804de026e01bd8064806f602de01bd80c28063a0323047300c8c11c40323046f00c8c11d4032305cd00c8c146c0323055f00c8c05fc0323052100c8c14940323052900c8c14b40323053100c8c16240323074500c8c1d64032305b300c8c1ee403230a0100c8c14cc0323052f00c8c14ac0323052700c8c148c0323056100c8c14740323043500c8c0cb40323053700c8c14e40323026100c8c0a3c032305df00c8c2ba40323014b00c8c05bc0323018500c8c0db40323018b00c8c1ec40323018f00c8c0ac40323037700c8c1fa403230a0500c8c28940323079700c8c06940fc1018f83048063e0c0e018f81798063e05e2018f85618063e158a075280c5c1ee40317030700c5c134c0317046f00c5c1fec031702af00c5c1bcc0949017f8290805fe0a4a017f8294805fe0a5a017f8298805fe0b12017f83a2805fe0eb2017f82d9805fe0a66017f8297805fe0a56017f8293805fe085a017f8214805fe0f62017f83f98159202c7075900b1c16cc02c7053300b1c14bc02c7052b00b1c11cc02c7047100b1c11bc02c7047500b1c173402c7051b00b1c157c02c7052100b1c02d402c7056900b1c1f6c02c704d300b1c149402c7052900b1c14b402c7053100b1c162402c7054d00b1c1d1402c707b900b1c28a402c7052700b1c148c02c7056100b1c147402c7075f00b1c244c02c7043500b1c136402c7037900b1c14ec02c7032d00b1c012402c7000f00b1c2b3c02c707d300b1c058c02ff053700bfc29a402ff0a7d00bfc065402ff018f00bfc031c02ff080300bfc10b402ff056500bfc1fcc0f61) (ReplayFast.packedGroup 4 0x18d805b806360eb2018d82d9806360a66018d8297806360a56018d8293806360a46018d856780636001e018d800f806360066018d80248063608e2018d82398063608de018d83af8063608ea018d8489806360b9a018d828d806360abe018d829080636016a018d82b48063602c6018d809b806360166018d82518063611c2018d8292806360936018d82b180636043e018d82508063602fe018d83dc806360a52018d8500806360a5a018d8298806360a8e018d826c806360322018d817f8063602ee018d82a5806360ea6018d80c6807c606ee01f183cb807c613ea01f18094807c6029601f18354807c6140a01f181ba807c60a1a01f1814781802032300b700c8c11cc0323047100c8c11bc0323047500c8c17340323051b00c8c157c0323052100c8c14940323075900c8c16cc0323053300c8c14bc03230acf00c8c003c0323001f00c8c00cc0323004900c8c1d7c0323091300c8c14ac032300b500c8c15a40323016300c8c04dc032300b300c8c126c0323056300c8c12840323036d00c8c01bc032304a300c8c10d4032301e900c8c064403e304f100f8c1f5403e3081500f8c104403e308ab00f8c214c03e3009d00f8c1e5c03e300a300f8c29dc03e3071b01ba40646016e019182398064608e2019182378064608ea019182e6806460a36019182af806460a4201918292806460eb2019182d9806460a660191829780646159e0191800780646003e01918019806460092))
def a8 : List (Nat × Nat) := [(33,0x17f05d02000f404101f00f007603801800bc05a01d), (89,0x1f80c105f02f01700b0051828013c091040010405e01e), (91,0x1fc0fc05c028c14009e040010406001e), (155,0x7e02fc14609e040010406001e), (177,0x1e20d406002c014609e04882000fa04101f00c005e01e), (191,0xba20f1058028c082039), (197,0x1fe0f907883b81a80d005802b4146091), (198,0x2fc0fc05c028c14009e040010406001e), (199,0x1c08d5e17c0bc04001e20ee06802c010007d03c8150082038), (222,0x2000f107703501a00b0051828012208e), (234,0x3e01e80e906a02f01700b0051824411a089), (237,0x10007e03e01e20d406802f01700b0051828012208e), (244,0xf106a0344146091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51d00a8c14840a3d013783dc804de060e01378182804de0eb2013781ae804de06b201378280804de004e013781af804de113e0137807181d4a024702cf0091c0124024705050091c06140247014b0091c035c024700d10091c033c0247001f0091c2b3c024707b90091c14e4024706c90091c14dc024700310091c00cc024701e90091c003c024703070091c11cc024704710091c11bc024704750091c1734024707590091c134c024705310091c28c40247052d0091c14a4024705250091c1dbc024705210091c009c0247051f0091c154c0247089f0091c1e24024707450091c1d54024704350091c02cc0247055d0091c0764024705550091c2984024704070091c1ec4024707f30091c0ad402470aef0091c048c026f02df009bc1294026f05b9009bc1bcc026f025703774048e0a62012382968048e0a52012382928048e0fe6012383bc8048e0a420123828f8048e0a3a012383dc8048e13a6012384238048e0eda012383888048e121a012382028048e006e0123817a82bb2016704350059c14dc016701310059c1a9c0167086f0423400be102a002f80f4800be08e6002f8238800be08de002f823a800be0b9a002f83dc800be0eb2002f821a800be0166002f8298800be1462002f8296800be0eea002f8294800be0a4a002f8290800be00ea002f83bc800be0a3e002f8064800be0aa6002f82aa800be019e002f8066800be01a2002f80c2800be016a002f82ae800be0f12002f82a4800be005e012380358048e11f6012383b98048e088207a4805ac101c016b0305005ac290c016b06a3005ac2024108d00b3821a802ce0eb200b382d9802ce0a6600b38297802ce0a5600b38293802ce0a4600b383dc802ce060a00b38239802ce08e200b38237802ce08ea00b382e6802ce0b1200b382ae802ce016600b582a9802d6067e00b5846f802d60a3e00b58214802d613ea00b58094802d60a4200b580a5802d6030a00b582c7802d60a4a00b58179802d60a5200b58305802d6140200b58144802d60f5a00b582c8814fa016707590059c16240167055d0059c20ac016704350059c1ee4016703050059c11cc016704710059c11bc016704750059c17340167042b0059c0324016700cf0059c0334016700d10059c014c016705290059c1494016705210059c1de40167051f0059c1474016705550059c101c016706ad0059c04a4016706a50059c1f140167000502a14014e0eb2005382c48014e0aba005382d98014e0f720053823a8014e08e6005382388014e08de005385148014e1402005383d68014e0ea6005380178014e022a005383408014e0ca60053827d8014e11f6005383c082572006300490018c00cc0063001f0018c003c00630acf0018c1d64006305b30018c14cc0063052f0018c14ac006305270018c148c006304730018c11c40063046f0018c11d4006305cd0018c146c0063075f0018c1ee40063032d0018c244c006305610018c157c006304350018c1474006305210018c1494006305290018c14b400630a290018c14c4006300b50018c15a40063017f0018c058c006300310029c0b3c00a7021d0029c088c00a701e10029c077400a701d70029c032400a703770029c238c00a708e10029c1eec00a700cf0029c033400a701850029c04a400a704070029c23b400a702f90029c138400a7069b0029c1a9400a708150029c112c00a705430029c0dac00a7000503e2400c6159e00318007800c6003e00318019800c6009200318238800c608e600318237800c60ebe0031823a800c61226003183ac800c60b6600318299800c60a5e00318295800c60b9a0031828d800c60abe00318290800c6016a003182b4800c602c60031809b800c60f7200318292800c60a5200318500800c60a5a00318298800c60a8e00318029800c6044a00318246800c6092e0031824a800c60926003182b5800c609e200318471800c6016e00318059800c60a96003183a9800c600d6003180af800c60062012384448048e0ac6012380b6824a2016f01e9005bc1ee4016f0307005bc1354016f04d3005bc11bc016f04a5005bc17c4016f0597005bc09340c1500b38239802ce08e200b38237802ce08ea00b382e6802ce0a3600b382af802ce0a4200b38292802ce0a5200b38296802ce0a6200b38019802ce0eb200b3829a802ce0b6600b383dc802ce140200b3821c802ce0ab600b38174802ce159e00b3800f802ce0ebe00b38489802ce0a6600b38297802ce0a5600b3805a802ce0ad200b38007802ce02fe00b38024802ce02c600b38059802de092e00b78278802de092a00b78112802de090200b7821a802de03d200b7816f802de0a0200b783eb802de024600b7805b80546140e015180c2805460192015183da805461546015183a781442016f047d005bc11e4016f02f3005bc0554016f05e901b6402ce092600b381b5802ce08e200b38239802ce08de00b383af802ce092a00b38471802ce092e00b38278802ce08ea00b382e6802ce0a3600b382af802ce0a4200b383ac802ce0b6600b38299802ce0a5e00b38295802ce091a00b382b5802ce0a4a00b38294802ce0a5a00b38298802ce0f7200b38500802ce086a00b380cb802ce033200b380ae802ce111200b38448802ce05be00b383a9802ce155a00b383eb802ce02a20ac28029c2b3c00a7000f0029c007c00a700330029c012400a704710029c11cc00a7046f0029c1d7c00a704750029c244c00a707590029c16cc00a705330029c14bc00a7052b0029c173400a7051b0029c157c00a705210029c02d400a705690029c058c00a701370029c05fc00a705250029c14a400a7052d0029c14c400a707b90029c280400a704350029c149c00a705230029c158400a701e90029c0c1c00a704d90029c134c00a700b30029c128400a7049b0029c087c00a704a30029c0db400a705630029c238400a700b70029c063400a701950029c010c00a700c90029c05dc00a707970029c014c0323074d00c8c17140323065700c8c154c0323084f00c8c16940949) (ReplayFast.packedGroup 3 0x681007dc100c01f7067f007dc14c401f7052d007dc14a401f706c9007dc1dbc01f70525007dc148401f7051f007dc147401f707b9007dc274c01f7047d007dc11e401f7089b007dc00dc01f70773007dc2bb401f709cb007dc218401f7049d007dc03f401f700fb00b1c0af402c7077d00b1c17a402c7012b00b1c0bcc0d0d015d83dc80576060a015d83ac805760b12015d8415805760e8a015d82ae8057602a2015d83aa805760262015d8353805761362015d8340805760ea6015d822280576108a015d82d68057606be015d828080d7202a3002700a8c232c02a3075900a8c16cc02a3053300a8c14bc02a3052b00a8c11d402a3047300a8c11c402a3046f00a8c009c02a3073900a8c15a402a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31007dc2b3c01f70033007dc07a401f70473007dc11c401f7046f007dc11d401f705cd007dc1ee401f70759007dc135401f704d3007dc14e401f706c9007dc1dbc01f70aef007dc03f401f70555007dc03ec02c702ed00b1c04ec02c7013100b1c1f4c02c7055d00b1c0a3c02c7018b00b1c0ac402c705a500b1c17c40c0d00fd80d281f8201f7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x435007cc012401f30531007cc14b401f30529007cc149401f3000f007cc007c01f308cf007cc1de401f30429007cc032401f300f9007dc035c01f70521007dc147c01f7) (ReplayFast.packedGroup 0 0x1f30745007cc1d5401f3))))))
def a9 : List (Nat × Nat) := [(23,0x10007c83c41c00d406082f81600a304e026012208003e81d00b404101f00c004001f), (24,0x3f014609e040010406001e), (41,0x6af32e84782300e005182700b404101f008003e019), (89,0x35707142c00c004001f40c204101f008003e019), (90,0xd5c1c50be047023008003e81d00c203c014808003a019), (91,0x4001f00f106a03201600a80518280130091), (124,0xdda6ae08f03f01800a304f026410004f02080c004000e), (126,0xf1056828c13a091), (145,0x1ab81f80c0051828413c0980400168082030), (155,0x6af08f02b814609c02d013c09003e010007c038019), (168,0x15c0a3027807c02400f), (174,0x1abc2c011e07e038015c0a304e02000b404f02080f804001f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6990030c018400cf00670104c15d40413076f0104c0ff4041306c90104c29bc0eed02058170808160f82020583aa808160e8a0205819d808160f72020585188081613a6020585678081608e2020582398081608de020583af8081608ea02058307808160c260205815d80816057e020584498081614de020583f78081609e2020583bb808161326020584008245203f307b900fcc0c1c03f304d300fcc11cc03f3046f00fcc129403f305e700fcc06840c1d01f7824a807de03ba01f78298807de0a5a01f78294807de0a4a01f78290807de0a3e01f780f4807de0f7201f78183807de08e601f78238807de08de01f7823a807de0b9a01f78269807de08fa01f7823c807de094201f7832f807de01fa01f782f4807de0b3201f78252807de0efa01f782aa807de05e601f7815e807de156a01f7815f807de03e601f783aa807de0e8a01f783dc807de146201f784e9807de08e201f78239807de08de01f783af807de08ea01f783a0807de0fde01f784ca807de132601f781f6807de122a01f781598005a03e7012b00f9c199403e7042502c7403e6001e00f9800f803e6119e00f98567803e6009200f980c8803e60a6200f98296803e60a5200f98292803e6034a00f98068803e60a4200f9828f803e6006600f983dc803e6146200f983ba803e613a600f98018803e603d200f98239803e608e200f98237803e608ea00f982e6803e60a6e00f9829c803e60d9200f983b7803e6004e00f98577803e601f201f3807e807ce0e8201f385388155203e3052100f8c147c03e3047300f8c11c403e3046f00f8c11d403e305cd00f8c10ac03e3042900f8c154c03e308cf03bc406960a0a01a5803a8032203230acf00c8c10d40323043300c8c10c40323036700c8c03f4073900fb8298803ee0a5a00fb8294803ee0a4a00fb8024803ee003e00fb8567803ee0e8a00fb83aa803ee086a00fb807d8064601a2019182828064600ea00c8807dc14c401f7052d007dc14a401f70525007dc148401f7051f007dc147401f707b9007dc274c01f70031007dc012401f70475007dc11cc01f70471007dc11bc01f700fb00c8c1ce40323040300c8c10140a0500fb83a2803ee0eaa00fb821a803ee0a6200fb8296803ee0a5200fb8292803ee0a4200fb828f803ee006200fb8024803ee006600fb8567803ee08e600fb8238803ee08de00fb823a803ee0b9a00fb83dc803ee0eb200fb807d806460aa601918215806460192019180a580646032201a5829c80696016601a582ae80696034a01f183d8807c6056a0a6c80d2c14c4034b052d00d2c14a4034b001f00d2c2b3c034b07b900d2c14e4034b06c900d2c1dbc034b043500d2c0124034b042b00d2c0324034b018500d2c033c034b052500d2c1484034b051f00d2c00cc034b01e900d2c003c034b030700d2c11cc034b047100d2c11bc034b047500d2c1734034b047b00d2c11e4034b0a6100d2c1554034b00fd00d2c2bbc034b0a0d00d2c17d4034b05f300d2c1db4034b02bb00d2c0bc4034b011f04ba40646030a019180b78064602960191806980646019e01918298806460a5a01918294806460a4a01918290806460a3e019182398064608e2019182378064608ea019182e6806460aa601918215806460e8a019183aa80646086a019180188064600920191801980646003e0191800780646159e019183dc80646060e0191823d8064608f2019180c88069609e201a58530806960aaa01a5807e806960ef601a5852f806960ef201a5852d80696141a01a58178806960eda01a5808f8284a0323053100c8c14b40323052900c8c14940323052100c8c147c0323047300c8c11c40323046f00c8c11d4032305cd00c8c154c0323042b00c8c1d140323075500c8c2b3c032301e900c8c1ee40323030700c8c1d64032304d300c8c0adc0323000d00c8c12940323077d00c8c1a9c0323055d00c8c2a340323027100c8c1dc40323060d00c8c0bb41231000d8298800360a5a000d8294800360a4a000d840a800360ef2000d815b800360a42000d828f8003608e6000d82388003608de000d823a800360b9a000d82a9800360f72000d81838003608fa000d8170800360cbe000d828080036108e000d83bd800360b2e000d800680646081601918126806460d16019181788182a01f70745007dc1d5401f70435007dc14c401f7052d007dc14a401f70525007dc012401f70033007dc007c01f7000f007dc2b3c01f707b9007dc0c1c01f704d9007dc134c01f70475007dc11cc01f7046f007dc233c01f70779007dc10a401f700c9007dc034c01f700f9007dc03ec032304a300c8c1cec0323047700c8c03f4032304e100c8c05840323077b00c8c279c032304a500c8c1db40323040b00c8c262c03230ab900c8c1c3c0323085900c8c07fc133100fb83dc803ee060a00fb8183803ee061200fb83a2803ee0eaa00fb821a803ee009200fb8298803ee0a5a00fb8294803ee0a4a00fb8007803ee003e00fb8467803ee0ef200fb8214803ee019200fb80c2803ee029600fb8290803ee0a3e00fb8018803ee006600fb8567803ee08e600fb8238803ee08de00fb823a803ee0b9a00fb83ac803ee08fa00fb82aa803ee01f6019183b78064602c6019182ae80646031a0191815c8064609e20191852f806460ef601918250806460cbe019184c4806460d56019183be8064603fe019183e9806461432019180b981dca031b0acf00c6c1ee4031b030700c6c1364031b04d300c6c11d4031b046f00c6c0adc031b085f00c6c25fc0949016380988058e148a01638094813e201f700d5007dc034c01f70531007dc14b401f70529007dc149401f7000f007dc007c01f708cf007dc1de401f70429007dc10d401f70acf007dc00cc01f701e9007dc1ee401f70307007dc134c01f7047d007dc11cc01f70471007dc11bc01f702d5007dc192c01f70613007dc2ad401f702bd007dc129401f702e1007dc197c01f7077b007dc102c01f70a5f007dc1b8c01f70103007dc13c401f70773007dc21cc1035) (ReplayFast.packedGroup 4 0x1dd0003c0354000f00d30003c07c4000f05210003c147c000f051d0003c1ee4000f0a310003c1dd4000f09d30003c07a4000f04750003c11cc000f04710003c11bc000f02cb0003c07e4000f02e10003c0184000f08470003c297c000f070f0003c13c4000f02b70003c001c0073060f001cc184c007302bb001cc0afc0073068b001cc0bc40073060b001cc0bcc007309b3001cc1a3c00730011001cc019c00730543001cc29cc007303f7001cc017c00730063001cc2b240073067d001cc1dbc00730a35001cc00e4009d006782018019e080a067c8003c0adc000f00d30003c102c000f07b90003c0b84000f08470003c1c3c000f00d50003c0344000f03070003c0af4000f024d0003c1a34000f060b0003c0bc4000f068b0003c0aec000f00070033c185400cf02bf0033c019c040b04030102c10140cf90067815b8019e01a2006782988019e0a5a006782948019e0a4a006782908019e0a3e0067828e8019e0f72006785188019e13a60067823a8019e08e6006782388019e08de006782a18019e14e6006783918019e00e2006785648019e0ee6006783b78019e03fe004e8030c0b8400c3040b0030c14c400c3052d0030c14a400c305250030c07c400c304d30030c1ee400c3078b0030c1e0c00c30a310030c274c00c301910030c2b3c00c302f70030c0b4400c304d70030c135400c3033b0030c1d5400c307c10030c1c3c00c302050030c0af400c309b30030c1a3400c304610030c154400c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f0003c233c000f07790003c2b3c000f00330003c0124000f00310003c0644000f01a50003c033c000f00d10003c0614000f00f90003c07dc000f077b0003c102c000f) (ReplayFast.packedGroup 0 0x3c14c4000f052d0003c14a4000f05250003c003c000f))))
def a10 : List (Nat × Nat) := [(3,0xd5c0fc051827813208002080c004001d), (6,0xd5c12807c83c41a00cd06082c01460a004c0244070030), (51,0x23c03e010007c02600e), (124,0xd5c0fc060028c13c0990400104060020), (125,0x3769ab81f80b8051828013c0800278104060020), (177,0xd5c1c50b002000fa061027808003e01d), (198,0x1f80f907083501820b80518264122041), (200,0xfc051824408203d), (210,0x17e02800f1051824410004101f00f0060020), (248,0xbf00b00518244082039), (249,0x2f811c04001f40d804d01e008003a00c), (251,0xd5c17c08f04701f80f106a03041600ad051826412208001f00f004001f), (252,0x1a80d006602c01580a30500270132091)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1182698004608de00118467800460022002b8252800ae0342002b8139800ae11a6002b839f800ae10d2002b829c800ae15de002b8031800ae0f62002b816c800ae0d92002b81c6800ae06fa002b8294800ae15c600c68008c003c0023001f0008c233c002307590008c001c002305890008c00c4002300510008c1574002302cf0008c2b3c002300fd0008c1d14002307550008c0644002300330008c07a4002300490008c16cc002305330008c14bc0023052b0008c1ee400230a990008c14e400230aef0008c018c002306c90008c2004002305690008c0e340023037d0008c14a4002303ad0008c07c400230ae300634001e0062000785678001e003e000780198001e03d2000780248001e001e000783dc8001e060e000782398001e08e2000782378001e08ea000782e68001e09b2000782698001e0a62000783c58001e0a5a000782948001e0a4a000782908001e0a3e0007800380046059e001185478004600a20011802580046119e001182aa800460ef20011807e800460ef6001180318004608160011824a8004609460011839d8004609c2001180c68004602c2001184f3800461576001181f1800460ece001182528004603fe001181018004603fa0011829d8004609de0011817080046034e001183b7800460fa6001184cc80046020600118309800460eca0011804080046057e06968003c003c000f001f0003c14c4000f052d0003c14a4000f05250003c07c4000f05210003c147c000f051d0003c1ee4000f09d30003c0644000f00310003c0124000f00330003c2b3c000f04730003c11c4000f046f0003c11d4000f05cd0003c11f4000f04790003c0694000f00cf0003c0334000f00070008c154c0023004f0008c1554002304070008c00140023077d0008c211c002306b50008c100c0023002b0008c150c002300370008c19a4002302bd0008c004400bf077b002fc0a340c8900058203800160a420005828f800160a3a000583dc80016060e000582698001608ea000582398001608e2000582378001605c20005838880016094a0005820280016006e00058030800160a86000583bc80016005600058002819b2009f0acf0027c007c009f00490027c0644009f05310027c14b4009f05290027c1494009f01a50027c0354009f000f0027c07c4009f00330027c07a4009f07b90027c0c1c009f04d70027c134c009f046f0027c03f4009f077b0027c013c00bf04a5002fc1df400bf05eb002fc018400bf0779002fc102c00bf05d3002fc018c00bf005f0039c1dbc00e709f10039c045c00e7060b0039c0a2400e7007302784017e0a62005f82968017e0a52005f85678017e003e005f807e8017e001e005f82378017e09a6005f80198017e0f72005f81838017e009e005f82528017e00c2005f80318017e0a4a005f83bc8017e00be00f9826b803e60bd600f983be803e60ef600f98290803e60a3e00f98239803e608e200f9823a803e60b9a00f98003803e60aa600f98024803e6032200f980d2803e601aa00f98068803e6019a00f980f8803e60a3a00f98518803e60eea00f984e9803e6006200f980f4803e60d9200f983bb803e601f200fb815d803ee047600fb841f803ee0a0e00fb839c803ee007e00fb8112803ea01f30615007cc183c01f302bf007cc0af401f30067007cc26ec01f3003f007cc1d540e89006385678018e003e006380198018e03d2006383dc8018e0a72006385778018e0d92076e8030c11ec00c304790030c068c00c3028b03234017e08de005f82698017e0066005f83dc8017e060e005f80278017e094a005f85678017e003e005f807e8017e0a62005f82968017e0a52005f82928017e0a42005f828f8017e08e6005f82388017e08ea005f82e68017e000e005f82a98017e0092005f80c88017e034a005f80688017e0062005f80f48017e03ae005f829b8017e0a72005f80918017e0d92005f821d8017e026a005f83b78017e02a2005f848c8017e15de005f83b88017e0346078c8027c14c4009f052d0027c14a4009f05250027c1484009f051f0027c11cc009f04710027c11bc009f04750027c1734009f00070027c154c009f0acf0027c007c009f00490027c0644009f01a50027c0344009f051d0027c00cc009f07b90027c28c4009f07750027c274c009f00310027c1d64009f02e10027c211c009f004f002fc075c00bf01d9002fc14dc00bf0539002fc048c00bf06c9002fc10ec00bf0135002fc054400bf003f002fc21bc0ab9004f83dc8013e05c2004f84238013e003e004f80d38013e0a02004f82988013e0a5a004f82948013e0a4a004f82908013e0a3e004f82398013e08e2004f82378013e08ea004f82e68013e000e004f82a98013e159e004f80248013e0322004f80d28013e0296004f80688013e019a004f80078013e03e2004f828e8013e0066004f85188013e0eea004f84e98013e0062004f80f48013e0eb2004f82698013e0c1e004f83098013e0b2e004f815d8013e057e004f83f98013e107e004f83658013e0072004f829b8013e007e004f83a28013e01f6004f83aa8013e0902004f82418013e0166004f843681572007f089f001fc11d4007f0473001fc11c4007f046f001fc1614007f0789001fc1a04007f067f001fc00ac007f003f02a1400e605760039823f800e608f200398238800e608de00398251800e60b2600398278800e609160039808f800e6058606708003c2b3c000f001f0003c0124000f01910003c14c4000f052d0003c14a4000f05250003c0694000f01850003c034c000f00d10003c033c000f000f0003c07c4000f05210003c147c000f00310003c00cc000f07b90003c0c1c000f04730003c11c4000f046f0003c11d4000f05cd0003c1364000f04d30003c233c000f07790003c03e4000f01dd0003c1254000f01f70003c1dec000f040b0003c001c00730555001cc128c0073073b001cc11dc007304e1001cc0584007309e7001cc12940073076d001cc262c00730ab9001cc1c3c00730859001cc07fc1331) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3783aa800de105600378019800de03d200378024800de060e0037826c800de09ae00378269800de094a003781a5800de0bd60037816f800de00c2003780aa800de00560037815c800de0b2a00378396800de0c1200378178800de051200378176800de0b8a003782e1800de05ea003781a8800de0fa600378552800de08d6003782e0800de032e08ba8015c2b3c0057001f0015c00cc005701e90015c1d64005705b30015c14cc0057052f0015c14ac005707b90015c14e400570aef0015c1b240ad1001183ac80046000e001182c480046006200118028800460aba0011856780046003e0011807e800460e8a001183aa800460322001180198004603d20011802480046001e001183dc80046060e) (ReplayFast.packedGroup 2 0x3783ac800de0b66003783dc800de08e600378238800de08de0037823a800de0b9a00378008800de151e00378290800de0a4a00378294800de140200378567800de001e003780bf800de003e0037807e800de006200378026800de068200378003800de0b1200378028800de0aba00378167800de0e8a))))
def a11 : List (Nat × Nat) := [(2,0x2fc04702300f106a02c014609102680f007002000f8074032004), (3,0x1ab81f80a304f0200082030), (8,0xfc051827813a0990400104060021), (21,0xbf20fc06002b01500a304f0200082030), (27,0xfc066028c13c09d0400104060021), (28,0x11807c03d01900c1051827411204902080e0040019), (31,0xdd86c32c0047814605402780f804001f00c804801c004), (48,0x1e20c905802a4146091), (49,0xc680fc06002b01500a304f0200082030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5210027c147c009f05550027c154c009f089f0027c2964009f004f007dc0f3c01f705c3007dc03e401f707d3007dc04ec01f708a7007dc2824149500f981478201200bf0195002fc2b3c00bf000f002fc007c00bf046f002fc134c00bf0033002fc1ee400bf0307002fc129400bf0073002fc14e400bf0537002fc001c00bf0589002fc1d1400bf0755002fc012400bf04d9002fc11d400bf0063002fc14a400bf0a7d002fc143400bd0073823e801ce08f2007380d4801ce051a0644802fc061400bf00db002fc035400bf00d3002fc11bc00bf04d3002fc00cc00bf07b9002fc0c1c00bf04a5002fc007c00bf0acf002fc14e400bf06c9002fc001c00bf0589002fc1d1400bf0755002fc064400bf01e9002fc012400bf000f002fc135400bf028f002fc1bcc00bf0607002fc2bbc00bf0063002fc00ac00bf05f1002fc0e3400bf037d002fc0e9400bf0529002fc07c400bf0af1002fc102c00bf070f002fc2bcc155900118003800460b12001183a2800460eaa0011800f80046032200118567800460066001180f480046009200118007800460f720011826c8004608ea0011807e800460022005f802f801ce00e600f9829b803e60a7200f98282803e615de00f98031803e6005600f98364803e601a600f9806a803e601b600f980c2803e6032a00f981c6803e606fa00f98294803e603e200f98205803e614fa00f98571803e6051e00f98286803e6075a00f983fd803e6055e00f98578803e6074a00f98556803e615e6070e8039c017c00e700110039c2b3c00e7001f0039c03f400e700070039c162400e707450039c1d5400e701910039c00c400e700330039c07a400e700490039c003c00e707b90039c0c1c00e707590039c136400e704d70039c135400e704d30039c11d400e701d70039c03e400e7055d0039c0ae400e70073007dc140401f7072d007dc17ac01f702ed007dc171401f705c3007dc165401f70081007dc182401f707d3007dc193c01f7023b007dc1ec401f702f5007dc185401f7042d007dc078c01f700c9007dc1b1c01f707e3007dc065401f70173007dc2a940ee50073815c801ce0f7200738183801ce09a600738237801ce094a00738039803ee05da065c807cc128c01f3001f007cc075c01f3005f007cc004401f30007007cc162401f30745007cc1d6401f30829007cc064401f30031007cc2b3c01f30033007cc07a401f30049007cc003c01f302f7007cc1ee401f30307007cc136401f304d3007cc11cc01f3046f007cc03e401f704a5007dc01cc01f701a7007dc04cc01f70597007dc1f4c01f70587007dc2ae401f7020302e3403e601f200fb8008803ee159e00fb800f803ee01fa00fb8003803ee0b1200fb83a2803ee0eaa00fb83ac803ee105200fb80c8803ee006200fb8019803ee03d200fb8024803ee001e00fb817b803ee0f7200fb826c803ee09ae00fb8269803ee0a0200fb82f5803ee010200fb83d8803ee085a00fb8064803ee02de00fb80ca803ee15b200fb8509803ee120200fb8178803ee08a200fb830f803ee0c1600fb8525803ee05ea00fb82c3803ee02e200fb809981a0a01f3005f007cc004401f30acf007cc007c01f300fd007cc001c01f30589007cc1d1401f30755007cc064401f30031007cc00cc01f301e9007cc012401f3000f007cc1ee401f30305007cc1d6401f304d7007cc134c01f302e7007cc10f401f30909007cc01cc01f30501007cc1cfc01f305eb007cc020401f307b1007cc10b401f3046b007cc047401f300c9007cc0d0401f3034b007cc06140e0d0081815b802060512060a8039c128c00e701d70039c07a400e707b90039c0c1c00e704d90039c134c00e704750039c11bc00e704a50039c069c00e705970039c184c00e704770039c262c00e7058b0039c279400e702bf0039c216400e702c90039c008400e7067f0039c03440191005f80088017e000e005f82c48017e0e8a005f83aa8017e003e005f80c88017e0062005f85678017e0066005f80f48017e0092005f80078017e0f72005f81838017e060a005f83ac8017e0a6a005f82698017e08de005f83f98017e00c2005f83d88017e094a005f82168017e08d6005f80d38017e0192005f80668017e01a2005f80a58017e02de005f80c28017e032a005f856c8017e0a9a005f802f801ce03ae0073852d801ce0c2600738178801ce057e00738509801ce158a00738173801ce087a007383a9801ce0ab600738039802060aba0081808080206121200818225819fa00e707b90039c136400e704750039c09e4116d005f82378017e09a6005f83dc8017e060e005f80308017e094a005f82c48017e0e8a005f83f98017e0f62005f84678017e0eaa005f826c8017e0eb2005f84148017e0a76005f84158017e03d2005f81828017e08e6005f82388017e08ea005f82e68017e0a6e005f829c8017e0d92005f80a88017e006e005f82948017e0a4a005f82908017e0a3e005f82a98017e113e005f80278017e0aba005f80ec8017e09fe005f813c8017e0b86005f815d8017e116e005f83f38017e05ce005f83e98017e0ce2005f821f81ffa009f07b90027c0c14009f07590027c04c4009f011d0027c1a4c009f09b10027c04840ea5003783dc800de0a720037829b800de08de00378269800de060e00378252800de0eb200378414800de09b2003782c4800de0e8a0037829e800de0eaa003782d9800de0a6600378182800de08ea00378500800de0a7e0037853e800de051e00378286800de100a003782ae800de0f0e0037808581cf2002300070008c1624002307450008c1d540023001f0008c0644002300310008c2b3c002300330008c07a4002300490008c003c002304730008c11c40023046f0008c11d4002305cd0008c1ee4002307590008c0b3c002300510008c157400230011001bc2a3c006f0521001bc05fc006f0525001bc14a4006f00370027c1404009f01a70027c09e4009f05970027c1fcc009f05ab0027c0ae4009f02b10027c14dc009f00c70027c065414f9) (ReplayFast.packedGroup 3 0x2b8024800ae060a002b8282800ae032a002b801b800ae15de002b8031800ae0056004f802f8013e071a004f81be8013e074a004f82948013e03e2004f82058013e14ba004f853e8013e055e03ac801bc0124006f0505001bc0654006f016f001bc052c006f00d1001bc11bc006f04d3001bc00cc006f07b9001bc0c1c006f04a5001bc00c4006f0537001bc1d64006f0007001bc20ac006f001f001bc2b3c006f0539001bc1b24006f0151001bc0044006f0829001bc1364006f0589001bc1d14006f053d001bc1d54006f01e9001bc003c006f0305001bc11cc006f0471001bc11d4006f05cd001bc1fcc006f08cf001bc1ec4006f00370027c10b4009f046b0027c2b4c009f05290027c1494009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4730015c11c40057046f0015c11d4005705cd0015c134c005704a50015c01cc0057002b001bc0134006f004b001bc1dac006f0359001bc233c15dd002b8567800ae001e002b800f800ae08de002b8269800ae0066002b83dc800ae060e002b8252800ae00e6002b829c800ae0d92002b829b800ae000e002b82c4800ae0e8a002b83aa800ae03d2) (ReplayFast.packedGroup 1 0x15c007c00570acf0015c1ee4005705390015c1b24005700110015c00c4005700330015c07a40057000f0015c0c1c0057))))
def a12 : List (Nat × Nat) := [(8,0x3f014609e04e8200082030), (21,0x7e03201800a304f0200082030), (57,0x1e20cd05802b4146091), (64,0x3e41e20ec06803241820b0), (124,0x3b583fc1f80f807883841bc0d006783341520a3)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d82378013608ea004d82e6801360ed6004d81b0801360856004d8536801360192004d83d88013602de004d80c280136140e004d85098013605e6004d817881652009704730025c11c40097046f0025c11d4009705cd0025c1364009702cf0025c01340097004b0027c1e5c009f076b0027c0d84009f02b90027c170c01c900378015800de002200378003800de0b12003783a2800de0eaa0037800f800de032200378018800de159e00378019800de03d200378024800de001e003783dc800de060e00378182800de0eb2003782d9800de08e600378238800de08de0037823a800de0b9a0037826c800de09ae0037826a800de09a600378184800de006e004f80278018e0f62006382358018e00c600fb8167803ee009a00fb8025803ee0f2e00fb83b5803ee0aaa00fb815c803ee119e00fb828f803ee0a4200fb8292803ee0a5200fb8072803ee0b8a00fb8441803ee0dba00fb83e9803ee154a00fb854e803ee033200fb8490803ee112a00fb8179803ee109200fb82ca803ee05be05f08072c1ee401cb03070072c134c01cb046f0072c1aec01cb071d02524018e0b12006383a28018e0f62006380f48018e09b20063823a8018e0192006380678018e01a2006380a58018e02de006380c28018e032a0063856c8018e0076006380318039603c200e5815c803960fa600e582e2803960d6e00e5832b8039605ce00e5817580396142600e585038039605e200e581798182a009f000f0027c007c009f00490027c001c009f05890027c1d14009f07550027c0044009f002b0027c00dc009f07b90027c0c14009f03070027c0c24009f01910027c00c4009f0acf0027c00cc009f01e90027c11cc009f04710027c11bc009f04750027c1734009f04d70027c134c009f02b70027c125c009f08150027c013c01cb00c90072c033c01cb00d10072c052c01cb01950072c00ec01cb01e10072c063401cb005f0072c2a9401cb05290072c149401cb05210072c147c01cb05550072c154c01cb00c70072c129401cb05970072c24ac01cb02bd0072c220c01cb06dd0072c175c01cb0a9b03b94031e03c200c782808031e04e200c784ff8031e130200c78262818ba00bf07b9002fc0c1c00bf04d9002fc134c00bf0475002fc11bc00bf0979002fc1adc00bf02710252400ee0eb2003b8415800ee0b12003b83dc800ee060a003b82d9800ee08e6003b8238800ee08de003b823a800ee0b9a003b82ae800ee0262003b8353800ee1362003b802f800ee1092003b8294800ee0a4a003b8290800ee0a3e003b828e800ee0aaa003b8356800ee0e72003b8340800ee0cfe003b801d8211200bf07b9002fc0c1400bf09b1002fc1d6400bf010b04d64013e092e004f82398013e08e2004f82378013e08ea004f82e68013e009a004f80258013e0f2e004f80c681daa006f0191001bc2b3c006f0413001bc10b4006f042b001bc10a4006f0075001bc0084006f04f1001bc1494006f0873001bc14a4006f081b001bc29f4006f01930565400ae0022002b8003800ae0b12002b83a2800ae0eaa002b800f800ae0322002b8018800ae159e002b8019800ae03d2002b8024800ae001e002b83dc800ae0a6e002b829c800ae0d92002b8015800de00c20037801b8013e0a0a004f80688013e0296004f80c28013e032a004f80278017e00be00c783d88031e085a00c6802fc162400bf0745002fc1d5400bf04d9002fc1d6400bf0829002fc14ec00bf0acf002fc134c00bf0475002fc0a2400bf00e5002fc017c01f705c3007dc0ad401f7090d007dc09c401f7060b007dc0a3c01f70655007dc0bcc01f707d3007dc0bac01f70917007dc163c01f707ff007dc11b40a9900e583dc803960a0200e5816f803960eb200e584158039602a200e582c4803960e8a00e583aa80396159e00e5818380396060a00e5829a8039608e600e582388039608de00e5823a803960b9a00e583b58039606be00e5844f80396026e00e58071803960d4e00e582ad8039605d200e582ae8039604d600e5813e803960c5e00e5815a81952018f01950063c0614018f016f0063c052c018f00d10063c1ee4018f05010063c0b7c018f07590063c20ac018f0acf0063c1b24018f01510063c1624018f07450063c1d54018f01910063c0c14018f04730063c11c4018f046f0063c11d4018f05cd0063c1ec4018f0ad90063c018c018f07d30063c0a3c018f00c70072c1dac01cb035f0072c04dc01cb0a190072c04d401cb044b033f4031e0b1200c783a28031e0eaa00c785678031e0eb200c7802f8031e056200c780c78031e13fa00c781798245a009f00490027c2b3c009f001f0027c00cc009f00310027c0644009f00070027c1624009f07450027c1d54009f00110027c00ac009f000f0027c0184009f00370027c1414009f016f0027c052c009f00d70027c0344009f00cf0027c1ee4009f05010027c0b7c009f05390027c1b24009f05370027c1364009f07590027c20a4009f053b0027c20ac009f01e90027c11d4009f02c70027c0684009f004f0063c017c018f02ef0063c077c018f05c30063c2524018f02730063c19ac018f060f0063c1f44018f07b10063c0954018f02bd0063c0bac018f062f0063c10b4018f046b0063c1864018f06650063c0ba4018f02f10063c10241175006382358018e0276006384538018e14120a4a802fc1d6400bf082b002fc054400bf0589002fc157400bf015d002fc04c400bf003b033f4013e0f72004f82808013e0d92004f80a88013e060e004f81828013e0eb2004f826c8013e09a6004f823a8013e0f02004f81ac8013e06be004f81aa8013e0b6a004f80728013e0d4e004f82a68013e0aba004f84018013e0b86004f81b48013e056205a4801bc1ee4006f0539001bc14dc006f0473001bc11c4006f046f001bc11d4006f05cd001bc1364006f004d001bc012c006f0797001bc1dac006f0555001bc0d54006f05c3001bc147c006f0429001bc1694006f0521001bc031c006f02b1001bc1494006f0195001bc29f40a51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d8018800b60022002d8015800b6006e002d8025800b6000e002d82c4800b60e8a002d83aa800b60eb2002d8415800b61052002d80c8800b60092002d8007800b60b66002d83dc800b609b2002d826b800b609aa002d823f800b608f6002d823a800b608e6002d8238800b603c2002d815c800b6009a002d8176800b60b8a002d82e1800b61106002d83e9800b606c2002d82ab800b60a5a002d8294800b60a4a002d80d2800b601a2002d8558800b6058a002d8031800b6069a002d8016803ee076e00fb8390803ee0c9600fb8327806f200c701950031c05bc00c707590031c16cc00c705570031c14b400c705290031c149400c701f10031c2b3c00c702b90031c1d5400c701e90031c1ee400c703070031c0c1400c702d10031c135400c704d30031c233c00c704950031c1b9c00c7018d0031c17c400c703cd0031c1ec400c70ad90031c181c00c700dd0031c0bd402e9004d815c8013603c2004d81778013603d2004d82398013608e2004d82378013608ea004d82e6801360cae004d83068013601ca004d81758013605ce004d80268018e009e006382a98018e069a0063828f8018e14da006380bf8018e0f62006380648018e08d6006380b78018e030a006382c78018e1426006381798018e05e205948027c10ac009f00c90027c033c009f00cd0027c1c4c009f06eb0027c0af4009f02bb0307401360572004d83068013605ce004d832b8013605d6004d80728013605de004d82398013608e2) (ReplayFast.packedGroup 0 0x2d8567800b60066002d800f800b603d2))))
def a13 : List (Nat × Nat) := [(21,0x3f01800a304f0200082030), (22,0x3f01c20a304f0200082030), (27,0x3f014609e040013c082030), (29,0xd5e16008f04701c00a304e02000fa04f02080f804001f), (37,0x3c41a80d0060828c13c09c027010404201f), (39,0x3401600a004882000b805802080f8078030010007c03a019), (47,0x8003fc1f20e106a03401460a0), (99,0x38a10007e03e41c20d40648304138091), (114,0x10007083781a80d0060828c140099)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe783b78039e0a4a00e783b98039e086a00e780c28039e01ae00e7806a8039e09b200e7826b8039e09aa00e783bd8039e13e200e784a68039e0aa200e78073803d601a200f5833c803d602ee00f5815f803d6128205488073c11d401cf04d90073c13dc01cf01cd0073c0bd401cf04590073c276c01cf02bf0073c250401cf02590073c17f401cf04c10256401360a62004d8296801360a52004d83b7801360a4a004d83b9801360f72004d83c580136086a004d80c28013601b6004d806a8013605a2004d80b980136009a00e78073803d60ef600f584d4803d613e200f58068803d6129a00f584b6803d6083200f58285803d602ae00f581fc803d6123a00f582bd81b9201cf047d0073c11e401cf08130073c17a401cf077d0073c0bcc107500d18294803460a4a00d18290803460a3e00d1828e803460ede00d183b98034601b600d1806b8034601aa00d183bd8034613e200d184b6803460cf200d1827a803460a1600d181fa82342009b05310026c14b4009b07730026c14a4009b01850026c036c009b04670026c11a4009b08950026c26a4009b081303be4012e086a004b80c28012e0eb2004b82d98012e0f72004b82c48012e0e8a004b83e98012e0096004d850080136124a07728025c1624009707450025c1f4c009704d90025c1d64009708290025c14ec0097082b0025c0654009705b30025c14cc0097052f0025c1ee4009702d10025c134c0097047f0025c11ec0097084b0025c0124009707730025c158c009703a30025c28bc0097054d0025c1d94009706850025c22fc009702fb0025c1dc40097048d00fa40126086a004980ca80126030a0049806d801260f72004981828012612960049838280126125a0049822b801261496004984e68012608ba0049820c82482006704350019c0654006701850019c1ee4006703050019c1d64006705b30019c1364006704d30019c11f40067047b0019c1ddc006705570019c0f14006703dd0019c0f84006705890019c14b4006709050019c252c0067053b0019c02ac006701730019c212c0067054d0019c14a4006706830019c0bd4006707650019c1dbc0067020b0312400c6094600318003800c6150a003180e6800c6030a003180b7800c6001e00318567800c60f7200318183800c6060a003183ac800c6056600318107800c60b8e00318115800c6150e00318246800c6092600318278800c608d600318016800c60eee003181c2800c6078a003181db800c60dda0031848e800c61236003184ea800c601c607528016c128c005b01cd0016c0acc005b020f0016c08ac005b04930016c1234005b05c70016c2a1c005b04d90016c11d4005b050f0016c1ee4005b03070016c1354005b04d30016c11bc005b05b10016c0a3c005b06070016c2a4c005b06030016c17c4005b04ab047f400ae032a002b80c2800ae02de002b8003800ae001e002b8567800ae0f72002b8183800ae0eb2002b82d9800ae08e6002b8238800ae08de002b823a800ae0b9a002b826c800ae09aa002b8269800ae06ca002b8195800ae0aaa002b81b0800ae0a76002b828f800ae0b62002b827b800ae0fe2002b8290800ae02fe002b8292800ae0a52002b8296800ae1402002b8298800ae003e002b8159800ae051e002b8107800ae031e002b8301800ae09e2002b8150800ae0ff6002b8256800ae137e002b811e81292003f0525000fc14a4003f052d000fc14c4003f0589000fc1d14003f0817000fc1f4c003f081900264004609a600118237800460f7200118183800460b620011815980046051e01bc8003c003c000f0acf0003c0bdc000f07590003c16cc000f05330003c14bc000f052b0003c149c000f05230003c1ee4000f03050003c11cc000f04710003c11bc000f04750003c1734000f04d90003c007c000f02c10003c00cc000f00490003c07a4000f00310003c0644000f00070008c1624002308290008c20ac002307450008c14ec002307550008c00440057002b0016c00dc005b004b0016c00b401a3055d0068c034401cf00cf0073c034c01cf014b0073c05bc01cf01850073c065401cf00f50073c155401cf03610073c147c01cf06c90073c148401cf017f0073c149401cf004d0073c14a401cf02b30073c0a3c01cf0a010073c181c01cf018f0073c242401cf02f10073c13c401cf0a250073c21cc01cf07fb0073c062c01cf035d0073c03ec01cf08150073c039c022308df0088c25ec06a900fb8239803ee08e200fb8237803ee08ea00fb82e6803ee0eb200fb82d9803ee0a6600fb8297803ee0a5600fb8293803ee0a4600fb837e803ee03d200fb8303803ee05e200fb81ac803ee119e00fb80ee803ee06aa00fb80de803ee057e00fb847c8007201eb07b9007ac0c1c01eb0305007ac1d6401eb0129007ac03cc01eb00f5007dc038c01f70063007dc242409f100f58094803d6022200f583dc803d6060a00f58356803d601f600f5807a8047e05fe08f68088c1ee4022303070088c0c14022307590088c03740223090902c8403ee0f7200fb8182803ee0d5a00fb8094803ee0eb200fb82d9803ee109200fb807a803ee0b4200fb847a803ee0ee600fb816482a6a01eb07b9007ac0c1401eb0759007ac242401eb0437007ac13e401eb01110350403ce08da00f382268163a01a307590068c001c01a305890068c00b401a3055d0068c2b3c01a300330068c007c01a301e90068c00c401a300110068c00ac01a300370068c012c01a307450068c1d5401a301910068c012401a305b30068c14cc01a3052f0068c11cc01a304710068c11bc01a304750068c173401a300c90068c069401a3041b0068c107401a3042d0068c05ec01a300210068c149401a304f10068c147c01a308730068c206c01a305550068c1f4c01a305630068c04a401a30173042b4018e01e60063807a807ca009b07450026c1f4c009b07550026c1d64009b05b30026c14cc009b052f0026c14ac009b07b90026c134c009b05250026c15a4009b05290026c28bc009b054d0026c1d94030d) (ReplayFast.packedGroup 3 0xe784098039e01fa00e782f48039e104200e781798039e09e200e785038039e08d600e780938039e10ca00e781e18039e02e603d8802dc001c00b7000f002dc2b3c00b7002b002dc2a1400b70031002dc00cc00b707f1002dc134c00b7046f002dc1ee400b70307002dc16c400b704a3002dc0b3400b7047d002dc11e400b70475002dc11cc00b70471002dc2a0400b7004b002dc14c400b7078b002dc274c00b70a31002dc14b400b70783002dc1dd400b70529002dc149400b7076f002dc148400b7051f002dc147400b7004d002dc0cf400b707d3002dc039c00b70813002dc03f400b707e1002dc17a400b70761002dc208400b702bd002dc0bcc00b7005b007ac2724020900e783a28039e0a52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b9007ac0c1c01eb0473007ac11c401eb046f007ac11d401eb05cd007ac1d6401eb04d7007ac134c01eb02f3007ac17ac01eb071f007ac140401eb024d007ac092401eb084b007ac220401eb0651007ac167c01eb0049007ac154c01eb02c3007ac071401eb03c1007ac168c01eb066103b04039e094600e7821a8039e159e00e7823e8039e08f2) (ReplayFast.packedGroup 1 0x7ac147401eb0acf007ac001c01eb0207007ac008401eb02dd007ac128c01eb0a85007ac073401eb0435007ac061401eb00cd007ac003c01eb))))
def a14 : List (Nat × Nat) := [(3,0x1f80a304f0200082030), (8,0x1fe0f106a033c1820b0051828012208e), (15,0x7562fc85f81fc0fc06082b814609f0400184082012), (21,0x14107e03501820a304e02000fa061027010406001c), (22,0x1fe0fc078835019e0c1058028c13e09d), (24,0x14107f83f01a80c1051827410007d0308138082030), (25,0x14107f03381820ba058028c13e08003e818409c041), (36,0x1abc2820ba05182000fe07d02f010407c03b), (37,0x6af0a083f81820be05d02b814608003e818408203e), (38,0xd5c14107883041780ba05802b814608003f81f40c204101f00c003c01c), (45,0x14107e03501820be05182000fa061027010406001c), (49,0x2f811c04001f40a204d02280f004001d), (104,0x32e05041740ae056028c0f406e02080f8078030), (115,0x17c07f03f01820ba05802b414609d04001f40c2041), (121,0x5f010007d032817008a03c), (122,0x35796a02820fc076830417e0ac051827410007f03e8184082030)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x493007fc07a401ff00fd007fc02dc01ff07a7007fc140401ff05eb007fc18b401ff060b007fc194401ff02f1007fc0af401ff05bd007fc05bc01ff016b007fc032401ff0a8b007fc2a5c01ff0aa7007fc28f401ff09bb046b402e608e600b98238802e609ce00b98314802e6035e06588019c1ee4006703050019c10d4006701850019c00cc01730129005cc03cc017305d5005cc015c0173020f005cc0acc01730301005cc052c017300db005cc033c017302f7005cc1d64017305b3005cc14cc0173052f005cc1354017304a9005cc0ba401730283005cc1804017305ff005cc0bd401730291005cc1b6401730a17005cc02e401ff00f5007fc0b2401ff04d1007fc132401ff08f5007fc199c01ff0a03007fc100401ff0417007fc109401ff02bd007fc202401ff058f007fc0bcc01ff045f007fc03fc020b02e30082c1aa4020b05790082c15dc020b06330082c160c020b0077004f403fe0f7200ff8183803fe09a600ff8237803fe010200ff83218129201ef01d1007bc07a40c2500f58107803d6056600f583dc803d608e600f58238803d6013a00f5832c803d603a200f580f4803d6138600f58273803d609ca00f580fc803d605c200f58280827ba01730759005cc16cc01730533005cc14bc01730a17005cc04a401730057005cc10d401730185005cc033c017307b9005cc0c140173047d005cc11e401730473005cc11c40173063b005cc1a6c017302f3005cc1094017306a3005cc199c017302bd005cc03dc017302c9005cc19140173009d005cc034401730659005cc2124017302df04f7402760bf2009d831480276039e04e48019c083c006702b30019c00cc06c1005b80038016e041e005b85678016e0566005b80c28016e02de005b80078016e0f72005b81838016e060a005b83ac8016e0b66005b826c8016e09ae005b823a8016e039a005b82518016e0b8e005b81158016e0906005b82468016e092e005b82498016e09e2005b82358016e009a005b802d802760a1e009d811680276045e009d84e88027614aa009d83fb802760a52009d83b98027607de009d8376802760ee2009d848e802760692009d844481d4200b7016f002dc035c00b70759002dc16cc00b70533002dc14bc00b7052b002dc11cc00b70471002dc11bc00b70475002dc173400b704d5002dc180400b705ff002dc0bd400b702fb002dc1b6400b70901002dc130c00b7011d002dc17f400b70553002dc0d1400b702bf002dc147c00b70291002dc287400b70343002dc214c0d2d004d8368801360dc2004d82638196a006702ef0019c052c006700d70019c1d64006705b30019c14cc0067052f0019c14ac006705270019c148c006704730019c11c40067046f0019c11d4006705cd0019c1ee4006705550019c0d6c0067051f0019c1484006705250019c14a40067052d0019c280400670a050019c14c4006707e90019c2894006700b90019c2a0c0067079d0019c233c006709e30019c1254006709c30019c1be4006703550019c1bf4006703570019c0d640067005d04164007e003e00338177800ce032a00338003800ce001e0033823e800ce08f60033840b800ce0066004d81b48013606b6004d853c80136129e004d84968013606b2004d817a80136041606248019c001c006708170019c1ee4006703050019c0c1c0067001f0019c0c24006702ef0019c0654006701850019c0b340067000f0019c2b3c006704a30019c039c0067002b0019c29e4006700330026c0b74009b020b0026c2a94009b004d002dc01240ee50033800f800ce05de00338007800ce030a00338003800ce102e00338073800ce00560033853c800ce094600338166800ce159e003380198016e1502005b802580132006700070019c205c006704350019c06540067000f0019c2b3c006707590019c16cc006705330019c14bc006704d30019c11f40067047b0019c1894006706f90019c0bd4006708210019c24b4006706cb0019c13c4006707730019c158c006703910019c1cec0067042d0019c2b8c006705250019c240c0ef1002b8003800ae102e002b83dc800ae060a002b8183800ae0612002b80c2800ae02de002b8083800ae01aa002b8007800ae159e002b826b800ae09aa002b8269800ae08fa002b823d800ae0fa6002b81e5800ae073e002b83a2800ae129a002b82c4800ae0f16002b8518800ae148a002b83c1800ae1342002b82a8800ae005600338018800ce0c4e00338312800ce0df20033815f800ce05ea00338410800ce01fe00338278800ce08a60033822d800ce085a05bc8018c001c006308170018c00ac0063039f0018c1f4c0063033d0018c11c4006304730018c11bc0063075f0018c236400630a810531400ae073e002b83e9800ae067a002b8238800ae08e6002b8237800ae0ebe002b816e800ae0416002b853182362003f0435000fc0614003f00db000fc0364003f00d7000fc0354003f0007000fc0b34003f000f000fc2b3c003f07b9000fc0c1c003f0471000fc11cc003f046f000fc1d7c003f02d1000fc135c003f04d5000fc134c003f002b000fc2a14003f0031000fc00cc003f05b1000fc1fc4003f005b000fc0b74003f0207000fc0084003f00e7000fc007c013b033d004ec1f4c013b08d9004ec0fac013b03cb004ec0efc013b039f004ec1d14013b006f004ec2534013b0411004ec03bc013b0589004ec23f4013b009d007ac027c01eb09d3007ac28c401eb0783007ac05dc01eb03fb007ac154401eb0789007ac20e401eb016503984007e001e001f80c28007e000e001f85428007e01ce001f81038007e0432001f816e8007e0946001f821a8007e032a001f81668007e159e001f83ac8007e0b66001f83dc8007e09b2001f80268007e1052001f84158007e0a76001f800f803d60a4200f5828f803d601ea010583048041605ea0105807d8041614020105849281dca01f70759007dc20ac01f70195007dc16cc01f707b9007dc0b4401f7084b007dc25c401f70049007dc1dc401f70773007dc28bc117d) (ReplayFast.packedGroup 3 0x125008fc1d1c023f017d04764044608d6011183dc80446060a011180b780446030a01118385804461432011183a380446108e01118175804460c3601008083c073c020f022303dd4041608d6010582de804160312069c807fc10d401ff0007007fc136401ff0475007fc143c01ff020f007fc2b3c01ff02b3007fc008401ff04ad007fc003c01ff0759007fc16cc01ff0533007fc14bc01ff0471007fc11cc01ff046f007fc1d7c01ff07b9007fc135c01ff04d3007fc1b4401ff09eb007fc180401ff05ff007fc13c401ff04eb007fc0bd401ff0291007fc0bec01ff04c3007fc285c01ff00b9007fc1b5401ff01cd007fc128c01ff05c7007fc17f401ff022b007fc0afc01ff0659007fc120c01ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x52f008fc14ac023f0473008fc11c4023f046f008fc11d4023f05cd008fc1ee4023f047f008fc11f4023f00bb008fc287c023f0a21008fc268c023f0a15008fc2b1c023f049b008fc1484023f0529008fc0bfc023f01fb008fc08ac023f051f008fc14b4023f0a01008fc0b24023f0497008fc1554023f0553008fc14c4023f04f1008fc1d34023f) (ReplayFast.packedGroup 0 0x8fc1d64023f05b3008fc14cc023f))))
def a15 : List (Nat × Nat) := [(15,0xa083f81f80d4060828c10007d030810406001c), (21,0x14107f03f01820ac05182000fc07d030813c082030), (24,0x14107f03f01820ae056028c10007e03e813c082030), (25,0xa083fc1f40f106d835819c0c105d02e016c0b0051827c13808003e8184082030), (38,0x7e03ec1d40bc05d028013a094), (45,0xa083fc1f80c105d028c13a08003e8184082030), (78,0xde06b030417c0b6051827c13408e), (92,0x6f033817c0ae051827c134096), (122,0x7f83c41bc0d606a03381820b805b02c015c0a304f8270134041), (123,0xf106a03041600a304f824411c08c), (125,0xd5e14107f02e816c0a304001fc0fa06e030815008203e), (127,0xff07e03681a80ce06082e816c0a304001f4082030), (130,0x8003e81e80f207603601a0078038), (131,0x7a03041780a3050827c138041), (136,0x5042000fc06f03601ae0a305002000fa07a03c81d8078038), (143,0x8003781ae0c105f02d81600ae051828013809803e810407e03c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8848084c025c0213021f0084c0874021302110084c086c021304810084c2b3c021304d50084c11cc021304710084c1f1c021309030084c0424022307bd0088c02bc0223057d0088c0444026b05f9009ac047c026b028f009ac0a440cb1011f810f8047e0936011f81088047e0436011f85678047e0f72011f81838047e060a011f826b8047e09aa011f82698047e08fa011f823d8047e08e6011f82388047e08de011f83008047e0c4a011f83688047e0cb2011f82548047e099e011f81848047e0b62011f84df8047e04be011f81188181a022307b90088c0c1c022303050088c1364022304d50088c134c022304750088c143c022302810088c0a1c022302ab0088c08b40223022f0088c17c4022305ed030340426159e010982378042608e201098481804260bde010983f6804260942010983cd80426043a0109824d8042604220109810d8042605b601098240804260eb2010982d9804260f720109826c8042608fa0109823d8042608ea01098239804260d9a01098273804260bf6010981768042603620109832c804260c4a0109817a804260522010984108042609e20109809180426033a0109808880426023e01098084804d60b76013584e881dca024703bd0091c0f24024703ed0091c02940247019b0091c056c024700c90091c06540d090097810f8025e043a0097824d8025e04220097810d8025e09420097816d8025e090a009782408025e159e0097826b8025e08fa0097823d8025e08e6009782388025e0956009783688025e01fe009784108025e09e20097804b8048e05da012381428048e04fe0123825b8048e097a0123826e8048e0dee012382e58048e0bf6012383e38048e12060123832c8048e0f36012383128048e05ea0123808f8048e064a012381a98048e06ce012381c58048e073a012381ef8048e07ca012382038048e00260123808e820d2023f079b008fc10b4023f0111008fc0424023f0773008fc0f2c023f03b3008fc0e44023f0319008fc0f1c023f0ae3035c40426085a010982388042608e601098237804260ebe0109823a80426023e010980528042601920109806c8042602de010980c280426032a0109856c8042602120123828c82442022304710088c11cc0223046f0088c1d7c0223037f0088c0e04022308d50088c02940223017303634025e04220097810e8025e043e0097826b8025e0936009782558025e0da20097807f8025e1042009782788025e085a0097810d8025e09420097816d8025e0902009785678025e08e2009782398025e08de009783af8025e09ce009781628025e036e009780da8025e0976009783e38025e1206009783cd8025e012e011180ce804460242011181bf8044607020111846a80446014a011180b98044602b601118088803220243019d0090c10b4024301210091c1dcc024703cb0091c0ecc024703910091c02c402470ae3006440486033a012182168048608e2012182398048608de012183af804860f720121823a80486023e012180528048601920121806c8048615b2012184948048602b2012180ad82442023f019d008fc10b4023f0771008fc2934023f038f008fc14a4023f00ab008fc2b8c019100698052801a6082200698064801a6019a0069806c801a60ade00698336801a600d20938804bc1f1c012f042d004bc1ee4012f0325004bc0d4c012f0367004bc0ef4012f038b004bc0f24012f03ed004bc0024012f0407004bc056c012f0929004bc025c0cd900ff8253803fe09b200ff823a803fe0a1e00ff8273803fe098605fe805cc136401730475005cc129c0173050f005cc083c01730acf005cc0acc017304ab005cc135c01730473005cc0744017300b9007fc126c01ff04a3007fc1b4401ff06d5007fc17fc01ff04c30273402e6159e00b98253802e6024a00b9826b802e6056600b98107802e609b200b9823a802e60a1e00b980f7802e603a200b98091802e60df200b9856d802e6095600b983ac802e60b6600b98299802e60a5e00b98238802e608e600b98237802e60ebe00b983dc802e6045600b9835f802e6090600b98249802e6016e00b98280802e6023e00b98368802e6142e00b98300802e60bfe00b9817a802e6097200b98261802e60f4e00b9805c803fe0bfa00ff83ad803fe0c5a00ff836a803fe057e00ff8328803fe01fa00ff815e803fe120e00ff807f8048611b6012181c58048607920121851e80e72023f07b9008fc2b3c023f01ef008fc135c023f02b3008fc083c023f04d9008fc11d4023f04a7008fc143c023f01d1008fc048c023f06bf008fc08ac023f0493008fc02dc023f0501008fc0b7c023f0125008fc13c4023f06f9008fc0644023f0adb008fc0084023f04ab008fc0c1c023f047f008fc11f4023f0479008fc16fc023f0a85008fc2b1c023f01fb008fc18bc023f02ff008fc0b24023f0a33008fc1d6c023f0a83008fc0484023f046b008fc047c026b0907009ac17a4026b09cb009ac0bcc026b02bd009ac1a74026b017d009ac04cc026b0359009ac021c06a90133839b804ce14060133809580d2a024b01d10092c07bc024b01ad0008404861506012182388048608e601218237804860ebe012181a98048606ce012181de8048611b6012181c5804860f82012181f280486080e0121805680486010e0121838880486019e09f4808fc135c023f0acf008fc0acc023f020f008fc1364023f0475008fc129c023f050f008fc07bc023f01d1008fc048c023f04f1008fc1be4023f0191008fc12ac023f011f0090c0674024300ff0090c0484024b049b0092c2a0c024b022b0092c1e9c024b04930092c1d3c016d0123824b8048e13d60123824d808aa024301910090c2b3c024301ef0090c0acc024304ab0090c129c024300210090c1ee4024303050090c1d64024300ff0090c0324024305bf0090c2b1c0243049b0090c0614024302ff0090c08ac024306b30090c125c024304930090c13c4024300b70090c2864024307470090c0b7c024305010090c211c0243035f0090c04940e99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x481009ac2b3c026b07b9009ac0c1c026b04d9009ac135c026b04d5009ac134c026b047d009ac11ec026b0475009ac0444026b04ad009ac0094026b00f5009ac1b5c026b0821009ac047c026b0501009ac17ac026b062b009ac04d402af04f700abc04ec02af064f00abc189c02af01c900abc172c02af02390374404ee0c12013b811a8188a026b04d7009ac11cc026b05f9009ac18e4026b0513009ac094c026b025103044047e08e2011f82378047e0bee09de807ac042401eb09e3007ac025c01eb021d007ac084401eb021b007ac120401eb0acf007ac136401eb0475007ac143c01eb05f9007ac047c01eb028f007ac0a4401e9011183dc80446060e011181828044608de0111811680446095e) (ReplayFast.packedGroup 2 0x6ec1e8c01bb07b9006ec0c1c01bb0305006ec0f7c01bb03c5006ec0edc01bb03cd006ec0e5c01bb0777006ec0c7c01bb03e1006ec0f6c01bb00a5006ec037401f700fb00aec02240d710157836f8055e09960642809ac0424026b0097009ac087c026b021d009ac126c026b0211009ac086c026b04a1009ac1214026b))))
def a16 : List (Nat × Nat) := [(52,0x16c08003a010407803b01c00dc060029010006402c014), (75,0x1f80d706082f414609f04e0268120041), (92,0x7f83f01ae0c1051827c122041), (110,0x1fc0fc07003381900ba05b02b0146090037013808203c), (122,0x3fc1f80d406082f414609f04e0268120041), (127,0x10007f83e81ae0be051828013e09a), (132,0x1f80c105e828c13e09c04d0260120041), (136,0x6a82e01500a30500264128090), (143,0x7c03801a80c806082a01460a004f8264128090), (144,0xfe07c02f81740b805b02c01580a303e81e408203c01800a4040016), (145,0x1fc0fc05d02d814607c03c81b80bc04101e00e0060020), (146,0x7f83c41a80cf060828c13e091), (153,0x2380cc05182600fa03c010007403400c), (154,0x1f80c105e82a014609f04e0268120041), (157,0x4001e20ee076032418a0b0), (171,0xf2076037c1b60d4068033412e08c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338567800ce0eb2003382d9800ce0f720033823e800ce08f6003380198044e01920113806e8044e09e2011382358044e01ea011382e88044e13c6011383948044e0f7a011383808044e1206011381628044e03860113817d8044e0c02011383138044e051e011380848044e014e011381ac8044e0e660113818b8044e071a011381a18044e06fa0113840e8044e0012011380098044e080e07948084c0d6c021307730084c0d1c021300970084c101c0213011904b3403d609aa00f5836c803d60bfe00f58055803d6079600f5805880eca015700a50055c02ac077d00ef83dc803be060e00ef8012803be0b9600ef8374803be04720630806ec2b3c01bb0821006ec02bc01bb0601006ec0a44143d00338015800ce093600338239800ce0daa00338266800ce095600338254800ce09ae00338370800ce043e0033810e800ce04220033810d800ce090200338567800ce0eb2003382d9800ce0a6600338297800ce08e20033806c800ce01ba00338278800ce104200338057800ce0bfe00338300800ce05f600338147800ce052200338019803be142e00ef832c803be0bfa00ef8162803be09ca00ef8012803be077200ef81e3803be08220092806ec061401bb00d5006ec034c01bb00cf006ec00ac01bb049b006ec11cc01bb06d5006ec133401bb04d7006ec1b8401bb04c9006ec0b2401bb021f006ec087401bb0211006ec086c01bb04a1006ec0b6c01bb0481006ec2b3c01bb0471006ec11bc01bb0475006ec173401bb07b9006ec1d6401bb02fd006ec11ac01bb0ad9006ec037401df09030077c03bc01eb0529007ac1dcc01eb0525007ac148401eb0779007ac1dec01eb051f007ac297c01eb040b007ac222c01eb051d007ac155401eb082b007ac21ac01eb0a4b007ac1d8401eb070d007ac150c01eb014d0393403be08d600ef80ca803be02de00ef8255803be0eb200ef82d9803be0a6600ef83dc803be060e00ef8296803be012e00ef8298803be0d5e00ef8358803be0b1200ef83a2803be01de00f583de803d605f600f58385803d60d3e00f5829f803d6022600f585198157201df02fd0077c135401df06d90077c17fc01df01210077c1f4c01df037f0077c0e0401df015b03824037608d600dd817e8037602de00dd80a580376095600dd817480376095200dd8567803760eb200dd826a8037613c600dd8012803760db200dd82ff8037601b600dd829680376012e00dd8298803760d5e00dd82c4803760aba00dd800f803760f6e089c806dc0bf401b70ad9006dc14a401b70773006dc1dc401b700a500184025e0956009782548025e0eb2009782d98025e0a6a009783dc8025e0a5a009785008025e0ab605308018c1494006307710018c05640ef5002b8237800ae08e6002b8250800ae0bca002b824d800ae0436002b816d800ae090e002b8240800ae159e002b83dc800ae060e002b8182800ae0eb2002b82d9800ae08e2002b823a800ae0b9a002b826b800ae09a6002b823e800ae08f6002b823c800ae0212002b84f1800ae0042002b809a800ae0fe6002b83ef800ae0be6002b8278800ae05e2002b8015800c6045e003184e8800c614aa003183f5800c60bd600318294800c60ee6003181f7800c6033a00318292800c60ee200318052800c60a420031828f800c60a3a003182aa800c600aa003183b0800c6148e00318064800c6019e003180b7800c6030a0031849e800c6158a07508015c1204005704790015c11ec0057021b0015c04d4005705f30015c0bc4005704d50015c11c4005700970015c2b3c005701090015c1f7c005705150015c1fcc005704f10015c278c005700210015c11bc005704730015c1284005705e50015c087c0057021d0015c126c005702110015c0b6c005704850015c1ee4005703070015c1364005704d30015c11f4005704750015c12b4005700250015c03d4005704a50015c1e8c005706310015c172c005700890015c00ac006306250018c2a04006307490018c03240063016f0018c0654006300db0018c1964006305f90018c0bb4006300dd0018c03bc00630031008dc16f402370aa5008dc056c0237052903b8403be08e200ef8239803be08de00ef83af803be0eaa00ef846d803be14ca0122806ec084401bb0a81006ec1e8c01bb049b006ec0f7c01bb0777006ec012c07b500db83dc8036e060e00db81828036e09b200db82698036e08ea00db82378036e061200db82d88036e09ee00db811e8097a0057046f0015c134c005707b90015c0c1c005704a50015c0b84005707a30015c0ba4005702f10015c2b3c005700210015c08740057049b0015c08440057021b0015c1284005702db0015c0c14005707590015c1364005702f50015c0a64005702950015c055c005705f90015c0afc0057002b006dc1fc401b70a81006dc1d2401b700c9006dc035c01b700db006ec05bc01bb06f5006ec037401df0a130077c2b1401df043d0077c03bc0237055d03c4403be093600ef8108803be0f7200ef8025803be02360846806ec11c401bb0473006ec11bc01bb075f006ec0cec01bb0755006ec0ef401bb03c9006ec0e7401bb00ef046d402260f3a0aa08015c0b6c005704a10015c126c005700dd0015c1e8c005707b90015c0c140057002b0044c0c940113039d0044c0fb4011303e50044c0f440113008900b2c29e41389002b816d800ae0942002b824d800ae01ba002b80158059601f6016580ae80596011201658193805960b920165818d8059614f2093a80aec11c402bb047300aec11bc02bb075f00aec11d402bb038f00aec244402bb039300aec29e4127500fb81c8803ee011203188015c0b6c005704a10015c126c005700dd0015c1e8c00570acf0015c0084005707b90015c0c14005700fb0015c00ac02bb03cb00aec0c6402bb03c700aec0f0402bb0a7904e2403ee0f7200fb8182803ee0b9200fb81df803ee077200fb81da803ee14f209c48015c11ac005707a30015c1284005702db0015c0294005700c90015c05bc005708870015c00ac07cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x338255800ce023600338266800ce05d20033826b800ce0dc200338164800ce05b600338089800ce08e200338237800ce0ebe003383dc800ce006600dd819d803760eaa00dd81928037606ce00dd81e480376073a00dd83a280376002600dd82c4803760a6200dd84e980376146200dd8296803760f1200dd8294803760a4a00dd8290803760a3e00dd828e8037601de00dd840a80376104200dd806e803d6071600f58300803d6019200f58148803d614a608da8077c149401df05210077c147c01df04730077c11c401df046f0077c11d401df05cd0077c13c401df00ef007ac240c01eb0553007ac1d8c01eb0737007ac046401eb00470375403be09e200ef83dc803be13c600ef8077803d614f600f5807a80486058a012180af8048612520121806c803220237047d008dc11ec02370749008dc1e6c02370627008dc240c023707f3008dc070c01dd00998567802660f72009982398026608e20099805d80266033a009980cf8026609e20099840a80266104200998057802660bfe009983008026605f60099817a80266051e00998148802660cb2009982fe80266058a0099827280266004a009981dc80266078e009981d480266070e009981908026607b60099849480266013209468089c2b3c0227042d0089c0084022700af0278400ce00560033824d800ce08e60033836a800ce099a00338255800ce09ae00338370800ce05920033810f800ce04220033810d800ce09420033816d800ce0902) (ReplayFast.packedGroup 1 0xce159e00338240800ce090a00338250800ce043600338108800ce043a0033810f800ce00560033824d800ce08e60033836a800ce0952))))
def a17 : List (Nat × Nat) := [(21,0xfc06082f414609f04e0268120041), (24,0x6340a083f81740b805b02c01580a304001f40f206401f00f0070030), (25,0x1f80c105e828c13e09c0480200082020), (68,0x1c00a304e0240082021), (75,0x32e836c146056), (76,0x8003f01f40de06b03501820be05d028c14009f04802040fa041), (85,0x1fc0b6051810407e03b), (109,0x32e05041fc0ba05c02d81600ac05182000fa07902080f0070030), (125,0x2e81580a30480104074031), (132,0xdb05d028c13809804001e40ec07401d00e0040016), (137,0x1f80c10518240082039), (141,0x10007883581a80c105f02e01600ac051828013e09b04a0240082031), (174,0x7f03801900b6056028c0fa079027810407602c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9182698024608de00918252802460bd6009181ea8024601020091817182582006b01e7004840056015e00158410800561206001583dc800560eaa001581928005606ce001581de8005606a6001581c5800560e8a00158004800560b120015829880056146200158296800560eea00158294800560a4a001581f280056006a0015800980056002a00f583bd803d61026077c8077c1ee401df03070077c074c01df04e3002f400d60eaa003583a2800d607e200358203800d6006a00ef82ec803be0ce200ef82d1803be0ab200ef8173803be07a200ef8150803be0512063c801ac011c006b00350077c199401df013d0331401b6159e006d8481801b60056006d8019801b60132006d8089801b60f72006d8183801b609b2006d823a801b6092e006d8111801b60442006d8278801b60122006d8036803be017a00ef80ce803be033600ef83ad803be064a00ef81b3803be073a00ef81a9803be071600ef81f6803be0b7600ef8271803be002600ef8004803be080e00ef835b803be0cae00ef8173803be05d600ef8338803be008e06648036c2b3c00db09030036c00ac00db02210036c024400db079b0036c125c00db04f10036c084c00db048d0036c00cc00db01130036c1ee400db047d0036c11ec00db006d0077c1d5401df03bd0077c2aac01df09830077c1d1401df03af0077c162401df081f0077c189401df02910077c28c401df07770077c0bd401df08170077c0fb401df087f00914024608fa0091823c8024608e600918237802461026009182d38166200db04350036c125c00db04f10036c084c00db02210036c088c00db048d0036c2b3c00db09030036c00ac00db00330036c026400db01130036c1d6400db05b30036c14cc00db052f0036c14ac00db05270036c148c00db04730036c11c400db046f0036c11d400db05cd0036c1ee400db047d0036c11ec00db006d0048c1554012306fd0048c237c012303550048c0c3c012303570048c147c01230a4f0048c102c012305210048c0d640123095b0048c14940123081f0048c1894012302910048c14a4012303610048c205c012303690048c21240123059b02b1401b608d6006d821a801b6159e006d83ac801b60b66006d8299801b60a5e006d8295801b60a4e006d83dc801b6060e006d826b801b609a6006d8237801b601de006d816f801b60a02006d82f5801b600da00918178802460c16009181718024609c6009182d880246012200f58203803d601ea0119804780466062a011983b48046600120960807ac1d6401eb077d007ac0f4c01eb0383007ac0f5401eb031d007ac269401eb011d007ac002401eb01410338402460696009181a080246061a0091819f80246069e009182058024603da009180c081c1a00db04350036c1d6400db05b30036c1ee400db006d0048c14a4012308490048c04ac01230091007ac0d0401eb030d007ac0cfc01eb0155007ac102c01eb01ed007ac0604140d0091821a802460eb2009182d9802460a6600918297802460a560091829380246080e0091804780246062a009181c780246121e0091802380246019e009180b3802460192009182de802460ed200918004802460122066c8047c04ac011f01550047c247c011f017d0503401b608d6006d8239801b608e2006d8237801b608ea006d82e6801b60a4a006d83b8801b60a42006d83bd801b60ef2006d828f801b60816006d82a9801b6080e006d83b1801b60d16006d80368023e02d2008f82b88023e0cda008f8047816f201df04350077c1ee401df03070077c11cc01df04710077c11bc01df04750077c173401df04d50077c134c01df04a50077c17c401df00ef007ac182c01eb02f3007ac092401eb05ab007ac03d402330529008cc149402330771008cc14840233077b008cc1de4023300dd008cc147c023307f1008cc147402330553008cc1dbc02330a4f03b0403d60eb200f582d9803d60a6600f583dc803d6060a00f58296803d60a7e00f58298803d60b1200f582ae803d60e3200f58094803d6067e00f58503803d6031206ec8077c11bc01df04d30077c1ee401df03070077c129401df07590077c16cc01df05330077c0c1401df04e30077c16c401df02450077c188c01df02f50077c037401df05250077c14a401df052d0077c28a401df0a010077c14fc01df05310077c155c01df05890077c20ac01df055d0077c1c6401df07e90077c1dfc01df030d0077c1f24138900dd82398037608e200dd82378037608ea00dd82e6803760a4200dd83bd803760ef200dd828f80376081600dd828e803760aa600dd83b080376080e00dd84ad80376002600dd81e680376079e00dd808e820d201330acf004cc1ee401330307004cc0c1401330759004cc16cc01330473004cc11c40133046f004cc11d4013305cd004cc135c013304d5004cc134c0133047d004cc11e40133022d004cc08bc013309d1004cc137c013308cd004cc1fac013305a7004cc14a401330497004cc125401330493004cc08840133019d004cc166401330525004cc1e6c01330779004cc17c4013305eb004cc14840133077b004cc102c0133060b004cc147c013302e3004cc147401330555004cc154c01330761004cc1d8c0133095b004cc258414fd003383dc800ce060e00338044800ce0f8e0033815c800ce092a0033826f8009200570acf0015c11cc0057049b0015c087c0057002b0019c1b54006704a90019c00cc01330089004cc00940f8d00338567800ce090200338242800ce09420033810d800ce04220033810e800ce043e00338015800ce093600338239800ce0daa00338254800ce09560033808d800ce099a0033826b800ce0dc200338264800ce0592003383dc800ce060e003380198026601760099804c8037606ce00dd806e803be0eb600ef8012803be146600ef8271816aa01bb0755006ec1d1401bb0589006ec14c401bb052d006ec0e7401bb0325006ec004c01bb03c9006ec205401bb0821006ec0e2c01bb0601006ec102c01bb0291006ec27c41171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1582388005608de0015805e8005601860015800a803d6033e00f581c3803d60aba00f581a7803d6064200f5819c803d606c600f582c4803d6001200f58298803d613a600f58296803d60a5200f58292803d60a4200f5828f803d60a3a00f583bd803d6002600f58205803d6012200f580f2803d60ede00f584cc803d6139208b48048c03bc012303870048c1d640123055d0048c1624012305310048c14b4012305290048c14940123077b0048c102c012300130048c0024012304d90048c11d40123050f0048c083c012307b90048c0c1401230091007ac0b8401eb0501007ac211c01eb0879007ac1ddc01eb07f1007ac0a3c01eb09c7007ac266401eb02bf045a402460f72009181838024609ae) (ReplayFast.packedGroup 2 0x12308210048c03bc012300af0048c240c0123034f0048c0c840123009101b140056159e001580158005600660015804c8005600da001583dd8005609c2001584108005601de001580578005612060015801a800560226001583dc800560eb20015823a8005608e6))))
def a18 : List (Nat × Nat) := [(10,0x2000fc060828c13e09c04c0240102041), (21,0x7e030417a0a304f8270120041), (25,0xf106082f014609f04e0240082021), (26,0x3c41820bc056828c138090), (54,0x2000fc06082e414609f04e0260120041), (71,0x8003e81e409a041016808003a014), (72,0x2000fc07c83c41a80c105802b014609f04e026012007d03000e0060020), (76,0x2000fc06a83041780a304e0240082020), (110,0xbf00e006703201580a8051826012008003c80c004001d), (119,0x10007f83e41e20e106a030414609f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15825180056159e001580e6800560016001580078005600560015811580056092e00158278800560f72001582378005609060015851f80056092600158165800560226001583ac80056002a0033821a800ce01920033800f800ce070e003382ae800ce0732003382c48297a002b0001000ac128c002b0acf000ac0734002b000b000ac003c002b002b000ac08ac002b0497000ac13c4002b0493000ac1234002b05c7000ac2a14002b0113000ac11f4002b047b000ac0ef4002b0aab000ac0ebc002b081f000ac1894002b02f5000a400ae159e002b8000800ae039a002b8251800ae0016002b8007800ae150a002b8089800ae0f72002b8183800ae09a6002b823e800ae08f6002b815c800ae056e002b8159800ae0292002b810c800ae044a002b8278800ae09be002b8365800ae0e76002b83d9800ae1206002b800c800ae0026002b81de800ae1556002b81d7800ae103e002b8312800ae05ea0014800cc02ac003303cb000cc02c40765001581f280056073a001581f68005607be0015821880056025e01228005c11f40017047b0005c11e4001702d70005c1d240017079b0005c082c001706250005c240c001704990005c17cc00170297011540006022600018567800060f72000181838000609a60001823e8000608f60001823c8000600560001801980006006a000180008002e0606000b81148002e0572000b815b8002e0566000b80a48002e022e000b810c8002e044a000b82788002e09be000b83658002e0f76000b800a8002e0016001983a4800660f360019831280066052e05f28005c2b3c001700130005400560eb2001582d9800560a6600158297800560156001582b180056156e03ca8009c10d4002707590009c0324002701950009c036c0027052d0009c2a94002705310009c1fc4002705890009c012c0ab9000b83dc8002e0eaa000b81b38002e077a000b84c18002e073a000b81f68002e1566000b81e48002e0e8a000b80648002e02b6000b82088002e0e46000b82c48002e01b2000b83988002e13a6078e8000c2b3c0003002b0000c00d4000300330000c044c000304710000c11cc0003046f0000c1d7c000307b90000c11d4000300990000c0054000309e30000c0094000300190000c0b5c0003000f0000c0794000301eb0000c02f4000300bb0000c00c40003033b0000c1d54000303250000c0d9c000303bd0000c0f940003039d0000c236c0003038b0000c1d14000300130000c102c0003005d0000c1624000305310000c274c0003052d0000c14a4000305250000c14840003051f0000c1474000309c90000c22d40003000b0000c0004008b07c10022c1e3c008b010d0022c24cc008b00790339400c60f72003183ac800c608ea00318239800c608e200318237800c6033e003181c3800c60aba003181dc800c606420031819c800c606c6003181cc800c6075200318205800c600ba003182c4800c6002600318298800c613a600318296800c60a5200318292800c60a420031828f800c60a3a003184e4800c6116a00318005800c6000200318423800c60a86003180f6800c600e200318041816da00330acf000cc00ac00330033000cc026400330015000cc009400330495000cc278c003301cf000cc00d400330113000cc1ee400330307000cc1d64003305b3000cc134c0033046f000cc08ac003302dd000cc082c0033020f000cc080400330749000cc2084003307a3000cc13c4003300190018c10d4006300c90018c05bc006301850018c0654006300db0018c2b640063052d0018c280400630aa50018c00c4008b05310022c16c4008b05890022c063c008b07450022c1574008b02f50022c25c40fa5001983a48006608e2001982398006608de001983af800660676001981f480066064a001981b380066077a001984c180066073a0019846d8006607da001981e4800660026001980648006612e6001984a8800660e460019806c8006602f20019820680066081e001984578283a002b002b000ac2b3c002b0033000ac0264002b0035000ac11c4002b0473000ac11bc002b075f000ac240c002b006d000ac1eec002b04e1000ac2084002b00af000ac083c002b0015000cc1e6c0033000f000cc011c003300190022c236c008b0aab01de40066159e0019801580066006a00198036800660f760019801980066013200198270800661042001981078006609b20019823a800660a1e00198481800660f360019800a80066001e0019803b80066008e00198057800660226001983ac800660b6600198299800660a5e00198295800660a4e0019821a8006601220019800c8011606aa0045819f801160626004583bc801160ed20045820380116002600458510801160d46004580678032200330435000cc083c00330047000cc240c00330035000cc1e6c003307bb000cc0be400330033000cc011400310077826b801de09a600778301801de054e00778303801de0c4600778127817aa008b04350022c011c008b04730022c11c4008b046f0022c11d4008b05cd0022c0bd4008b028f0022c011400ef0345003bc1dac00ef077f003bc0c3400ef0329003bc0d3400ef0343003bc207400ef00ad003bc017400ef0959003bc294401910045821a80116008e004583ac801160b6600458299801160a5e00458295801160a4e0045829180116008a00778474801de0b920077818b801de025200778203801de015a00778064801de019e0077806b801de030a00778332801de0b5e0077803b8163a008b04350022c011c008b07590022c16cc008b05330022c14bc008b052b0022c149c008b05230022c11cc008b04710022c11bc008b04750022c1734008b0045003dc1bf400f70a4f01ac4011e08fa0047823d8011e052206248022c0024008b04070022c10d4008b02fd0022c004c008b040b0022c1a8c008b00450023c011c00f7007b0046c033c011b056d0046c1efc011b06630046c19b4011b05a30046c07b4011b00c90046c2754011b02e30046c0234018707d90061c0a3c0ff5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1580e68005609460015800580056001e001583dc8005608de00158115800560b8e0015824180056147e0015801980056008a001583d980052008b04d70022c2a14008b01cd0022c128c008b022b0022c120c008b004d0022c125c008b048d0022c1364008b04d50022c11d4008b04730022c11c4008b050f0022c011c008b002d0022c17fc008b06590022c1b64008b04c302fe40056159e0015800080056039a00158015800560946001583dc8005608de0015800580056001e001581158005609060015851f8005600660015824680056150a0015800c80052006707b90019c0c1c006704d90019c134c006704750019c11bc006705bb0019c138c006706570019c1cb4006702790252400560002) (ReplayFast.packedGroup 2 0x1e60f7200798183801e609aa00798269801e6009600798038801e60a0200798122801e60be206228038c1ee400e303070038c135c00e304d30038c11bc00e304a50038c17ac0275006d8123801b60486059e8025c1ee4009704d70025c1354009704d30025c181c009706090025c17c40097050102f540056005600158567800560002))))
def a19 : List (Nat × Nat) := [(0,0x3f01820a304f8270120041), (5,0x1e20c105e02b01460a004f8240082031), (9,0x7f03c41c00c105f02e81700b605802b014609f04001f40f204101f00e0060020), (10,0xfc06082f81580a304f8240100041), (12,0x1fc0ba05b028c08203f), (21,0x10107e03041580a304f8240100041), (24,0x7002d815c0ac054028c13809004081f408203e01e00e0060020), (25,0x8003c41c20d4051828013e09d), (34,0x8003fc1f80f106a030417c0b0051827c13a090), (35,0x1fe0f105f02c015e0a3), (37,0x2000fc07c03c41dc0d005802b01500a3), (54,0x34419a0c505e028013a09a), (56,0x10007e03c41dc0d406602c01580a3), (59,0x8003fc1f80f907a83c41dc0de05f02c01580a3), (60,0x2000fc07c03c41dc0d405802b01500a3)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1382168004e0012001383ad8004e0322001382388004e08e6001383af8004e09aa0013815f8004e035a001383278004e0c3e001381788004e0476001383078004e057a001380df8004e00b6001380418004e08220013802e8004e058a001382738004e05da001380098022e0eaa008b854a8022e11b6008b80918022e14ca03de8009c10b4002700130045c11ac01170aa70045c2a5c011709bb0045c102c0ae5007b8000801ee08f6007b8269801ee159e007b80f7801ee0f72007b8183801ee08f2007b800a801ee13ae007b807e801ee008a007b810c801ee0df2007b8483801ee03a2007b8542801ee0946007b8112801ee0566007b802c801ee0292007b826b801ee0bd6007b80f4801ee08de007b8252801ee0102007b8365801ee0e76007b8278801ee085a007b8004801ee0eb6007b81e4801ee15160012802ec241c00bb042d002ec11c400bb0473002ec11bc00bb075f002ec11d400bb007b002ec0ec400bb0911002ec235400bb005d04b24020e085a008381de8020e068a008381c78020e0772008382358295a00f7042d003dc104400f7015b003dc024c00f700d9003dc05b400f700c9003dc16f41529005b83ac8016e0b66005b82998016e0a5e005b82958016e08e2005b82398016e08de005b83af8016e08ea005b81e98016e0706005b81ca8016e11ae005b81ec8016e0786005b84b48249a008b0acf0022c0004008b01ef0022c134c008b00fd0022c135c008b00150022c17ac008b01e90022c11bc008b07b90022c0c1c008b04a50022c0204008b04a30022c2a14008b01d10022c1364008b04d50022c11d4008b00710022c182c008b023b0022c011400b70615002dc120c00b7048d002dc084c00b701ad002dc06ac00b7004d002dc193c00b700b9002dc143c00b706d903ae4011603d2004582518011603a2004580f78011609ae0045826a8011610f60045810580116041e0045832780116035a01da800ac07bc002b07b9000ac0b84002b0501000ac069c002b09ef007b40026057200328000c2b3c000307b90000c0c1c000300010004c0734001304a30004c016c001304df0004c0024002b02b9001940026159e0009800080026039a000985428002609460009800a8002603ce000980228002600b60009802c80026022600098409800260fc20009815e8002600f6000983dc80026060e0009826f8002609a600098410800260d960009839d8002608f60009823c8002608de0009825280026141a0009823f80026091600098161800260382000980048020e086a0083823e8020e0bd2008381798020e0596008383ac8020e0f660083800f8020e0a5a008382988020e0b12008382ae8020e01ce008380c28020e0332008380648020e154a008383f881eaa00b302dd002cc006400b3014901154002608e2000982398002608de000983af8002609b20009823a80026064a00098559800260792000981c58002607ae000981a980026085e000980458002600b2000980048020e0192008380658020e019a008384fb8020e0ce2008381718020e021a008381738020e10820914802dc011400b70821002dc13c400b7007b002dc11e400b70acf002dc005400b701e7002dc000400b704a3002dc11f400b705e9002dc0bcc00b707e1002dc0af400b70813002dc2a1400b701cd002dc1ee400b70307002dc0c1400b70225002dc123400b70495002dc124c00b7005b0041c00cc010707b30041c020c011b07550046c0c94011b03e50046c0fb4011b038b0046c0f5c011b03530046c1d14011b010d0046c022c011b00e30046c0474011b09f70046c263c011b013f034a4020e092a008385678020e0002008380e68020e044a008385428020e09460083800a8020e10260083823c8020e03ce0083823e8020e0bd2008381798020e00f6008380228020e1042008382788020e091a0083802d8020e0066008383d98020e0032008382498020e0596008380898020e0eb20083821a8020e003e008382968020e0a62008382c48020e0aba008380738020e030a008380cc8020e0192008385528020e0fe207aa800fc2084003f04f1000fc11ac003f0435000fc044c003f0529000fc1dcc003f0525000fc1484003f0779000fc147c003f051d000fc1d84003f008b000fc0324003f0185000fc007c0107092101f34016e0032005b83dc8016e060e005b81828016e0eb2005b82d98016e045a005b84e88016e14aa005b837d8016e0fd6005b82948016e0ee6005b82c48016e0592005b821a8016e08d6005b83b88016e0e8a005b82088016e0fa6005b80b98016e1242005b80c18026a008b007b0022c2b3c008b00150022c204c008b01e70022c0004008b04a30022c2a14008b01cd0022c044c008b07b90022c0c1c008b03050022c1d64008b05b30022c0acc008b020f0022c011c008b0045002dc08ac00b705c7002dc08b400b704b1002dc12bc00b709d1002dc231c00b70493002dc1fac00b705dd002dc2abc00b707ab002dc10d400b707b3002dc204400b7005b0064401ee159e007b800a801ee03ce007b8000801ee0946007b80e6801ee0606007b8015801ee041e007b803d8020e092e022a800ac0004002b04a3000ac0734002b0473000ac11bc002b00150041c00ac0107007b0041c125c010707af0041c2a1c010709450041c1f94010705e30041c06ec0b15007b8181801ee039a007b8567801ee0f72007b8183801ee060a007b8278801ee0eb6007b80ce801ee1216007b8019801ee045a07ea8015c2084005705a90015c13c40057019b01f640056159e0015800080056039a0015825180056001600158165800560226001583dc80056060e001582698005600560015800a801ee05ba007b8105801ee041e007b8109801ee040e007b8410801ee09be007b8365801ee0066007b839d801ee0f66007b8481801ee00f60083821a8020e01920083800f8020e070e008381dc8020e069e008381908020e07320083852780ea200f70471003dc11cc00f7046f003dc1d7c00f703bd003dc2aac11b5) (ReplayFast.packedGroup 3 0x1ef0009c1ee4002703070009c1364002704d70009c1354002704d30009c11fc002704790009c11bc002701e90009c0054002705eb0009c1294002700810009c1b2c002700450009c0acc002702190009c0894002706f90009c122c00270013002ec03dc00bb0615002ec06fc00bb023b002ec24fc00bb064f030f4004e00f60013823c8004e09a6001385678004e0002001380f78004e01fa0013826b8004e002a001382f58004e03d2001382378004e0f72001381838004e094a001380408004e0d96001382518004e08fe001380228004e044a001382458004e05860013823d8004e13ae0013810c8004e0df2001384838004e03a2001385428004e05660013802c8004e02920013839d8004e09e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1581178005609620015825a8005613a20015826f800560bd600158328800560a52001583b980056044a0015824680056092e001582498005604260015815e800560a4a001583b8800560be2001583fb800560df2001583bd80056014a0015831180056118e001584f88005605ea09f88009c2b3c002700010009c03f4002704a30009c07440027) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1380c88004e159e001380f78004e0f72001381838004e060a001383ac8004e0b660013826b8004e09aa001382698004e150a001382518004e01fa0013800980056045a) (ReplayFast.packedGroup 0 0x1380008004e03a2))))))
def a20 : List (Nat × Nat) := [(0,0x1f80c1051827c120041), (4,0x7883841a80c1051828013e09d), (9,0x1f80c1051827c13a041), (15,0x65c07f03f01c00d406082e81500a304802000fa06c02080f804001c), (21,0x3f81f80c10518240102041), (44,0x3f81e20c105e02e81700b0051828008203f), (45,0xfe06703301740b605702b01500a30340130070030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8783dc8021e159e008780008021e00260087800a8021e00b20087802e8021e0a02008780f48021e03de008780e88021e05c2008784f78021e0c2a008782c98021e060e008783308021e01ee008780228021e09ae0087826a8021e09a60087823f8021e08f20087823a8021e056e008781598021e04320087810f8021e0d96008780ea8021e0f76008782458021e0c3e008780dc8021e1152064e802ec07a400bb0045002ec074400bb01ef002ec1ee400bb0307002ec135c00bb04d5002ec134c00bb0473002ec11bc00bb04a5002ec179c00bb05eb002ec03dc00bb060f002ec06b400bb023b002ec182c00bb061f002ec0acc0c9d0059800a8016600260059800080166159e00598269801661026005982508016601260059802e801660d960059802c8021e0f760087815c8009200bb046f002ec134c00bb07b9002ec0c1c00bb04a5002ec07a400bb0045002ec074400bb01ef002ec0c1400bb04d9002ec135c00bb04d5002ec11d400bb0473002ec0adc00bb09e7002ec0a2400bb020f002ec081c00bb0607002ec193c00bb0309002ec13dc00bb01ad002ec185400bb09b9002ec08cc00bb063d002ec097400bb06db002ec12ac0afd005985678016610260059800a801660026005983158016601260059823c8016608fa005980008016603de00598250801660b320059815e801660bd2005981798016608de00598269801660f720059818380166094a0059823d8016613ae005980f480166008a005980e8801660322005983ac801660b6600598299801660a5e005982958016608e200598239801660ebe0059826b8016609aa0059823f8016609e200598365801660eb600598216801660916005983dd801660586005984f180166156a005980d080166035a00598289801660132005981158016605660059808b80166053e0059802c801760136005d826d801760c32005d817380176014a005d8056801760162005d802b801760e86005d802e8021e0122008783328021e010e00b980b3802e6075e00b983c2802e6124608d88058c1d64016305b30058c14cc0163052f0058c14ac016305270058c148c016304730058c11c40163046f0058c11d4016305cd0058c1bf4016303670058c0d7c016303610058c166c06d100ad8238802b608e600ad8237802b60ebe00ad823a802b6122a00ad81ea802b6077200ad81ed802b60b3603e68052c1ee4014b03050052c0d6c014b03c90052c0f2c014b03c70052c0f14014b03c30052c11ac014b00570052c26dc126d009b80da8026e04de0616804cc1364013304d7004cc11d40133020f004cc0804013301c5004cc071c013301cb004cc1b5c01330639004cc185c0133026f02564024e08f20093823e8024e159e009380008024e03de009382508024e0b320093815e8024e0bd2009381798024e08f6009382698024e0f72009381838024e002a009384098024e13ae009380228024e0026009380c88024e0eb2009382d98024e0a66009382978024e0a560093826c8024e08ea0093816c8024e044a009382468024e092e0093824a8024e0426009382788024e0126009980418026615020099850a80266142e0099805c8026615ba04ac8049c11bc012704d30049c1ee4012703070049c12940127047b0049c07bc012704790049c275c012701e90049c0114012701d10049c1364012704d70049c1354012704750049c16ec0127007b0049c183401270a370049c18bc012704eb0049c13b4012701ad0049c131c012705ff0049c193c0c0d008383ad8020e1506008380418024e0116009380468024e080e009380488024e010e009381d78024e0752009383a18024e0d46009380be8281a0123038b0048c0e1c012307430048c1a8c0123017d05034023606b2008d804380d520117033f0045c021c0685008385418020e0eb6008380648020e019e008380c28020e0106008b802e8022e080e008b81a98022e03e6034a8041c0d9c0107035f0041c0d8c010701270503401ee09b2007b823a801ee0b760656802ec11c400bb0473002ec11bc00bb075f002ec11d400bb075b002ec032400bb00cf002ec061400bb0665002ec1d0c00bb0915002ec07cc07a90015856780056000200158022800560026001580e88005603de001583dc80056060e00158182800560eb2001582d98005608e6001582388005608de0015823a800560b9a0015823e8005608f20015811680056045e0015825880056095e001584e8800560fd600158294800560a4a001582908005603e20015828f800560aaa0015846380056002a005d8557801760942005d82cc8017609be005d846680176057a005d811280176092a005d824980176033a005d82ed801761506005d82a9801760fee005d840880176080e005d80438017613ea005d806781a8a008b020b037c4005608e6001582388005608de0015823a800560b9a00158009800560f72001583ac800560b66001584e8800560a5200158292800560a420015828f800560aaa00158567800560002001580f78005603e20015852a8005607de0015818380056060a0015811780056045a001583f580056095e001582588005605ca001580e8800560322001584638005614220015855780056002a0045826f8011609360045810f801160ee6004582ed801161022004580cf8011600ae004584fa80116019e004580668011601a60045806a801160296004580c280116127a004580a3801160ea200458422801160aa60045808a80116080e066e800ac1ee4002b0759000ac16cc002b09d1000ac231c002b0aaf000ac14a4002b0a11000ac1494002b077b000ac11cc002b046f000ac0c1c002b0305000ac08bc002b0013000ac179c002b0521000ac147c002b0acf000ac0004002b01ef000ac07c4002b022d000ac1fac002b04af000ac12c4002b01d1000ac11c4002b0475000ac1734002b0481000ac0894002b0497000ac1254002b0493000ac164c002b08cd000ac176c002b075b000ac154c002b0611000ac11ac002b0811000ac295c13d1) (ReplayFast.packedGroup 3 0xa582ff8029605f600a58164802960c1600a5817880296057a00a580c88029608e600a583af80296014a00b181ce802c60e9600b1846d802c6019200b18037802c6019e00b1806a8254a014b00570052c04a4014b0a030052c033c014b01670052402b6085a00ad8010802b610e604f08052c0324014b05bd0052c241c014b07f30278402660eb2009982d98026607be009981b080266072e009981ed802660e66009981e28026600ae0099809480266010a009980cf80266014e00998037802661406009984aa80266019e00c88049c1ee4012703070049c0c14012704d90049c1354012704750049c11c4012703090049c13dc0127025d0049c1454012704c10049c12ac0d79008782378021e08e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5800a8029603d200a580f78029603a200a583dc80296060e00a580098029600b200a5802e802960a0200a581708029613de00a5833080296010e00a583048029601ee00a5812080296012600a5832780296015a00a581078029609b200a5823a802960a1e00a582378029608e200a5830a802960b2600a5811580296093600a582fc802960dc2) (ReplayFast.packedGroup 0 0xa5802b80296159e00a5800080296008a00a5826b8029609aa))))
def a21 : List (Nat × Nat) := [(10,0x1f80d5060828c13e041), (34,0x1e20c1057828c13e091), (44,0x1f80c1056828c13e041), (46,0x1f80f106a03301820ac051827c138091), (61,0x8003841b80d4068028c14009f), (65,0x7e03e01c00cc05702a014609c04c01e40d804101f00f007000c), (67,0x2020fc060828c13e041), (69,0x2b81500a304c0104062018), (70,0x2b81500a304e010406201c), (72,0x1f80e006602a014608003c81b0082028010007402800c), (73,0x6a034019e0ca06403041460a004f827011c041), (76,0xfc07003381740ae056028c13804e02080f003400c), (77,0x35c1920b8050027c132088), (82,0x1f80c1051827c10006102080f807601d), (86,0x1fe0f1060828c082039)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1ef0009c0644002701d10009c004c002b0045000ac005400af01e9002bc016400af005d002bc0b8400af0501002bc27bc00af00f7002bc185400af0661002bc0af400af0241002bc092c00af0593002bc021c00af0609002bc01ec00af02f5002bc024c00af064f002bc083c00af050f002bc08ac00af05f9002bc126c00af02c9002bc026400af00570052c0cac014b07810052c0d74014b03590052c0d6c014b03570052c0384014b00a70052c01bc014b00850052c29a4014b0a670052c255c014b00a30052c1054013d005780008015e0322005780098015e159e005780228015e00b2005780f78015e002a005783dc8015e00ba005782808015e05c2005784f78015e01ee0057815e8015e03a2005780f48015e060e005781258015e010e0057803d8015e0482005780498015e08de005782388015e0c2a005782c98015e09ae0057826a8015e0cc2005783048015e0c9e005781078015e04560057824d8015e09b20057823a8015e0a1e005782fc8015e05920057804c8015e060a005783ac8015e0b66005780528015e0792005783b98015e078e005781e08015e033e005780948015e0a5a005785008015e140a0057802b802c6140600b18298802c60286099e8052c0004014b01910052c004c014b0acf0052c0114014b00590052c07bc014b00150052c1ee4014b005d0052c1404014b02e10052c27bc014b00f70052c0af4014b01d10052c07a4014b03070052c092c014b00870052c01ec014b02410052c024c014b046f0052c11c4014b06150052c164c014b04d70052c1354014b06610052c1824014b064f0052c083c014b022b0052c126c014b04d90052c11d4014b050f0052c17e4014b02c90052c0264014b02f50052c0c14014b07590052c02940163055d0058c0ce4016303990058c0f3c016303a90058c1624016300e10058c029c0163006f0058c0214016305310058c14b4016305290058c1494016305210058c147c0163051d0058c299c01630a690058c028c016309570058c1054013d00a5856780296000200a580228029609ae00a5826a80296002a00a580f48029603de00a580e8802960f7200a5818380296002600a5802c8029600ba00a582808029605c200a584f7802960cc200a58043802960c1200a5807b80296048200a58049802960c9e00a583ac802960b6600a58299802960a5e00a5829580296060a00a58052802c6142a00b18053802c613c600b18439802c6075e00b181d2802c6068600b1838c813c2014b0acf0052c0004014b00450052c135c014b04d50052c0054014b01e90052c07bc014b01d10052c1ee4014b03070052c004c014b00590052c0174014b05010052c0b84014b09ef0052c1984014b00870052c1824014b00f70052c0904014b00930052c193c014b02f50052c092c014b007b0052c0af4014b01910052c11c4014b04730052c11bc014b075f0052c02940163075b0058c067c016308150058c21d40163039d0058c236c0163038b0058c01bc13f1) (ReplayFast.packedGroup 3 0x36d0013c0cc4004f039d0013c0e64004f05250013c04c4004f01510013c0144004f010b0013c067c004f05290013c2894004f0145033f400560002001583dc800560b7e0015807880056085e0015856780056060a0015804280056006e00158060800560eb6001583d180056102a00158439800560026001585738005600520015829480056151200158292800560ee2001580768005613e607788009c01bc002707b90009c16fc00270013000ac027c002b0415000ac1044002b0957000ac009c06e1001380378004e0142001380518004e0dc60013833c8004e004e036a8000c2b3c000307b90000c0c1c000303050000c1364000304d70000c1354000304750000c11c40003046f0000c00040027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2983b7800a6075200298199800a60262002980a8800a60a5200298028800a60216002980cf800a6144a002980a2819fa004f07590013c16cc004f07b90013c1dec004f) (ReplayFast.packedGroup 0 0x2981b7800a6075e))))
def a22 : List (Nat × Nat) := [(0,0xfc060828c13e041), (9,0x16c0a805182780dc04f01f00f007603001780b403400c), (10,0x1f80e006082b81580a3027812408203b01780b403400c), (19,0x7e038015c0ac051827809e04902080f805801a), (20,0xe046b00e283f01c00ae051827809e04902080f805c01a)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1403 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1403 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1403 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1403 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1403 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1403 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1403 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1403 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1403 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1403 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1403 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1403 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1403 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1403 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1403 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1403 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1403 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1403 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1403 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1403 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1403 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1403 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1403 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1403 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1403 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1403 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1403 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1403 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1403 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1403 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1403 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1403 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1403 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1403 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1403 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1403 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1403 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1403 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1403 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1403 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1403 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1403 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1403 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1403 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1403 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1403 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1403 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1403 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1403 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1403 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1403 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1403 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1403 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1403 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1403 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1403 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1403 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1403 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1403 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1403 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1403 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1403 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1403 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1403 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1403 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1403 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1403 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1403 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1403 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1403 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1403 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1403 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1403 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1403 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1403 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1403 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1403 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1403 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1403 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1403 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1403 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1403 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1403 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1403 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1403 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1403 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1403 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1403 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1403 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1403 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1403 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1403 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1403 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1403 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1403 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1403 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1403 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1403 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1403 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1403 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1403 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1403 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1403 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1403 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1403 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1403 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1403 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1403 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1403 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1403 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1403 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1403 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1403 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1403 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1403 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1403 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1403 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1403 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1403 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1403 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1403 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1403 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1403 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1403 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1403 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1403 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1403 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1403 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1403 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1403 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1403 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1403 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1403 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1403 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1403 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1403 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1403 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1403 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1403 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1403 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1403 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1403 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1403 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1403 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1403 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1403 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 51, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1403 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9395) : outRef i%2≠0 → outRef i/2<1403 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
    · by_cases he0_18 : i<1152
      · by_cases he0_9 : i<576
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
              · by_cases he7_8 : i<512
                · have h := routePg7 ⟨i-448,by omega⟩
                  rw [show 448+(i-448)=i by omega] at h
                  exact h
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
        · by_cases he9_13 : i<832
          · by_cases he9_11 : i<704
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
          · by_cases he13_15 : i<960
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
      · by_cases he18_27 : i<1728
        · by_cases he18_22 : i<1408
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := routePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := routePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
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
        · by_cases he27_31 : i<1984
          · by_cases he27_29 : i<1856
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
            · by_cases he29_30 : i<1920
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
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
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
            · by_cases he38_39 : i<2496
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
          · by_cases he40_42 : i<2688
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · have h := routePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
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
        · by_cases he45_49 : i<3136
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
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
          · by_cases he54_56 : i<3584
            · by_cases he54_55 : i<3520
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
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
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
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
        · by_cases he63_68 : i<4352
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
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_110 : i<7040
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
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
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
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
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
        · by_cases he100_105 : i<6720
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · by_cases he103_104 : i<6656
                · have h := routePg103 ⟨i-6592,by omega⟩
                  rw [show 6592+(i-6592)=i by omega] at h
                  exact h
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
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
    · by_cases he110_128 : i<8192
      · by_cases he110_119 : i<7616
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
      · by_cases he128_137 : i<8768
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
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9395 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9395 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9395 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9395 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9395 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9395 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9395 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9395 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9395 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9395 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9395 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9395 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9395 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9395 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9395 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9395 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9395 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9395 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9395 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9395 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9395 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 59, newAt (1344+i.val)<9395 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1403) : newAt i<9395 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
